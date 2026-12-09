"""Стенд ЛР5 (варіант 21): n=9 потоків над обмеженою чергою С1 (місткість 64)
під глобальним замком або під RWLock.

Потоки з непарними номерами виконують запис put(x) з подальшим take() у тому ж потоці,
щоб черга не переповнювалась; потоки з парними номерами виконують операції читання
size() та peek() порівну (50/50).
Операції йдуть одна за одною без пауз, аргументи генеруються в потоці до виклику операції.
Для кожної операції записуються тривалість tau = t_ret - t_call і час очікування замка
t_wait = t_acq - t_call; t_call береться до захоплення замка, t_ret — після звільнення.

Інваріанти стенду:
  1. Розмір черги завжди в межах 0..64.
  2. Кожен покладений елемент вийнято рівно один раз.

Режими запуску:
  threads   n потоків (за замовчуванням n = 9)
  single    X_1: один потік по черзі виконує записи і читання в пропорції n_w : n_r
  cs        t_cs,w і t_cs,r: час утримання замка без конкуренції
"""

import argparse
import json
import math
import os
import platform
import random
import sys
import threading
import time
from array import array
from fractions import Fraction

from lab5.rwlock import make_lock
from lab5.structure import (
    BoundedTaskQueue,
    InvariantError,
    QUEUE_CAPACITY,
)

WARMUP = 0
MEASURE = 1
STOP = 2

DEFAULT_N = 9
CAPACITY = QUEUE_CAPACITY if isinstance(QUEUE_CAPACITY, int) else 64
PERCENTILES = (0.5, 0.99)


def _check_queue_bounds(queue, context_msg=""):
    sz = queue.size()
    if not (0 <= sz <= CAPACITY):
        suffix = f" ({context_msg})" if context_msg else ""
        raise InvariantError(f"порушено межі розміру черги 0..{CAPACITY}: size={sz}{suffix}")
    return sz


def _is_valid_item(val, valid_tids):
    return (
        isinstance(val, tuple)
        and len(val) == 2
        and val[0] in valid_tids
        and isinstance(val[1], int)
        and val[1] >= 1
    )


# ---------------------------------------------------------------- гарячі цикли


def writer_loop(queue, lock, state, rnd, tid, result):
    """Операція запису С1: put(x) з наступним take() у тому ж потоці."""
    tau = array("d")
    wait = array("d")
    tau_add = tau.append
    wait_add = wait.append
    pc = time.perf_counter
    acquire = lock.acquire_write
    release = lock.release_write
    put = queue.put
    take = queue.take

    ops = 0
    seq = 0
    put_items = []
    taken_items = []
    bad_take = None
    size_out_of_bounds = None

    while True:
        st = state[0]
        if st == STOP:
            break
        # --- аргументи операції готуються тут, до виклику ---
        seq += 1
        x = (tid, seq)
        # --- сама операція ---
        t_call = pc()
        acquire()
        t_acq = pc()
        put(x)
        taken = take()
        sz = queue.size()
        release()
        t_ret = pc()

        if size_out_of_bounds is None and not (0 <= sz <= CAPACITY):
            size_out_of_bounds = sz
        if bad_take is None and taken != x:
            bad_take = (x, taken)

        put_items.append(x)
        if taken is not None:
            taken_items.append(taken)

        if st == MEASURE:
            tau_add(t_ret - t_call)
            wait_add(t_acq - t_call)
            ops += 1

    result["ops"] = ops
    result["tau"] = tau
    result["wait"] = wait
    result["max_seq"] = seq
    result["put_items"] = put_items
    result["taken_items"] = taken_items
    result["bad_take"] = bad_take
    result["size_out_of_bounds"] = size_out_of_bounds


def reader_loop(queue, lock, state, rnd, valid_writers, result):
    """Операція читання С1: size() та peek() порівну (50/50)."""
    tau = array("d")
    wait = array("d")
    tau_add = tau.append
    wait_add = wait.append
    pc = time.perf_counter
    acquire = lock.acquire_read
    release = lock.release_read
    get_size = queue.size
    peek = queue.peek
    rand_choice = rnd.random

    ops = 0
    size_ops = 0
    peek_ops = 0
    bad_read = None
    while True:
        st = state[0]
        if st == STOP:
            break
        # --- вибір операції (size() або peek() порівну) готується до виклику ---
        use_peek = rand_choice() < 0.5
        # --- сама операція ---
        t_call = pc()
        acquire()
        t_acq = pc()
        if use_peek:
            val = peek()
        else:
            val = get_size()
        release()
        t_ret = pc()

        if use_peek:
            if bad_read is None and val is not None and not _is_valid_item(val, valid_writers):
                bad_read = ("peek", val)
        else:
            if bad_read is None and (not isinstance(val, int) or not (0 <= val <= CAPACITY)):
                bad_read = ("size", val)

        if st == MEASURE:
            tau_add(t_ret - t_call)
            wait_add(t_acq - t_call)
            ops += 1
            if use_peek:
                peek_ops += 1
            else:
                size_ops += 1

    result["ops"] = ops
    result["size_ops"] = size_ops
    result["peek_ops"] = peek_ops
    result["tau"] = tau
    result["wait"] = wait
    result["bad_read"] = bad_read


def single_loop(queue, lock, state, rnd, n_w, n_r, result):
    """X_1: один потік по черзі виконує n_w записів (put + take) і n_r читань (size/peek)."""
    tau_w = array("d")
    wait_w = array("d")
    tau_r = array("d")
    wait_r = array("d")
    pc = time.perf_counter
    acq_w, rel_w = lock.acquire_write, lock.release_write
    acq_r, rel_r = lock.acquire_read, lock.release_read
    put = queue.put
    take = queue.take
    get_size = queue.size
    peek = queue.peek
    rand_choice = rnd.random

    ops_w = ops_r = 0
    size_ops = peek_ops = 0
    seq = 0
    put_items = []
    taken_items = []
    bad_take = None
    bad_read = None
    size_out_of_bounds = None

    while True:
        st = state[0]
        if st == STOP:
            break
        for _ in range(n_w):
            seq += 1
            x = (1, seq)
            t_call = pc()
            acq_w()
            t_acq = pc()
            put(x)
            taken = take()
            sz = get_size()
            rel_w()
            t_ret = pc()

            if size_out_of_bounds is None and not (0 <= sz <= CAPACITY):
                size_out_of_bounds = sz
            if bad_take is None and taken != x:
                bad_take = (x, taken)
            put_items.append(x)
            if taken is not None:
                taken_items.append(taken)

            if st == MEASURE:
                tau_w.append(t_ret - t_call)
                wait_w.append(t_acq - t_call)
                ops_w += 1

        for _ in range(n_r):
            use_peek = rand_choice() < 0.5
            t_call = pc()
            acq_r()
            t_acq = pc()
            if use_peek:
                val = peek()
            else:
                val = get_size()
            rel_r()
            t_ret = pc()

            if use_peek:
                if bad_read is None and val is not None:
                    if not (isinstance(val, tuple) and len(val) == 2 and val[0] == 1 and 1 <= val[1] <= seq):
                        bad_read = ("peek", val)
            else:
                if bad_read is None and (not isinstance(val, int) or not (0 <= val <= CAPACITY)):
                    bad_read = ("size", val)

            if st == MEASURE:
                tau_r.append(t_ret - t_call)
                wait_r.append(t_acq - t_call)
                ops_r += 1
                if use_peek:
                    peek_ops += 1
                else:
                    size_ops += 1

    result["writer"] = {
        "thread": 1,
        "ops": ops_w,
        "tau": tau_w,
        "wait": wait_w,
        "max_seq": seq,
        "put_items": put_items,
        "taken_items": taken_items,
        "bad_take": bad_take,
        "size_out_of_bounds": size_out_of_bounds,
    }
    result["reader"] = {
        "thread": 2,
        "ops": ops_r,
        "size_ops": size_ops,
        "peek_ops": peek_ops,
        "tau": tau_r,
        "wait": wait_r,
        "bad_read": bad_read,
    }


def cs_loop(queue, lock, state, n_w, n_r, result):
    """t_cs: час від отримання до звільнення замка, один потік, без конкуренції.

    t_cs = t_rel - t_acq, де t_acq узятий одразу після захоплення, а t_rel — останньою
    дією перед звільненням, тобто сам виклик release у час утримання не входить.
    """
    cs_w = array("d")
    cs_r = array("d")
    pc = time.perf_counter
    acq_w, rel_w = lock.acquire_write, lock.release_write
    acq_r, rel_r = lock.acquire_read, lock.release_read
    put = queue.put
    take = queue.take
    get_size = queue.size
    peek = queue.peek
    rnd = random.Random(20250519)
    rand_choice = rnd.random

    seq = 0
    put_items = []
    taken_items = []
    bad_take = None
    bad_read = None
    size_out_of_bounds = None

    while True:
        st = state[0]
        if st == STOP:
            break
        for _ in range(n_w):
            seq += 1
            x = (1, seq)
            acq_w()
            t_acq = pc()
            put(x)
            taken = take()
            sz = get_size()
            t_rel = pc()
            rel_w()

            if size_out_of_bounds is None and not (0 <= sz <= CAPACITY):
                size_out_of_bounds = sz
            if bad_take is None and taken != x:
                bad_take = (x, taken)
            put_items.append(x)
            if taken is not None:
                taken_items.append(taken)

            if st == MEASURE:
                cs_w.append(t_rel - t_acq)

        for _ in range(n_r):
            use_peek = rand_choice() < 0.5
            acq_r()
            t_acq = pc()
            if use_peek:
                val = peek()
            else:
                val = get_size()
            t_rel = pc()
            rel_r()

            if use_peek:
                if bad_read is None and val is not None:
                    if not (isinstance(val, tuple) and len(val) == 2 and val[0] == 1 and 1 <= val[1] <= seq):
                        bad_read = ("peek", val)
            else:
                if bad_read is None and (not isinstance(val, int) or not (0 <= val <= CAPACITY)):
                    bad_read = ("size", val)

            if st == MEASURE:
                cs_r.append(t_rel - t_acq)

    result["cs_w"] = cs_w
    result["cs_r"] = cs_r
    result["writer"] = {
        "thread": 1,
        "max_seq": seq,
        "put_items": put_items,
        "taken_items": taken_items,
        "bad_take": bad_take,
        "size_out_of_bounds": size_out_of_bounds,
    }
    result["reader"] = {"thread": 2, "bad_read": bad_read}


# ---------------------------------------------------------------- перевірка інваріантів стенду


def verify_bench_invariants(queue, writers, readers):
    """Перевіряє інваріанти варіанта 21 для черги С1:
    1. Внутрішні інваріанти структури С1 (check_invariants) та розмір у межах 0..64.
    2. Кожен покладений елемент (put(x)) був вийнятий (take()) рівно один раз.
    3. Повернення peek() та size() під час роботи коректні.
    """
    struct_inv = dict(queue.check_invariants())
    final_size = _check_queue_bounds(queue, "після зупинки потоків")

    for r in readers:
        if r.get("bad_read") is not None:
            op_name, val = r["bad_read"]
            raise InvariantError(f"читач отримав некоректне значення {val!r} при {op_name}()")

    all_puts = []
    all_takes = []
    for w in writers:
        if w.get("size_out_of_bounds") is not None:
            raise InvariantError(
                f"потік запису {w['thread']} зафіксував розмір черги поза 0..{CAPACITY}: "
                f"{w['size_out_of_bounds']}"
            )
        if w.get("bad_take") is not None:
            expected, got = w["bad_take"]
            raise InvariantError(
                f"потік запису {w['thread']} після put({expected!r}) вийняв {got!r}"
            )
        all_puts.extend(w.get("put_items", []))
        all_takes.extend(w.get("taken_items", []))

    # Перевіряємо, що кожен покладений елемент вийнято рівно один раз
    if len(all_puts) != len(set(all_puts)):
        raise InvariantError("виявлено дубльовані покладені елементи у записі")

    if len(all_takes) != len(set(all_takes)):
        raise InvariantError("деякі елементи були вийняті take() більше одного разу")

    puts_set = set(all_puts)
    takes_set = set(all_takes)
    missing = puts_set - takes_set
    unexpected = takes_set - puts_set
    if missing:
        raise InvariantError(f"не вийнято {len(missing)} покладених елементів, напр.: {next(iter(missing))!r}")
    if unexpected:
        raise InvariantError(f"вийнято {len(unexpected)} неіснуючих елементів, напр.: {next(iter(unexpected))!r}")
    if len(all_takes) != len(all_puts):
        raise InvariantError(
            f"кількість вийнятих елементів ({len(all_takes)}) не дорівнює кількості "
            f"покладених ({len(all_puts)})"
        )

    struct_inv["capacity"] = CAPACITY
    struct_inv["final_size"] = final_size
    struct_inv["total_put"] = len(all_puts)
    struct_inv["total_taken_once"] = len(all_takes)
    return struct_inv


# ---------------------------------------------------------------- статистика


def _sorted_values(arrays):
    """Злити масиви тривалостей потоків однієї ролі в один відсортований список."""
    total = sum(len(a) for a in arrays)
    if total == 0:
        return None
    merged = array("d")
    for a in arrays:
        merged.extend(a)
    return sorted(merged)


def order_index(q, n):
    """⌈q·N⌉ точно, у цілих числах: q береться як десятковий дріб (0,99 = 99/100),
    а не як двійкове наближення float."""
    frac = Fraction(str(q))
    k = -((-frac.numerator * n) // frac.denominator)
    return max(1, min(n, k))


def percentiles(arrays):
    """p_q = tau_(ceil(q*N)) — порядкова статистика, нумерація з одиниці."""
    data = _sorted_values(arrays)
    if data is None:
        return {f"p{int(q * 100)}": None for q in PERCENTILES}
    n = len(data)
    out = {}
    for q in PERCENTILES:
        out[f"p{int(q * 100)}"] = float(data[order_index(q, n) - 1])
    return out


def role_stats(per_thread, n_role, duration):
    """Зведення по ролі: X, x, перцентилі, w, cv, найбільший t_wait."""
    counts = [t["ops"] for t in per_thread]
    taus = [t["tau"] for t in per_thread]
    waits = [t["wait"] for t in per_thread]
    n_ops = sum(counts)
    wait_sum = sum(float(sum(w)) for w in waits)
    wait_max = max((max(w) for w in waits if len(w)), default=0.0)
    pct = percentiles(taus)
    k = len(counts)
    mu = n_ops / k if k else 0.0
    sigma = math.sqrt(sum((c - mu) ** 2 for c in counts) / k) if k else 0.0
    x = n_ops / duration
    p50, p99 = pct["p50"], pct["p99"]
    return {
        "threads": n_role,
        "ops": n_ops,
        "ops_per_thread": counts,
        "X": x,
        "x_per_thread": x / n_role if n_role else 0.0,
        "p50_us": p50 * 1e6 if p50 is not None else None,
        "p99_us": p99 * 1e6 if p99 is not None else None,
        "h": (p99 / p50) if p50 else None,
        "wait_sum_s": wait_sum,
        "wait_max_ms": wait_max * 1e3,
        "w": wait_sum / (n_role * duration) if n_role else 0.0,
        "mu": mu,
        "sigma": sigma,
        "cv": sigma / mu if mu else 0.0,
    }


def mean(a):
    return float(sum(a)) / len(a) if len(a) else 0.0


# ---------------------------------------------------------------- прогони


def _windows_conditions(sample_s=1.0):
    """Умови прогону на Windows: живлення, роздільність системного таймера і
    завантаження процесора іншими програмами перед стартом потоків стенду.
    """
    import ctypes
    from ctypes import wintypes

    out = {}

    class SYSTEM_POWER_STATUS(ctypes.Structure):
        _fields_ = [
            ("ACLineStatus", ctypes.c_ubyte),
            ("BatteryFlag", ctypes.c_ubyte),
            ("BatteryLifePercent", ctypes.c_ubyte),
            ("SystemStatusFlag", ctypes.c_ubyte),
            ("BatteryLifeTime", wintypes.DWORD),
            ("BatteryFullLifeTime", wintypes.DWORD),
        ]

    k32 = ctypes.WinDLL("kernel32")
    ps = SYSTEM_POWER_STATUS()
    if k32.GetSystemPowerStatus(ctypes.byref(ps)):
        out["ac_power"] = {0: False, 1: True}.get(ps.ACLineStatus)
        out["battery_percent"] = None if ps.BatteryLifePercent == 255 else ps.BatteryLifePercent
        out["battery_saver"] = bool(ps.SystemStatusFlag & 1)

    try:
        ntdll = ctypes.WinDLL("ntdll")
        lo, hi, cur = wintypes.ULONG(), wintypes.ULONG(), wintypes.ULONG()
        ntdll.NtQueryTimerResolution(ctypes.byref(lo), ctypes.byref(hi), ctypes.byref(cur))
        out["timer_resolution_ms"] = cur.value / 1e4
    except OSError:
        pass

    try:
        import re
        import subprocess

        txt = subprocess.run(
            ["powercfg", "/getactivescheme"], capture_output=True, timeout=5
        ).stdout.decode("ascii", "replace")
        m = re.search(r"[0-9a-fA-F-]{36}", txt)
        out["power_scheme_guid"] = m.group(0) if m else None
    except (OSError, subprocess.SubprocessError):
        pass

    def times():
        idle, kern, user = wintypes.FILETIME(), wintypes.FILETIME(), wintypes.FILETIME()
        k32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kern), ctypes.byref(user))

        def v(ft):
            return (ft.dwHighDateTime << 32) | ft.dwLowDateTime

        return v(idle), v(kern), v(user)

    i0, k0, u0 = times()
    time.sleep(sample_s)
    i1, k1, u1 = times()
    total = (k1 - k0) + (u1 - u0)
    out["background_cpu_percent"] = (
        round(100.0 * (total - (i1 - i0)) / total, 1) if total else None
    )
    return out


def host_info(conditions=None):
    info = {
        "python": platform.python_version(),
        "implementation": platform.python_implementation(),
        "platform": platform.platform(),
        "logical_cores": os.cpu_count(),
    }
    if conditions:
        info["conditions"] = conditions
    return info


def run_conditions():
    if sys.platform != "win32":
        return {}
    try:
        return _windows_conditions()
    except Exception as e:  # noqa: BLE001
        return {"error": f"{type(e).__name__}: {e}"}


def run_threads(lock_kind, n, capacity, warmup, duration, seed):
    cond = run_conditions()
    n_w = (n + 1) // 2
    n_r = n // 2
    valid_writers = tuple(tid for tid in range(1, n + 1) if tid % 2 == 1)
    queue = BoundedTaskQueue(capacity)
    lock = make_lock(lock_kind)
    state = [WARMUP]
    results = []
    threads = []
    for tid in range(1, n + 1):
        res = {"thread": tid, "role": "write" if tid % 2 else "read"}
        results.append(res)
        rnd = random.Random(seed + tid)
        if tid % 2:
            target, args = writer_loop, (queue, lock, state, rnd, tid, res)
        else:
            target, args = reader_loop, (queue, lock, state, rnd, valid_writers, res)
        th = threading.Thread(target=target, args=args, name=f"t{tid}", daemon=True)
        threads.append(th)
    for th in threads:
        th.start()
    time.sleep(warmup)
    state[0] = MEASURE
    t0 = time.perf_counter()
    time.sleep(duration)
    t1 = time.perf_counter()
    state[0] = STOP
    for th in threads:
        th.join(60)
    d = t1 - t0

    writers = [r for r in results if r["role"] == "write"]
    readers = [r for r in results if r["role"] == "read"]
    inv = verify_bench_invariants(queue, writers, readers)

    w = role_stats(writers, n_w, d)
    r = role_stats(readers, n_r, d)
    total_ops = w["ops"] + r["ops"]
    x_total = total_ops / d
    both = percentiles([x["tau"] for x in results])
    counts = [x["ops"] for x in results]
    mu = sum(counts) / len(counts)
    sg = math.sqrt(sum((c - mu) ** 2 for c in counts) / len(counts))
    wait_sum = w["wait_sum_s"] + r["wait_sum_s"]
    return {
        "mode": "threads",
        "lock": lock_kind,
        "n": n,
        "n_w": n_w,
        "n_r": n_r,
        "capacity": capacity,
        "warmup_s": warmup,
        "duration_s": d,
        "seed": seed,
        "write": w,
        "read": r,
        "total": {
            "ops": total_ops,
            "X": x_total,
            "phi_w": w["X"] / x_total if x_total else 0.0,
            "phi_r": r["X"] / x_total if x_total else 0.0,
            "p50_us": both["p50"] * 1e6 if both["p50"] is not None else None,
            "p99_us": both["p99"] * 1e6 if both["p99"] is not None else None,
            "wait_max_ms": max(w["wait_max_ms"], r["wait_max_ms"]),
            "w": wait_sum / (n * d),
            "cv": sg / mu if mu else 0.0,
        },
        "invariants": inv,
        "per_thread": [
            {"thread": x["thread"], "role": x["role"], "ops": x["ops"]} for x in results
        ],
        "host": host_info(cond),
    }


def run_single(lock_kind, n, capacity, warmup, duration, seed):
    cond = run_conditions()
    n_w = (n + 1) // 2
    n_r = n // 2
    queue = BoundedTaskQueue(capacity)
    lock = make_lock(lock_kind)
    state = [WARMUP]
    res = {}
    rnd = random.Random(seed)
    th = threading.Thread(
        target=single_loop,
        args=(queue, lock, state, rnd, n_w, n_r, res),
        daemon=True,
    )
    th.start()
    time.sleep(warmup)
    state[0] = MEASURE
    t0 = time.perf_counter()
    time.sleep(duration)
    t1 = time.perf_counter()
    state[0] = STOP
    th.join(60)
    d = t1 - t0

    inv = verify_bench_invariants(queue, [res["writer"]], [res["reader"]])
    w = role_stats([res["writer"]], 1, d)
    r = role_stats([res["reader"]], 1, d)
    total = w["ops"] + r["ops"]
    return {
        "mode": "single",
        "lock": lock_kind,
        "n": n,
        "ratio": f"{n_w}:{n_r}",
        "capacity": capacity,
        "duration_s": d,
        "write": w,
        "read": r,
        "total": {"ops": total, "X1": total / d},
        "invariants": inv,
        "host": host_info(cond),
    }


def run_cs(lock_kind, n, capacity, warmup, duration):
    cond = run_conditions()
    n_w = (n + 1) // 2
    n_r = n // 2
    queue = BoundedTaskQueue(capacity)
    lock = make_lock(lock_kind)
    state = [WARMUP]
    res = {}
    th = threading.Thread(
        target=cs_loop, args=(queue, lock, state, n_w, n_r, res), daemon=True
    )
    th.start()
    time.sleep(warmup)
    state[0] = MEASURE
    time.sleep(duration)
    state[0] = STOP
    th.join(60)

    inv = verify_bench_invariants(queue, [res["writer"]], [res["reader"]])
    t_cs_w = mean(res["cs_w"])
    t_cs_r = mean(res["cs_r"])
    t_bar = (n_w * t_cs_w + n_r * t_cs_r) / n
    return {
        "mode": "cs",
        "lock": lock_kind,
        "n": n,
        "n_w": n_w,
        "n_r": n_r,
        "capacity": capacity,
        "samples_w": len(res["cs_w"]),
        "samples_r": len(res["cs_r"]),
        "t_cs_w_us": t_cs_w * 1e6,
        "t_cs_r_us": t_cs_r * 1e6,
        "t_cs_bar_us": t_bar * 1e6,
        "x_limit": 1.0 / t_bar if t_bar else None,
        "invariants": inv,
        "host": host_info(cond),
    }


def print_summary(out):
    """Друк підсумків стенду: операції кожного потоку, X_w, X_r, p50 і p99 кожної
    ролі, найбільший t_wait, w_w і w_r, інваріанти С1."""
    m = out["mode"]
    print(f"режим {m}, замок {out['lock']}, n={out['n']}, D = {out.get('duration_s', 0):.3f} с")
    if m == "cs":
        print(f"  t_cs,w = {out['t_cs_w_us']:.3f} мкс ({out['samples_w']} операцій)")
        print(f"  t_cs,r = {out['t_cs_r_us']:.3f} мкс ({out['samples_r']} операцій)")
        print(
            f"  t_cs середній = {out['t_cs_bar_us']:.3f} мкс, межа 1/t_cs = "
            f"{out['x_limit']:.0f} оп/с"
        )
    elif m == "single":
        print(
            f"  X_1 = {out['total']['X1']:.0f} оп/с у пропорції {out['ratio']} "
            f"({out['total']['ops']} операцій)"
        )
    else:
        for t in out["per_thread"]:
            role = "запис" if t["role"] == "write" else "читання"
            print(f"  потік {t['thread']:>2} {role:<8} {t['ops']:>9} операцій")
        w, r, tot = out["write"], out["read"], out["total"]
        print(f"  X_w = {w['X']:.0f} оп/с, X_r = {r['X']:.0f} оп/с, X = {tot['X']:.0f} оп/с")
        print(
            f"  запис:   p50 {w['p50_us']:.2f} мкс, p99 {w['p99_us']:.2f} мкс, "
            f"w_w = {w['w']:.4f}, cv = {w['cv']:.4f}"
        )
        print(
            f"  читання: p50 {r['p50_us']:.2f} мкс, p99 {r['p99_us']:.2f} мкс, "
            f"w_r = {r['w']:.4f}, cv = {r['cv']:.4f}"
        )
        print(
            f"  найбільший t_wait запису = {w['wait_max_ms']:.3f} мс, "
            f"читання = {r['wait_max_ms']:.3f} мс"
        )
        print(f"  phi_w = {tot['phi_w']:.4f}, phi_r = {tot['phi_r']:.4f}")
    inv = out["invariants"]
    print(
        f"  інваріанти: ok={inv['ok']}, місткість {inv['capacity']}, "
        f"фінальний розмір {inv['final_size']}, "
        f"покладено {inv['total_put']}, вийнято рівно 1 раз {inv['total_taken_once']}"
    )


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Стенд ЛР5 (варіант 21): обмежена черга С1 (місткість 64) під двома замками"
    )
    ap.add_argument("mode", choices=("threads", "single", "cs"))
    ap.add_argument("--lock", default="global", choices=("global", "rw", "rw-writer"))
    ap.add_argument(
        "--n", type=int, default=DEFAULT_N, help="кількість потоків стенду (за замовч. 9)"
    )
    ap.add_argument(
        "--capacity",
        type=int,
        default=CAPACITY,
        help="максимальна місткість черги С1 (за замовч. 64)",
    )
    ap.add_argument("--warmup", type=float, default=1.0)
    ap.add_argument("--duration", type=float, default=10.0)
    ap.add_argument("--seed", type=int, default=190519)
    ap.add_argument("--out", help="файл JSON для підсумку")
    a = ap.parse_args(argv)

    if a.capacity != CAPACITY:
        raise ValueError(f"Для варіанта 21 місткість черги має дорівнювати {CAPACITY}, отримано {a.capacity}")

    if a.mode == "threads":
        out = run_threads(a.lock, a.n, a.capacity, a.warmup, a.duration, a.seed)
    elif a.mode == "single":
        out = run_single(a.lock, a.n, a.capacity, a.warmup, a.duration, a.seed)
    else:
        out = run_cs(a.lock, a.n, a.capacity, a.warmup, a.duration)

    print_summary(out)
    if a.out:
        with open(a.out, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=2)
        print(f"підсумок: {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
