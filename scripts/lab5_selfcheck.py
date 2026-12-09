"""Самоперевірка ЛР5 (варіант 21): коректність черги С1, замків і формул стенду.

Кожна перевірка має очікуваний і фактичний результат; підсумок пишеться в
``results/lab5/checks.md`` і ``results/lab5/checks.json``. Код виходу 0 — усі
перевірки, що мають вердикт, пройдені.

Запуск: python -m scripts.lab5_selfcheck
"""

import argparse
import glob
import json
import math
import os
import random
import statistics
import sys
import threading
import time

from lab5 import bench
from lab5.rwlock import GlobalLock, RWLock
from lab5.structure import (
    BoundedTaskQueue,
    InvariantError,
    QUEUE_CAPACITY,
    QueueEmptyError,
    QueueFullError,
)

RESULTS = []


def check(name, expected, actual, ok):
    """ok=None — інформаційний пункт без вердикту."""
    RESULTS.append({"name": name, "expected": expected, "actual": actual, "ok": ok})
    mark = "ІНФО" if ok is None else ("OK" if ok else "ПОМИЛКА")
    print(f"[{mark}] {name}: {actual}", flush=True)


# ---------------------------------------------------------------- структура С1


def check_differential(ops=200_000, capacity=QUEUE_CAPACITY, seed=21):
    """Черга С1 проти еталонної моделі на list Python місткістю 64."""
    rnd = random.Random(seed)
    queue = BoundedTaskQueue(capacity)
    model = []
    mismatches = 0
    seq = 0

    for _ in range(ops):
        op = rnd.randrange(4)
        if op in (0, 1):  # запис: put(x) з подальшим take()
            seq += 1
            x = (1, seq)
            model.append(x)
            exp_taken = model.pop(0)
            queue.put(x)
            got_taken = queue.take()
            if exp_taken != got_taken or queue.size() != len(model):
                mismatches += 1
        elif op == 2:  # читання: size()
            exp = len(model)
            got = queue.size()
            if exp != got:
                mismatches += 1
        else:  # читання: peek()
            exp = model[0] if model else None
            got = queue.peek()
            if exp != got:
                mismatches += 1

    inv = queue.check_invariants()
    check(
        "Черга С1 збігається з еталонною моделлю на 200 000 операцій",
        "0 розбіжностей, порожня черга після парних put+take, інваріанти виконані",
        f"{mismatches} розбіжностей, розмір {inv['size']}, "
        f"put_count {inv['put_count']}, take_count {inv['take_count']}",
        mismatches == 0 and inv["ok"],
    )


def check_capacity_bounds():
    """Перевірка місткості 0..64 та помилок при переповненні/спустошенні."""
    q = BoundedTaskQueue(QUEUE_CAPACITY)
    for i in range(1, QUEUE_CAPACITY + 1):
        q.put((1, i))

    full_ok = q.size() == QUEUE_CAPACITY and q.is_full() and q.peek() == (1, 1)

    overflow_raised = False
    try:
        q.put((1, QUEUE_CAPACITY + 1))
    except QueueFullError:
        overflow_raised = True

    popped = []
    while q.size() > 0:
        popped.append(q.take())

    empty_ok = len(popped) == QUEUE_CAPACITY and popped[0] == (1, 1) and popped[-1] == (1, QUEUE_CAPACITY)

    underflow_raised = False
    try:
        q.take()
    except QueueEmptyError:
        underflow_raised = True

    inv = q.check_invariants()
    check(
        "Межі місткості черги С1 (0..64)",
        "заповнюється до 64, переповнення і спустошення дають помилку, інваріанти виконані",
        f"full_ok={full_ok}, overflow={overflow_raised}, empty_ok={empty_ok}, "
        f"underflow={underflow_raised}, max_size={inv['max_size']}",
        full_ok and overflow_raised and empty_ok and underflow_raised and inv["ok"],
    )


def check_empty():
    q = BoundedTaskQueue(QUEUE_CAPACITY)
    res = (q.size(), q.peek(), q.is_empty(), q.is_full())
    inv = q.check_invariants()
    check(
        "Операції на порожній черзі С1",
        "size 0, peek None, is_empty True, is_full False, інваріанти виконані",
        f"{res}, інваріанти ok={inv['ok']}",
        res == (0, None, True, False) and inv["ok"],
    )


def check_invariant_detector():
    """Перевірка інваріантів має ловити кожне пошкодження черги С1."""

    def fresh():
        q = BoundedTaskQueue(QUEUE_CAPACITY)
        for i in range(1, 11):
            q.put((1, i))
        q.take()
        q.take()
        q.put((1, 11))
        return q

    cases = {}

    # 1. Хибний розмір _size
    q = fresh()
    q._size += 1
    cases["хибний розмір _size"] = q

    # 2. Порушення кільцевого інваріанту _tail
    q = fresh()
    q._tail = (q._tail + 1) % q.capacity
    cases["порушений _tail"] = q

    # 3. None у зайнятому слоті
    q = fresh()
    q._buf[q._head] = None
    cases["None у зайнятому слоті"] = q

    # 4. Сміття у вільному слоті
    q = fresh()
    free_idx = (q._head + q._size) % q.capacity
    q._buf[free_idx] = (999, 999)
    cases["дані у вільному слоті"] = q

    # 5. Невідповідність лічильників put_count / take_count
    q = fresh()
    q._put_count += 1
    cases["лічильники put/take"] = q

    caught = []
    for name, damaged in cases.items():
        try:
            damaged.check_invariants()
        except InvariantError:
            caught.append(name)

    check(
        "Перевірка інваріантів С1 ловить пошкодження",
        f"усі {len(cases)} пошкоджень дають InvariantError",
        f"спіймано {len(caught)} з {len(cases)}: {', '.join(caught)}",
        len(caught) == len(cases),
    )


# ---------------------------------------------------------------- замки (n = 9: 5 + 4)


def _exclusion_probe(lock, n_w, n_r, seconds, hold=0.0003):
    """Потоки тримають замок із time.sleep усередині (sleep відпускає GIL, тож
    перекриття, якщо замок його допускає, справді станеться) і рахують, хто всередині."""
    state = {"r": 0, "w": 0, "max_r": 0, "max_w": 0, "bad": 0, "ops_r": 0, "ops_w": 0}
    guard = threading.Lock()
    stop = [False]

    def writer():
        while not stop[0]:
            lock.acquire_write()
            with guard:
                state["w"] += 1
                if state["w"] > 1 or state["r"] > 0:
                    state["bad"] += 1
                state["max_w"] = max(state["max_w"], state["w"])
            time.sleep(hold)
            with guard:
                state["w"] -= 1
                state["ops_w"] += 1
            lock.release_write()

    def reader():
        while not stop[0]:
            lock.acquire_read()
            with guard:
                state["r"] += 1
                if state["w"] > 0:
                    state["bad"] += 1
                state["max_r"] = max(state["max_r"], state["r"])
            time.sleep(hold)
            with guard:
                state["r"] -= 1
                state["ops_r"] += 1
            lock.release_read()

    ths = (
        [threading.Thread(target=writer, daemon=True) for _ in range(n_w)]
        + [threading.Thread(target=reader, daemon=True) for _ in range(n_r)]
    )
    for t in ths:
        t.start()
    time.sleep(seconds)
    stop[0] = True
    for t in ths:
        t.join(10)
    state["alive"] = sum(t.is_alive() for t in ths)
    return state


def check_global_exclusion():
    s = _exclusion_probe(GlobalLock(), 5, 4, 1.5)
    inside = max(s["max_r"], s["max_w"])
    check(
        "Глобальний замок (n=9: 5+4): взаємне виключення",
        "усередині не більше одного потоку будь-якої ролі",
        f"найбільше одночасно: читачів {s['max_r']}, писців {s['max_w']}; порушень "
        f"{s['bad']}; операцій {s['ops_w']} + {s['ops_r']}",
        s["bad"] == 0 and inside == 1 and s["alive"] == 0,
    )


def check_rw_exclusion(policy):
    s = _exclusion_probe(RWLock(policy), 5, 4, 1.5)
    name = "перевага читача" if policy == "reader" else "перевага писця"
    check(
        f"RWLock ({name}, n=9: 5+4): писець виключний, читачі разом",
        "порушень 0; писців одночасно 1; читачів одночасно > 1",
        f"найбільше одночасно: читачів {s['max_r']}, писців {s['max_w']}; порушень "
        f"{s['bad']}; операцій запису {s['ops_w']}, читання {s['ops_r']}",
        s["bad"] == 0 and s["max_w"] == 1 and s["max_r"] > 1 and s["alive"] == 0,
    )
    return s


def check_policy_order(policy):
    """Читач R1 тримає замок; писець W стає в чергу; приходить читач R2.
    Перевага читача: R2 заходить раніше за W. Перевага писця: W раніше за R2."""
    lock = RWLock(policy)
    log = []
    lk = threading.Lock()

    def note(x):
        with lk:
            log.append(x)

    lock.acquire_read()  # R1

    def w():
        lock.acquire_write()
        note("W")
        time.sleep(0.02)
        lock.release_write()

    def r2():
        lock.acquire_read()
        note("R2")
        lock.release_read()

    tw = threading.Thread(target=w, daemon=True)
    tw.start()
    time.sleep(0.05)
    tr = threading.Thread(target=r2, daemon=True)
    tr.start()
    time.sleep(0.05)
    entered_while_r1 = list(log)
    lock.release_read()
    tw.join(5)
    tr.join(5)
    if policy == "reader":
        exp = ["R2", "W"]
        name = "перевага читача"
    else:
        exp = ["W", "R2"]
        name = "перевага писця"
    check(
        f"Політика RWLock ({name}): порядок входу",
        f"читач R1 тримає, писець W чекає, приходить читач R2 → {' → '.join(exp)}",
        f"поки тримав R1, увійшли: {entered_while_r1 or 'ніхто'}; порядок {' → '.join(log)}",
        log == exp,
    )


# ---------------------------------------------------------------- без замка


class NullLock:
    def acquire_read(self):
        pass

    def release_read(self):
        pass

    def acquire_write(self):
        pass

    def release_write(self):
        pass


def _switch_point():
    """Порожній виклик функції: точка, де CPython може перемкнути потік."""
    return None


class YieldingTaskQueue(BoundedTaskQueue):
    """Та сама черга С1, але між читанням _size/_tail і записом у кільцевий буфер
    стоїть виклик функції для детермінованого прояву гонки без замка."""

    __slots__ = ()

    def put(self, item):
        if self._size >= self.capacity:
            raise QueueFullError(f"черга заповнена (місткість {self.capacity})")
        tail = self._tail
        sz = self._size
        _switch_point()
        self._buf[tail] = item
        self._tail = (tail + 1) % self.capacity
        self._size = sz + 1
        self._put_count += 1
        if self._size > self._max_size:
            self._max_size = self._size


def _race_trial(q_cls, lock, seconds):
    """5 писців (як у варіанті n=9) без пауз виконують put(x)+take(), потім перевірка інваріантів."""
    q = q_cls(QUEUE_CAPACITY)
    stop = [False]

    def worker(tid):
        acq, rel = lock.acquire_write, lock.release_write
        seq = 0
        while not stop[0]:
            seq += 1
            x = (tid, seq)
            acq()
            q.put(x)
            q.take()
            rel()

    ths = [threading.Thread(target=worker, args=(i,), daemon=True) for i in range(5)]
    for t in ths:
        t.start()
    time.sleep(seconds)
    stop[0] = True
    for t in ths:
        t.join(10)
    try:
        q.check_invariants()
        return None
    except Exception as e:  # noqa: BLE001
        return f"{type(e).__name__}: {e}"


def check_races(seconds=2.0, tries=5):
    """Чи ловить стенд гонку в черзі С1 і чи усувають її замки."""
    default = sys.getswitchinterval()
    sys.setswitchinterval(1e-6)
    out = {}
    try:
        cases = [
            ("справжня С1, без замка", BoundedTaskQueue, NullLock),
            ("С1 із точкою перемикання, без замка", YieldingTaskQueue, NullLock),
            ("С1 із точкою перемикання, глобальний замок", YieldingTaskQueue, GlobalLock),
            ("С1 із точкою перемикання, RWLock читача", YieldingTaskQueue, lambda: RWLock("reader")),
            ("С1 із точкою перемикання, RWLock писця", YieldingTaskQueue, lambda: RWLock("writer")),
        ]
        for name, cls, mk in cases:
            out[name] = [_race_trial(cls, mk(), seconds) for _ in range(tries)]
    finally:
        sys.setswitchinterval(default)

    def broken(name):
        return [o for o in out[name] if o]

    real = broken("справжня С1, без замка")
    check(
        "Справжня черга С1 без замка, інтервал перемикання 1 мкс",
        "інформаційно: чи відтворюється гонка на цьому інтерпретаторі",
        f"порушено в {len(real)} з {tries} прогонів по {seconds:.0f} с",
        None,
    )
    inj = broken("С1 із точкою перемикання, без замка")
    check(
        "Перевірка інваріантів С1 бачить гонку",
        f"С1 з точкою перемикання без замка ламається хоча б в одному з {tries} прогонів",
        f"порушено в {len(inj)} з {tries}" + (f"; приклад: {inj[0]}" if inj else ""),
        len(inj) > 0,
    )
    locked = {k: len(broken(k)) for k in out if "замок" in k or "RWLock" in k}
    locked.pop("С1 із точкою перемикання, без замка", None)
    check(
        "Обидва замки усувають цю гонку в С1",
        f"0 порушень з {tries} для кожного замка",
        "; ".join(f"{k.split(', ', 1)[1]}: {v} з {tries}" for k, v in locked.items()),
        all(v == 0 for v in locked.values()),
    )
    return out


# ---------------------------------------------------------------- суміш операцій та інваріанти стенду


class CountingTaskQueue(BoundedTaskQueue):
    __slots__ = ("puts", "takes", "sizes", "peeks")

    def __init__(self, capacity):
        super().__init__(capacity)
        self.puts = 0
        self.takes = 0
        self.sizes = 0
        self.peeks = 0

    def put(self, item):
        self.puts += 1
        return super().put(item)

    def take(self):
        self.takes += 1
        return super().take()

    def size(self):
        self.sizes += 1
        return super().size()

    def peek(self):
        self.peeks += 1
        return super().peek()


def check_op_mix(seconds=2.0):
    """Перевірка робочого навантаження варіанта 21 на n=9 потоках:
    5 непарних потоків виконують put(x)+take(), 4 парних — size() і peek() порівну,
    після чого перевіряються інваріанти стенду."""
    queue = CountingTaskQueue(QUEUE_CAPACITY)
    lock = GlobalLock()
    state = [bench.MEASURE]
    n = 9
    valid_writers = tuple(tid for tid in range(1, n + 1) if tid % 2 == 1)
    res = [{"thread": tid, "role": "write" if tid % 2 else "read"} for tid in range(1, n + 1)]
    ths = []
    for r in res:
        tid = r["thread"]
        rnd = random.Random(2100 + tid)
        if tid % 2:
            ths.append(
                threading.Thread(
                    target=bench.writer_loop, args=(queue, lock, state, rnd, tid, r)
                )
            )
        else:
            ths.append(
                threading.Thread(
                    target=bench.reader_loop, args=(queue, lock, state, rnd, valid_writers, r)
                )
            )

    for th in ths:
        th.start()
    time.sleep(seconds)
    state[0] = bench.STOP
    for th in ths:
        th.join(10)

    writers = [r for r in res if r["role"] == "write"]
    readers = [r for r in res if r["role"] == "read"]
    inv = bench.verify_bench_invariants(queue, writers, readers)

    counted_w = sum(r["ops"] for r in writers)
    counted_r = sum(r["ops"] for r in readers)
    total_reads = queue.sizes + queue.peeks
    share_peek = queue.peeks / total_reads if total_reads else 0.0
    balance_ok = total_reads > 0 and abs(share_peek - 0.5) < 0.05

    ok = (
        inv["ok"]
        and counted_w == queue.puts == queue.takes
        and counted_r == total_reads
        and balance_ok
    )
    check(
        "Суміш операцій та інваріанти стенду (n=9, put+take / size+peek)",
        "put == take == N_w, size+peek == N_r приблизно 50/50, кожен елемент вийнято 1 раз",
        f"put/take/N_w: {queue.puts}/{queue.takes}/{counted_w}; "
        f"size/peek/N_r: {queue.sizes}/{queue.peeks}/{counted_r} (peek {share_peek:.1%}); "
        f"фінальний розмір {inv['final_size']}",
        ok,
    )


# ---------------------------------------------------------------- формули


def check_percentiles():
    data = [list(range(1, 101)), list(range(1, 201)), [5.0], list(range(1, 11))]
    got = []
    for d in data:
        arr = bench.array("d", d)
        p = bench.percentiles([arr])
        got.append((p["p50"], p["p99"]))
    exp = [(50.0, 99.0), (100.0, 198.0), (5.0, 5.0), (5.0, 10.0)]
    rnd = random.Random(3)
    vals = list(range(1, 1001))
    rnd.shuffle(vals)
    parts = [bench.array("d", vals[i::3]) for i in range(3)]
    p = bench.percentiles(parts)
    split_ok = (p["p50"], p["p99"]) == (500.0, 990.0)
    check(
        "Перцентиль p_q = τ_(⌈q·N⌉)",
        f"{exp} і (500, 990) на 1..1000, розбитому між трьома потоками",
        f"{got}; розбитий ряд: ({p['p50']:.0f}, {p['p99']:.0f})",
        got == exp and split_ok,
    )


def check_timer(calls=1_000_000):
    """Крок таймера і вартість одного виклику: обидва входять у виміряні t_cs і τ."""
    pc = time.perf_counter
    deltas = []
    for _ in range(200_000):
        a = pc()
        b = pc()
        deltas.append(b - a)
    steps = sorted(set(round(d * 1e9) for d in deltas if d > 0))[:3]
    costs = []
    for _ in range(5):
        t0 = pc()
        for _ in range(calls):
            pc()
        costs.append((pc() - t0) / calls * 1e9)
    cost = statistics.median(costs)
    info = time.get_clock_info("perf_counter")
    check(
        "Таймер perf_counter",
        "інформаційно: крок таймера і скільки один його виклик додає до t_cs",
        f"роздільність за системою {info.resolution * 1e9:.0f} нс; найменші ненульові "
        f"різниці {steps} нс; один виклик ≈ {cost:.0f} нс (медіана 5 серій по "
        f"{calls} викликів)",
        None,
    )
    return {"resolution_ns": info.resolution * 1e9, "steps_ns": steps, "call_ns": cost}


def check_recompute(out_dir):
    """Незалежний перерахунок метрик із сирих прогонів проти того, що записав стенд."""
    worst = 0.0
    n_checked = 0
    n_runs = 0
    problems = []
    for path in sorted(glob.glob(os.path.join(out_dir, "threads_*.json"))):
        for run in json.load(open(path, encoding="utf-8")):
            n_runs += 1
            d = run["duration_s"]
            for role, k in (("write", run["n_w"]), ("read", run["n_r"])):
                st = run[role]
                counts = [t["ops"] for t in run["per_thread"] if t["role"] == role]
                n_ops = sum(counts)
                mu = n_ops / k
                cv = math.sqrt(sum((c - mu) ** 2 for c in counts) / k) / mu
                pairs = [
                    (st["ops"], n_ops),
                    (st["X"], n_ops / d),
                    (st["x_per_thread"], n_ops / d / k),
                    (st["w"], st["wait_sum_s"] / (k * d)),
                    (st["cv"], cv),
                    (st["h"], st["p99_us"] / st["p50_us"]),
                ]
                for a, b in pairs:
                    rel = abs(a - b) / abs(b) if b else abs(a - b)
                    worst = max(worst, rel)
                    n_checked += 1
                    if rel > 1e-9:
                        problems.append((os.path.basename(path), role, a, b))
                if not 0 <= st["w"] <= 1:
                    problems.append((os.path.basename(path), role, "w поза 0..1", st["w"]))
            tot = run["total"]
            phi = run["write"]["X"] / (run["write"]["X"] + run["read"]["X"])
            for a, b in (
                (tot["X"], run["write"]["X"] + run["read"]["X"]),
                (tot["phi_w"], phi),
                (tot["phi_w"] + tot["phi_r"], 1.0),
            ):
                rel = abs(a - b) / abs(b)
                worst = max(worst, rel)
                n_checked += 1
                if rel > 1e-9:
                    problems.append((os.path.basename(path), "total", a, b))

    s = json.load(open(os.path.join(out_dir, "summary.json"), encoding="utf-8"))
    g, rw = s["global"], s["rw"]
    derived = {
        "S_n_global": g["total"]["X"] / s["x1_global"],
        "E_n_global": g["total"]["X"] / s["x1_global"] / g["n"],
        "S_n_rw": rw["total"]["X"] / s["x1_rw"],
        "E_n_rw": rw["total"]["X"] / s["x1_rw"] / rw["n"],
        "S_w": rw["write"]["X"] / g["write"]["X"],
        "S_r": rw["read"]["X"] / g["read"]["X"],
        "S_total": rw["total"]["X"] / g["total"]["X"],
        "rho": g["total"]["X"] * s["t_cs_bar_us"] / 1e6,
        "t_cs_bar_us": (g["n_w"] * s["t_cs_w_us"] + g["n_r"] * s["t_cs_r_us"]) / g["n"],
        "x_limit": 1e6 / s["t_cs_bar_us"],
    }
    for k, v in derived.items():
        rel = abs(s[k] - v) / abs(v)
        worst = max(worst, rel)
        n_checked += 1
        if rel > 1e-9:
            problems.append(("summary.json", k, s[k], v))
    check(
        "Незалежний перерахунок X, x, w, cv, h, φ, S, E, ρ, t̄_cs із сирих прогонів",
        "збіг із записаним стендом до 1e-9 відносної похибки, w у межах 0..1",
        f"перевірено {n_checked} величин у {n_runs} прогонах і summary.json; найбільша "
        f"відносна розбіжність {worst:.1e}; проблем {len(problems)}",
        not problems,
    )


def check_counters_vs_ops(out_dir):
    """Лічильники структури С1 (total_put) охоплюють і прогрів;
    різниця з N_w — це операції запису під час прогріву."""
    rows = []
    for path in ("threads_global.json", "threads_rw.json", "threads_rw-writer.json"):
        for run in json.load(open(os.path.join(out_dir, path), encoding="utf-8")):
            inv = run["invariants"]
            calls = inv["total_put"]
            rows.append((path, calls, run["write"]["ops"], calls - run["write"]["ops"]))
    ok = all(extra > 0 for *_, extra in rows)
    extras = [extra for *_, extra in rows]
    check(
        "Лічильники структури С1 (total_put) проти N_w",
        "викликів put у структурі більше за N_w рівно на операції прогріву (> 0)",
        f"надлишок {min(extras)}–{max(extras)} викликів на {len(rows)} прогонах",
        ok,
    )
    return rows


# ---------------------------------------------------------------- звіт


def write_md(path, extra):
    lines = [
        "# Самоперевірка ЛР5 (варіант 21: С1, місткість 64, n = 9)",
        "",
        "Згенеровано `python -m scripts.lab5_selfcheck`. ІНФО — пункт без вердикту.",
        "",
        "| # | Перевірка | Очікувано | Фактично | Вердикт |",
        "|---|---|---|---|---|",
    ]
    for i, r in enumerate(RESULTS, 1):
        v = "ІНФО" if r["ok"] is None else ("OK" if r["ok"] else "ПОМИЛКА")
        lines.append(f"| {i} | {r['name']} | {r['expected']} | {r['actual']} | {v} |")
    passed = sum(1 for r in RESULTS if r["ok"])
    total = sum(1 for r in RESULTS if r["ok"] is not None)
    lines += [
        "",
        f"**Пройдено {passed} з {total}**; інформаційних пунктів "
        f"{sum(1 for r in RESULTS if r['ok'] is None)}.",
        "",
    ]
    lines += extra
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def main(argv=None):
    ap = argparse.ArgumentParser(description="Самоперевірка ЛР5 (варіант 21)")
    ap.add_argument("--out-dir", default="results/lab5")
    a = ap.parse_args(argv)

    check_differential()
    check_capacity_bounds()
    check_empty()
    check_invariant_detector()
    check_global_exclusion()
    rw_r = check_rw_exclusion("reader")
    rw_w = check_rw_exclusion("writer")
    check_policy_order("reader")
    check_policy_order("writer")
    check_op_mix()
    check_percentiles()
    check_recompute(a.out_dir)
    rows = check_counters_vs_ops(a.out_dir)
    timer = check_timer()
    races = check_races()

    extra = [
        "## Лічильники структури С1 і прогрів",
        "",
        "| Файл | Викликів put(x) у структурі | N_w за D | Різниця (прогрів) |",
        "|---|---|---|---|",
    ]
    for path, calls, nw, ex in rows:
        extra.append(f"| {path} | {calls} | {nw} | {ex} |")
    extra += [
        "",
        "## Гонка без замка і з замками",
        "",
        "Інтервал перемикання потоків 1 мкс, 5 писців (n=9) без пауз, 5 прогонів по 2 с.",
        "",
        "| Варіант | Прогонів з порушенням | Перше порушення |",
        "|---|---|---|",
    ]
    for name, outs in races.items():
        bad = [o for o in outs if o]
        extra.append(f"| {name} | {len(bad)} з {len(outs)} | {bad[0] if bad else '—'} |")
    write_md(os.path.join(a.out_dir, "checks.md"), extra)
    with open(os.path.join(a.out_dir, "checks.json"), "w", encoding="utf-8") as f:
        json.dump(
            {
                "variant": 21,
                "structure": "С1",
                "capacity": QUEUE_CAPACITY,
                "n": 9,
                "checks": RESULTS,
                "timer": timer,
                "rw_reader_probe": rw_r,
                "rw_writer_probe": rw_w,
                "races": races,
                "counters": [
                    dict(zip(("file", "calls", "N_w", "extra"), r)) for r in rows
                ],
            },
            f,
            ensure_ascii=False,
            indent=2,
        )
    failed = [r for r in RESULTS if r["ok"] is False]
    print(
        f"\nпройдено {sum(1 for r in RESULTS if r['ok'])} з "
        f"{sum(1 for r in RESULTS if r['ok'] is not None)}; "
        f"звіт: {os.path.join(a.out_dir, 'checks.md')}"
    )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
