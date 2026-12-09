"""Структура С1 варіанта 21: обмежена черга задач місткістю 64.

Синхронізації тут немає зовсім: замок накладає стенд ([lab5/bench.py]), щоб той самий
код структури працював і під глобальним замком, і під RWLock. Вбудовані dict/set/deque
та queue.Queue не використовуються — черга побудована на власному масиві фіксованої
місткості з кільцевою індексацією (head / tail).
"""

QUEUE_CAPACITY = 64


class InvariantError(AssertionError):
    pass


class QueueFullError(OverflowError):
    pass


class QueueEmptyError(IndexError):
    pass


class BoundedTaskQueue:
    """Обмежена черга задач фіксованої місткості 64 (структура С1).

    Операції запису: ``put``, ``take``, ``clear``.
    Операції читання: ``size``, ``peek``, ``is_empty``, ``is_full`` — не змінюють
    жодного поля ні черги, ні її слотів.
    """

    __slots__ = (
        "capacity",
        "_buf",
        "_head",
        "_tail",
        "_size",
        "_put_count",
        "_take_count",
        "_max_size",
    )

    def __init__(self, capacity=QUEUE_CAPACITY):
        if not isinstance(capacity, int) or isinstance(capacity, bool) or capacity != QUEUE_CAPACITY:
            raise ValueError(f"місткість черги С1 має дорівнювати {QUEUE_CAPACITY}")
        self.capacity = capacity
        self._buf = [None] * capacity
        self._head = 0
        self._tail = 0
        self._size = 0

        # лічильники для перевірки інваріантів після прогону
        self._put_count = 0
        self._take_count = 0
        self._max_size = 0

    # ---------- запис ----------

    def put(self, item):
        """Додає задачу item у хвіст черги. Піднімає QueueFullError при переповненні."""
        if self._size >= self.capacity:
            raise QueueFullError(f"черга заповнена (місткість {self.capacity})")
        self._buf[self._tail] = item
        self._tail = (self._tail + 1) % self.capacity
        self._size += 1
        self._put_count += 1
        if self._size > self._max_size:
            self._max_size = self._size

    def take(self):
        """Виймає та повертає задачу з голови черги. Піднімає QueueEmptyError, якщо черга порожня."""
        if self._size <= 0:
            raise QueueEmptyError("черга порожня")
        item = self._buf[self._head]
        self._buf[self._head] = None
        self._head = (self._head + 1) % self.capacity
        self._size -= 1
        self._take_count += 1
        return item

    def clear(self):
        """Очищає чергу та скидає зайняті слоти у None."""
        while self._size > 0:
            self._buf[self._head] = None
            self._head = (self._head + 1) % self.capacity
            self._size -= 1
            self._take_count += 1
        self._head = 0
        self._tail = 0

    # ---------- читання ----------

    def size(self):
        """Повертає поточну кількість елементів у черзі (0..64)."""
        return self._size

    def peek(self):
        """Повертає перший елемент із голови черги без його видалення або None, якщо порожня."""
        if self._size == 0:
            return None
        return self._buf[self._head]

    def is_empty(self):
        return self._size == 0

    def is_full(self):
        return self._size >= self.capacity

    # ---------- перевірка інваріантів ----------

    def check_invariants(self):
        """Інваріанти С1:
        - місткість черги дорівнює 64;
        - поточний розмір _size лежить у межах 0..64;
        - індекси _head та _tail лежать у межах 0..capacity-1;
        - для кільцевого буфера виконується співвідношення (_head + _size) % capacity == _tail;
        - зайняті слоти не містять None, а вільні слоти рівні None;
        - фактична кількість зайнятих слотів збігається з _size та _put_count - _take_count.
        """
        if self.capacity != QUEUE_CAPACITY:
            raise InvariantError(f"місткість {self.capacity} != {QUEUE_CAPACITY}")
        if not (0 <= self._size <= self.capacity):
            raise InvariantError(f"розмір {self._size} поза межами 0..{self.capacity}")
        if not (0 <= self._head < self.capacity):
            raise InvariantError(f"індекс _head={self._head} поза межами 0..{self.capacity - 1}")
        if not (0 <= self._tail < self.capacity):
            raise InvariantError(f"індекс _tail={self._tail} поза межами 0..{self.capacity - 1}")
        if len(self._buf) != self.capacity:
            raise InvariantError(f"довжина буфера {len(self._buf)} != {self.capacity}")

        expected_tail = (self._head + self._size) % self.capacity
        if self._tail != expected_tail:
            raise InvariantError(
                f"порушено кільцевий інваріант: _tail={self._tail}, очікувалось {expected_tail}"
            )

        occupied_indices = set()
        idx = self._head
        for _ in range(self._size):
            if self._buf[idx] is None:
                raise InvariantError(f"зайнятий слот за індексом {idx} містить None")
            occupied_indices.add(idx)
            idx = (idx + 1) % self.capacity

        non_none_slots = 0
        for slot_idx, val in enumerate(self._buf):
            if val is not None:
                non_none_slots += 1
                if slot_idx not in occupied_indices:
                    raise InvariantError(f"вільний слот за індексом {slot_idx} містить значення {val!r}")

        if non_none_slots != self._size:
            raise InvariantError(
                f"кількість не-None слотів ({non_none_slots}) != _size ({self._size})"
            )
        if self._put_count - self._take_count != self._size:
            raise InvariantError(
                f"put_count ({self._put_count}) - take_count ({self._take_count}) != _size ({self._size})"
            )

        return {
            "ok": True,
            "capacity": self.capacity,
            "size": self._size,
            "max_size": self._max_size,
            "head": self._head,
            "tail": self._tail,
            "put_count": self._put_count,
            "take_count": self._take_count,
        }

    def fingerprint(self):
        """Повний знімок стану структури для перевірки, що операції читання нічого не змінюють."""
        slots_snapshot = tuple((i, id(val), val) for i, val in enumerate(self._buf))
        return (self._head, self._tail, self._size, slots_snapshot)
