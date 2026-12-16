"""Generate native prefix observations. Argument is the TM-0602 record.so directory."""

import dis
import gc
import importlib.util
import random
import sys
import weakref
from functools import cache
from pathlib import Path


spec = importlib.util.spec_from_file_location("record", Path(sys.argv[1]) / "record.so")
record = importlib.util.module_from_spec(spec)
spec.loader.exec_module(record)

m = sys.monitoring
m.use_tool_id(4, "read")
m.register_callback(4, m.events.INSTRUCTION, record.event)
seen = []
held = []


def weak_callback(ref):
    f = sys._getframe(1)
    seen.append((f.f_lasti, f.f_locals["x"] is incoming))


class Old:
    def __del__(self):
        f = sys._getframe(1)
        seen.append((f.f_lasti, f.f_locals["x"] is incoming))


class Plain:
    pass


def make_old():
    global link
    if mode == "del":
        return Old()
    if mode == "weak":
        v = Plain()
        link = weakref.ref(v, weak_callback)
        return v
    if mode == "list":
        return [[Old()]]
    if mode == "shared":  # finalizable, but the store's release is not the last
        held.append(Old())
        return held[-1]
    if mode == "last":
        return int(decimal)
    return number


@cache
def target(bound, slot, depth):
    padding = "".join(f"    v{k} = None\n" for k in range(slot))
    init = "    x = make_old()\n" if bound else ""
    if depth:
        end = "    return (" + "None, " * depth + "(x := incoming))"
    else:
        end = "    x = incoming\n    return x"
    ns = {}
    exec("def store():\n" + padding + init + end, globals(), ns)
    func = ns["store"]
    code = func.__code__
    op = next(inst for inst in reversed(list(dis.get_instructions(code)))
              if inst.opname == "STORE_FAST" and inst.argval == "x")
    assert op.arg == slot
    m.set_local_events(4, code, m.events.INSTRUCTION)
    return func, op.offset


def rows(rng):
    global mode, incoming, decimal, number
    for _ in range(17000):
        mode = rng.choice(("empty", "last", "held", "small", "del", "weak", "list", "shared"))
        slot = rng.choice((0, 1, 2, 3, 17, 65, 127, 255, 256, 300))
        depth = rng.choice((0, 1, 2, 3, 8))
        size = rng.choice((0, 1, 2, 3, 17, 65, 300))
        incoming = rng.choice((sys, object(), None, [None] * size, "🐍" * size,
                               rng.getrandbits(size * 30), (False,) * size))
        number = rng.choice((-5, 0, 1, 256)) if mode == "small" else (
            rng.choice((-1, 1)) * (257 + rng.getrandbits(size * 30)))
        decimal = str(number)
        f, i = target(mode != "empty", slot, depth)
        seen.clear()
        record.arm(f.__code__, i, slot)
        result = f()
        if depth:
            assert result[:-1] == (None,) * depth
            result = result[-1]
        assert result is incoming
        reason, before, after, same, pending = record.result()
        other, sp, sp_after, j = record.details()
        assert (before, after, pending) == (1, 1, 0)
        if mode in ("del", "weak", "list"):
            assert reason == "old" and seen == [(i, True)]
            yield mode, slot, i, 0, 0, depth + 1 + bool(depth), -1, seen[0][0], 1
        else:
            assert not seen and reason == "quiet" and same and j == i + 2
            assert (sp, sp_after) == (depth + 1 + bool(depth), depth + bool(depth))
            if mode == "last":
                assert other == 0
            if mode == "shared":
                assert other >= 1
            yield mode, slot, i, number, other, sp, sp_after, j, same


if __name__ == "__main__":
    assert sys.version_info[:3] == (3, 14, 4) and sys._is_gil_enabled()
    gc.disable()
    with (Path(__file__).resolve().parents[1] / "lean/.lake/k2.tsv").open("w") as out:
        for seed in (113, 574, 20261216):
            for row in rows(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
    Old.__del__ = lambda self: None  # the shared rows' objects die at exit, outside any store
