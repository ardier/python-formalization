"""Differential test of `builtin_oct` (Python/bltinmodule.c:2210-2214): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

A `typeobj` scenario (the object model of lean/PyLean/TypeObj, whose top-level probes of `oct`
run `Bltin.Oct.octModel`): ints at every boundary of the C code (0, +-1, the sign, the C int and
C long edges, huge ints past them), bools, an int subclass whose `__index__` must never be called
(`PyLong_Check` passes), objects with `__index__` that return ints at the edges, non-ints, `self`,
or raise, objects without `__index__` (None, str, float, list, tuple, dict, class objects), and
wrong argument counts and keywords (the clinic wrapper of `oct(integer) /`).
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

# Ints at every boundary of the C code: 0, +-1, the single-digit octal edges (7/8, 63/64),
# the C int and C long edges, and huge ints past them. Base 8 never reaches the base-10 digit
# limit, so every one of them formats.
OCT_INTS = [0, 1, -1, 7, -7, 8, -8, 63, -64, 64, -65, 255, -256, 511, -512,
            2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**63 - 1, 2**63, -2**63, -2**63 - 1,
            2**64, -2**64, 2**64 + 0x41, 2**100, -2**100]


def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_oct(g):
    """oct: the `PyLong_Check` branch (int, bool, int subclass) formats the value directly;
    any other object goes through `_PyNumber_Index`, whose `__index__` may return an int at
    the edges, a non-int, `self`, or raise; a type without `__index__` raises TypeError; the
    clinic wrapper refuses keywords and any argument count other than one."""
    r = g.rng
    # I: an object with __index__ (oct accepts it through _PyNumber_Index), or that fails.
    ib = [["log", "I.__index__"]]
    k = r.random()
    if k < 0.5:
        ib.append(["ret", iv(r.choice(OCT_INTS))])
    elif k < 0.6:
        ib.append(["ret", r.choice([NONE, lit("s"), lit(""), T.fl(1.5), ["tuple", []],
                                     ["list", [lit(1)]], lit(True)])])
    elif k < 0.7:
        ib.append(["raise", call(name(g.exc()), lit("boom"))])
    elif k < 0.8:
        ib.append(["raise", name(g.exc())])
    else:
        ib.append(["ret", name("self")])
    T.cls(g, "I", body=[g.method("__index__", "I.__index__", ["self"], ib)])
    # MyOct: an int subclass whose __index__ must never be called (PyLong_Check passes).
    T.cls(g, "MyOct", bases=["int"],
          body=[g.method("__index__", "MyOct.__index__", ["self"],
                         [["raise", call(name("AssertionError"),
                                         lit("oct called __index__ on an int"))]])])
    # S: a plain object, no __index__.
    T.cls(g, "S")
    # The argument pool: instances, class objects, ints at every boundary, bools, and the
    # other types _PyNumber_Index refuses.
    args = [call(name("I")), call(name("MyOct"), lit(5)), call(name("MyOct")),
            name("I"), name("MyOct"), name("S"), name("int"), name("str"),
            NONE, lit("abc"), lit(""), lit("\u00e9\U0001F600"), T.fl(1.5), T.fl(-0.0),
            ["tuple", [lit(1)]], ["list", [lit(1)]], ["dict", []], lit(True), lit(False)]
    args += [iv(v) for v in OCT_INTS]
    args += [iv(r.randrange(-2**70, 2**70)) for _ in range(3)]
    for _ in range(r.randrange(4, 12)):
        a = r.choice(args)
        k = r.random()
        if k < 0.7:
            g.probe(call(name("oct"), a))
        elif k < 0.8:
            g.probe(call(name("oct")))                     # no argument
        elif k < 0.9:
            g.probe(call(name("oct"), a, a))               # two arguments
        else:
            g.probe(call(name("oct"), a, kw=[("x", a)]))   # keyword


def gen_case(rng):
    g = T.G(rng)
    fam_oct(g)
    return {"mod": "bltin", "fn": "builtin_oct", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
