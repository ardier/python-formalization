"""Differential test of `builtin_bin` (Python/bltinmodule.c:507-511): the Lean model vs CPython 3.15.2.

`bin` is `PyNumber_ToBase(integer, 2)`: an `int` (a `bool` or an `int` subclass included) is
formatted directly; any other object goes through `_PyNumber_Index`, so an object with `__index__`
is accepted and one without raises `TypeError`. Cases are `typeobj` scenarios whose top-level
probes of `bin(...)` run the Lean model: ints at every boundary (0, +-1, the C `long`/`long long`
edges, huge ints), bools, an object whose `__index__` returns an int, raises or returns a non-int,
non-ints without `__index__` (float, str, None, containers), and wrong argument counts/keywords.

Usage: python3 row_diff.py [--cases N] [--seed S]
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

# Edge-heavy int values: 0, +-1, the boundaries of the C code's tests, and huge ints.
BIN_INTS = [0, 1, -1, 2, -2, 3, -3, 7, -7, 255, 256,
            2**31 - 1, 2**31, 2**63 - 1, 2**63, 2**64, -(2**63), -(2**64),
            2**100, -(2**100), 2**200, True, False]
FLOATS = [0.0, -0.0, 1.5, -1.5, 1e308, -1e308, 5e-324, -5e-324, -2.0**53, 123.456]


def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_bin(g):
    """bin: ints at every boundary and bools, an object whose __index__ returns an int, raises or
    returns a non-int, non-ints without __index__ (float, str, None, containers), and wrong
    argument counts and keywords."""
    r = g.rng
    # I: an object with __index__ (bin accepts it through _PyNumber_Index), or that fails.
    ib = [["log", "I.__index__"]]
    k = r.random()
    if k < 0.6:
        ib.append(["ret", iv(r.choice(BIN_INTS))])
    elif k < 0.8:
        ib.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError"])),
                                 lit("idx"))])
    else:
        ib.append(["ret", r.choice([lit("s"), NONE, T.fl(1.5)])])
    T.cls(g, "I", body=[g.method("__index__", "I.__index__", ["self"], ib)])
    objs = ([iv(v) for v in BIN_INTS] +
            [NONE, lit("abc"), lit(""), lit("é\U0001F600"),
             ["tuple", [lit(1), lit(2)]], ["tuple", []],
             ["list", [lit(1)] * r.randrange(4)], ["dict", [[lit(1), lit(2)]]], ["dict", []],
             T.fl(r.choice(FLOATS)), call(name("I"))])
    for _ in range(r.randrange(4, 12)):
        a = r.choice(objs)
        k = r.random()
        if k < 0.8:
            g.probe(call(name("bin"), a))
        elif k < 0.87:
            g.probe(call(name("bin")))
        elif k < 0.94:
            g.probe(call(name("bin"), a, a))
        else:
            g.probe(call(name("bin"), kw=[("x", a)]))


def gen_case(rng):
    g = T.G(rng)
    fam_bin(g)
    return {"mod": "bltin", "fn": "builtin_bin", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)