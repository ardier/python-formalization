"""Differential test of `builtin_hex` (Python/bltinmodule.c:1889-1893): the Lean model vs CPython 3.15.2.

`hex` is the single call `PyNumber_ToBase(integer, 16)`: an `int`, `bool` or `int` subclass gives
its value's hexadecimal representation; any other object goes through `_PyNumber_Index`
(`__index__`), which may return an int, a non-int, or raise; a type without `__index__` raises
`TypeError`. Cases are `typeobj` scenarios (the object model of lean/PyLean/TypeObj) whose
top-level probes of `hex(...)` run the Lean model `PyLean.Bltin.Hex.hexModel`; the rest of each
scenario runs as `TypeObj.runScenario` runs it.

Edge-heavy: 0, +-1, the 15/16 digit boundary, powers of two and sixteen, huge ints of both signs
(the base-10 digit limit does not apply to base 16), bools, int subclasses, objects whose
`__index__` returns an int, a non-int, or raises, types without `__index__`, floats, strings,
None, containers, and wrong argument counts and keywords.

Usage: python3 row_diff.py [--cases N] [--seed S]
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name

# An __index__ that returns a bool is deprecated but still accepted (hex gives 0x1/0x0);
# the warning goes to stderr, not the trace.
warnings.simplefilter("ignore", DeprecationWarning)

# Ints at every edge of the base-16 conversion: 0, +-1, the one/two-digit boundary (15/16),
# powers of two, and huge values of both signs (no digit limit applies to base 16).
HEX_INTS = [0, 1, -1, 15, 16, -15, -16, 255, 256, -255, -256, 0xC0FFEE, -0xC0FFEE,
            2**31 - 1, 2**31, 2**63 - 1, 2**63, 2**64, 2**64 + 0x41, 2**100,
            -2**31, -2**63, -2**63 - 1, -2**64, -2**100]


def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


def fam_hex(g):
    """hex: ints at every edge, bools, int subclasses, objects whose __index__ returns an int,
    a non-int, or raises, types without __index__, and wrong argument counts and keywords."""
    r = g.rng
    # I: an object with __index__: an int at an edge, a non-int, or a raise.
    ib = [["log", "I.__index__"]]
    k = r.random()
    if k < 0.5:
        ib.append(["ret", iv(r.choice(HEX_INTS))])
    elif k < 0.62:
        ib.append(["ret", r.choice([NONE, lit("s"), lit(""), T.fl(1.5), T.fl(-0.0),
                                    ["tuple", []], ["list", [lit(1)]], lit(True), lit(False)])])
    elif k < 0.82:
        ib.append(["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                                "KeyError", "IndexError"])), lit("boom"))])
    else:
        ib.append(["raise", name(r.choice(["ValueError", "TypeError", "RuntimeError"]))])
    T.cls(g, "I", body=[g.method("__index__", "I.__index__", ["self"], ib)])
    # Sub: an int subclass (inherits int.__index__); Plain: no __index__ at all.
    T.cls(g, "Sub", ["int"], None)
    T.cls(g, "Plain")
    # SubIdx: an int subclass with its own __index__. PyNumber_ToBase takes the
    # PyLong_Check fast path for int subclasses, so the custom __index__ must not run.
    k = r.random()
    sib = [["log", "SubIdx.__index__"],
           ["ret", lit(42)] if k < 0.5 else
           ["raise", call(name("ValueError"), lit("no"))] if k < 0.75 else ["ret", lit("s")]]
    T.cls(g, "SubIdx", ["int"], body=[g.method("__index__", "SubIdx.__index__", ["self"], sib)])
    g.main.append(["probes", g.next_tag(),
                   [["assign", "oi", call(name("I"))],
                    ["assign", "os", call(name("Sub"), lit(r.choice([0, 1, -1, 7, 255, 256])))],
                    ["assign", "op", call(name("Plain"))],
                    ["assign", "ox", call(name("SubIdx"), lit(r.choice([0, 1, -1, 7, 255])))]]])
    objs = [name("oi"), name("os"), name("op"), name("ox")]
    ints = [iv(v) for v in (0, 1, -1, 15, 16, 255, 256, 2**64, -2**64, 2**100, -2**100,
                            True, False)]
    others = [NONE, lit("abc"), lit(""), T.fl(1.5), T.fl(-0.0), ["tuple", [lit(1)]],
              ["list", [lit(1)]], ["dict", [[lit("k"), lit(1)]]],
              name("int"), name("str"), name("float"), name("bytes"), name("object"),
              call(name("I"))]
    for _ in range(r.randrange(4, 12)):
        a = r.choice(objs * 2 + ints + others)
        k = r.random()
        if k < 0.72:
            g.probe(call(name("hex"), a))
        elif k < 0.8:
            g.probe(call(name("hex")))
        elif k < 0.9:
            g.probe(call(name("hex"), a, a))
        else:
            g.probe(call(name("hex"), kw=[("x", a)]))
    # A huge int past the base-10 digit limit (4300 digits), computed at runtime: hex has
    # no digit limit in base 16, on either side.
    if r.random() < 0.2:
        huge = ["bin", "*", ["bin", "**", lit(2), lit(9999)], ["bin", "**", lit(2), lit(9999)]]
        g.probe(call(name("hex"), huge))
        g.probe(call(name("hex"), ["un", "-", huge]))


def gen_case(rng):
    g = T.G(rng)
    fam_hex(g)
    return {"mod": "bltin", "fn": "builtin_hex", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
