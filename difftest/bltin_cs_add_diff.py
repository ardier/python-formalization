"""Differential test of `cs_add` (Python/bltinmodule.c:2838-2848): the Lean model vs CPython 3.15.2.

Usage: python3 difftest/bltin_cs_add_diff.py [--cases N] [--seed S]

`cs_add` is a `static inline` helper, so CPython cannot call it directly; the scenario
defines a `cs_add` that mirrors the C body over Python floats (which are binary64), and
the top-level probes of `cs_add(...)` run the Lean model `PyLean.Bltin.CsAdd.csAddModel`
instead. Cases are edge-heavy: 0 and +-1 and +-0.0, both sides of the `fabs(hi) >= fabs(x)`
boundary, subnormals, DBL_MAX, infinities and NaNs, ints/strings/objects (which the model
refuses, as the C caller's `double` would have refused), and wrong argument counts and
keywords.
"""

import struct

import common
import typeobj_diff as T
from typeobj_diff import lit, name, call

# The model's messages, replicated by the scenario's `cs_add` so both sides agree.
KW_ERR = "cs_add() takes no keyword arguments"
SHAPE_ERR = "cs_add() takes a (hi, lo) tuple of floats and a float"

# `cs_add(total, x)` as a scenario function: `*args, **kw` so the clinic checks below can
# fire, exactly as the model's `csAddModel` does.
PARAMS = {"pos": [], "posonly": 0, "kwonly": [], "varargs": "args", "varkw": "kw",
          "defaults": [], "kwdefaults": []}

# Edge-heavy finite doubles: zeros (both signs), +-1, halves, the 2**53 neighbourhood where
# compensation kicks in, subnormals, DBL_MAX, and inexact decimals.
FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 3.0, -3.0, 1.5, -1.5,
          0.1, -0.1, 100.0, -100.0, 1e308, -1e308, 1.7976931348623157e308,
          5e-324, -5e-324, 2.0 ** 53, -(2.0 ** 53), 1e16, -1e16, 1e-300, -1e-300,
          1e6, 1e-6, 7.0, -7.0]


def fl(x):
    """A finite float literal, by its bits (inf/NaN have no literal; see `special`)."""
    return lit(["float", str(int.from_bytes(struct.pack("<d", x), "little"))])


def _typeerror(msg):
    return ["raise", call(name("TypeError"), msg)]


def csadd_body():
    """The body of the scenario's `cs_add(*args, **kw)`, as scenario statements."""
    s = []
    # if kw: raise TypeError(KW_ERR)
    s.append(["if", name("kw"), [_typeerror(lit(KW_ERR))], []])
    # if len(args) != 2: raise TypeError("cs_add() takes exactly 2 arguments (N given)")
    lenargs = call(name("len"), name("args"))
    msg = ["bin", "+", ["bin", "+", lit("cs_add() takes exactly 2 arguments ("),
                        call(name("str"), lenargs)], lit(" given)")]
    s.append(["if", ["cmp", "!=", lenargs, lit(2)], [_typeerror(msg)], []])
    # total = args[0]; x = args[1]
    s.append(["assign", "total", ["sub", name("args"), lit(0)]])
    s.append(["assign", "x", ["sub", name("args"), lit(1)]])
    # shape: total a 2-tuple of floats, x a float; else TypeError(SHAPE_ERR)
    for cond in (
        ["un", "not", ["is", call(name("type"), name("total")), name("tuple")]],
        ["cmp", "!=", call(name("len"), name("total")), lit(2)],
        ["un", "not", ["is", call(name("type"), ["sub", name("total"), lit(0)]), name("float")]],
        ["un", "not", ["is", call(name("type"), ["sub", name("total"), lit(1)]), name("float")]],
        ["un", "not", ["is", call(name("type"), name("x")), name("float")]],
    ):
        s.append(["if", cond, [_typeerror(lit(SHAPE_ERR))], []])
    # hi = total[0]; lo = total[1]; t = hi + x
    s.append(["assign", "hi", ["sub", name("total"), lit(0)]])
    s.append(["assign", "lo", ["sub", name("total"), lit(1)]])
    s.append(["assign", "t", ["bin", "+", name("hi"), name("x")]])
    # if abs(hi) >= abs(x): lo += (hi - t) + x   else: lo += (x - t) + hi   return (t, lo)
    cond = ["cmp", ">=", call(name("abs"), name("hi")), call(name("abs"), name("x"))]
    then_b = ["assign", "lo", ["bin", "+", name("lo"),
                               ["bin", "+", ["bin", "-", name("hi"), name("t")], name("x")]]]
    else_b = ["assign", "lo", ["bin", "+", name("lo"),
                               ["bin", "+", ["bin", "-", name("x"), name("t")], name("hi")]]]
    ret = ["ret", ["tuple", [name("t"), name("lo")]]]
    s.append(["if", cond, [then_b, ret], [else_b, ret]])
    return s


def gen_case(rng):
    g = T.G(rng)
    g.main.append(["def", "cs_add", "cs_add", PARAMS, g.code(csadd_body())])
    special = rng.random() < 0.35
    if special:
        g.main.append(["assign", "inf", call(name("float"), lit("inf"))])
        g.main.append(["assign", "ninf", call(name("float"), lit("-inf"))])
        g.main.append(["assign", "nan", call(name("float"), lit("nan"))])
    for _ in range(rng.randrange(1, 6)):
        k = rng.random()
        if k < 0.8:
            total = ["tuple", [fl(rng.choice(FLOATS)), fl(rng.choice(FLOATS))]]
            if special and rng.random() < 0.4:
                x = name(rng.choice(["inf", "ninf", "nan"]))
            else:
                x = fl(rng.choice(FLOATS))
            g.probe(call(name("cs_add"), total, x))
        elif k < 0.9:
            # both sides of the fabs(hi) >= fabs(x) boundary, including equality
            v = rng.choice([1.0, 2.0, 3.0, 0.5, 1e308, 5e-324, 2.0 ** 53])
            hi = v if rng.random() < 0.5 else -v
            x = v if rng.random() < 0.5 else -v
            total = ["tuple", [fl(hi), fl(rng.choice(FLOATS))]]
            g.probe(call(name("cs_add"), total, fl(x)))
        else:
            # malformed: wrong arity, a keyword, or a non-float argument
            m = rng.random()
            if m < 0.34:
                # wrong arity: 0, 1 or 3 positional arguments
                n = rng.choice([0, 1, 3])
                g.probe(call(name("cs_add"), *[fl(rng.choice(FLOATS)) for _ in range(n)]))
            elif m < 0.67:
                g.probe(call(name("cs_add"), ["tuple", [fl(1.0), fl(0.0)]], fl(2.0),
                             kw=[("y", lit(1))]))
            else:
                bad = rng.choice([lit(5), lit("s"), lit(None), lit(True),
                                  ["tuple", []], ["tuple", [fl(1.0)]],
                                  ["tuple", [fl(1.0), lit(2)]], ["tuple", [fl(1.0), lit("a")]]])
                g.probe(call(name("cs_add"), bad, fl(2.0)))
    return {"mod": "bltin", "fn": "cs_add", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)