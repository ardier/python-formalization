"""Differential test of `builtin_round_impl` (Python/bltinmodule.c:2695-2712): the Lean model
vs. the running CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

Edge-heavy `typeobj` scenarios (the object model of lean/PyLean/TypeObj).  User classes whose
`__round__` returns ints/floats/strings/None/containers/a wrong type, raises, is `None` or a
non-callable, or is inherited; floats at the rounding edges (banker's rounding, huge and negative
`ndigits`, subnormals, the large finite floats); types with no `__round__` (None, str, list,
tuple, dict); and every boundary of the clinic wrapper's argument parser (too many arguments, a
missing `number`, a parameter given by name and by position, an unknown keyword, with and without
the "Did you mean" suggestion).  Ints and bools are never the `number` argument: the library's
`int.__round__` is a stub, so `round(<int>)` is not modelled.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name


def iv(n):
    """An int literal; bigints by their decimal string."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


# Floats at the rounding edges: the .5 ties (banker's rounding), the large finite floats, the
# subnormal, and values whose decimal representation is inexact.
FLOATS = [0.0, -0.0, 0.5, 1.5, 2.5, -2.5, -1.5, 1.0, -1.0, 2.675, 0.1, 1e308, -1e308,
          5e-324, 2.0**53, 123.456]

# ndigits: None (the NoArgs branch), small, negative, and huge (CPython clamps these).
NDIGITS = [NONE, lit(0), lit(1), lit(-1), lit(2), lit(-2), lit(3), lit(-3), lit(10), lit(-10),
           iv(2**31), iv(-(2**31)), iv(2**40), iv(-(2**40))]

# Types with no __round__ (never int/bool): each raises the "doesn't define __round__" TypeError.
NO_ROUND = [NONE, lit("s"), lit(""), ["list", []], ["list", [lit(1)]], ["tuple", []],
            ["tuple", [lit(1), lit(2)]], ["dict", []], ["dict", [[lit("a"), lit(1)]]]]


def round_meth(g, cname, body, with_nd=True):
    """`def __round__(self[, n=None]): _log(...); <body>` as a class-body statement."""
    if with_nd:
        params = {"pos": ["self", "n"], "posonly": 0, "kwonly": [], "varargs": None, "varkw": None,
                  "defaults": [NONE], "kwdefaults": []}
    else:
        params = {"pos": ["self"], "posonly": 0, "kwonly": [], "varargs": None, "varkw": None,
                  "defaults": [], "kwdefaults": []}
    return ["def", "__round__", f"{cname}.__round__", params,
            g.code([["log", f"{cname}.__round__"]] + body)]


def ret_value(r):
    """A value for __round__ to return: int, float, str, None, bool, container or bigint."""
    k = r.random()
    if k < 0.30:
        return lit(r.choice([0, 1, -1, 2, -2, 7, -7, 100, 2**31, -(2**31)]))
    if k < 0.50:
        return T.fl(r.choice(FLOATS))
    if k < 0.65:
        return r.choice([lit("s"), lit(""), NONE, lit(True), lit(False)])
    if k < 0.80:
        return r.choice([["tuple", [lit(1)]], ["list", [lit(1)]], ["dict", []],
                         ["tuple", []], ["list", []]])
    return iv(r.choice([2**64, -(2**64), 2**100, -(2**100)]))


def fam_round(g):
    r = g.rng
    made = []

    def add(cname, body):
        T.cls(g, cname, body=body)
        made.append(cname)

    # __round__ returning n (shows the NoArgs/OneArg dispatch), a random value, a wrong type, or
    # raising; __round__ = None and a non-callable; and an inherited __round__.
    add("Rd", [round_meth(g, "Rd", [["ret", name("n")]])])
    add("Rc", [round_meth(g, "Rc", [["ret", ret_value(r)]])])
    add("Rw", [round_meth(g, "Rw", [["ret", lit("wrong")]])])
    exc = r.choice(["ValueError", "TypeError", "RuntimeError", "KeyError", "IndexError"])
    add("Rr", [round_meth(g, "Rr", [["raise", call(name(exc), lit("boom"))]])])
    add("Rn", [["assign", "__round__", NONE]])
    add("Rk", [["assign", "__round__", lit(7)]])
    T.cls(g, "RB", body=[round_meth(g, "RB", [["ret", lit(42)]])])
    made.append("RB")
    T.cls(g, "RD", [name("RB")])
    made.append("RD")

    # Instances of each class.
    objs = []
    for c in made:
        o = "o" + c
        g.main.append(["probes", g.next_tag(), [["assign", o, call(name(c))]]])
        objs.append(name(o))

    # The `number` argument: user instances, floats, and types with no __round__.  Never int/bool.
    numbers = objs + [T.fl(x) for x in FLOATS] + NO_ROUND

    for _ in range(r.randrange(5, 14)):
        k = r.random()
        if k < 0.50:
            # a valid call: number, with ndigits positional, by keyword, or number by keyword
            num = r.choice(numbers)
            args = [num]
            kw = []
            kr = r.random()
            if kr < 0.35:
                args.append(r.choice(NDIGITS))
            elif kr < 0.55:
                kw.append(("ndigits", r.choice(NDIGITS)))
            elif kr < 0.65:
                kw.append(("number", num))
                args = []
            g.probe(call(name("round"), *args, kw=kw))
        elif k < 0.62:
            g.probe(call(name("round")))                              # missing number
        elif k < 0.74:
            num = r.choice(numbers)
            g.probe(call(name("round"), num, num, num))               # too many positional
        elif k < 0.82:
            num = r.choice(numbers)
            g.probe(call(name("round"), num, num, kw=[("ndigits", lit(1))]))   # too many total
        elif k < 0.92:
            num = r.choice(numbers)
            bad = r.choice(["x", "numbr", "ndigit", "numbers", "zz", "Number"])
            g.probe(call(name("round"), num, kw=[(bad, lit(1))]))     # unexpected keyword
        else:
            num = r.choice(numbers)
            g.probe(call(name("round"), num, kw=[("number", num)]))   # number by name and position


def gen_case(rng):
    g = T.G(rng)
    fam_round(g)
    return {"mod": "bltin", "fn": "builtin_round_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)