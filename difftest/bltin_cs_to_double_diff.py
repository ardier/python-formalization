"""Differential test of `cs_to_double` (Python/bltinmodule.c:2851-2860): the Lean model
vs CPython 3.15.2.

`cs_to_double` is the final step of the improved Kahan-Babuska compensated summation; it
is a `static inline` helper of `builtin_sum_impl`, so it takes no Python objects: a
`CompensatedSum` `{hi, lo}` (two `double`s) and returns the `double` for the sum. The C
body is one `if`:

    if (total.lo && isfinite(total.lo)) {   // Python/bltinmodule.c:2856
        return total.hi + total.lo;         // :2857
    }
    return total.hi;                        // :2859

The difftest runs it as a `typeobj` scenario: the scenario defines a `cs_to_double` that
mirrors the C body over Python floats (which are binary64), and the top-level probes of
`cs_to_double(...)` run the Lean model instead (the handler in Row.lean). The case
generator is edge-heavy on the only two things the body looks at, the two `double`s:

* `lo`, which decides the branch, is driven onto every boundary of the `if`: `0.0` and
  `-0.0` (the C truthiness `total.lo` is false exactly there), `+inf`/`-inf` and `nan`
  (truthy but not `isfinite`), and finite non-zero values of every magnitude class
  (subnormal, normal, huge, the `2^53` exact-integer edges) that take the `hi + lo` arm;
* `hi`, the returned value, ranges over the same classes, including `-0.0` (the sign the
  comment at :2853-2855 says must not be lost) and the infinities and `nan` that make
  `hi + lo` overflow, cancel or stay indeterminate.

Every probe result is a `float`, compared by its exact `repr` on both sides.

Usage: python3 difftest/bltin_cs_to_double_diff.py [--cases N] [--seed S]
"""

import struct

import common
import typeobj_diff as T
from typeobj_diff import call, lit, name


def fl(x):
    """A finite float literal, by its bits. NaN and the infinities have no literal."""
    return lit(["float", str(int.from_bytes(struct.pack("<d", x), "little"))])


# Finite doubles at every magnitude class the body can see: signed zeros, +-1, the
# subnormal and normal extremes, the 2^53 exact-integer edges, and ordinary values.
EDGE = [
    0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.1, -0.1, 3.0, -3.0, 7.0,
    123.456, -123.456, 1e16, -1e16, 1e308, -1e308, 5e-324, -5e-324, 1e-308, -1e-308,
    2.0 ** 53, -(2.0 ** 53), 2.0 ** 53 + 2.0, -(2.0 ** 53 + 2.0),
    1.7976931348623157e308, 2.2250738585072014e-308, 4.0, -4.0, 1024.0, -1024.0,
]


def float_expr(r, is_lo):
    """An expression for one `double`. `lo` decides the branch, so it is driven onto the
    boundaries of the `if`; `hi` is the returned value and ranges over the same classes."""
    k = r.random()
    if is_lo:
        if k < 0.22:                       # the C truthiness `total.lo` is false here
            return r.choice([fl(0.0), fl(-0.0)])
        if k < 0.40:                        # truthy but not isfinite
            return r.choice([name("inf"), name("ninf")])
        if k < 0.55:                        # truthy but not isfinite
            return name("nan")
        return fl(r.choice(EDGE))           # finite, non-zero: takes the hi + lo arm
    if k < 0.10:
        return name("nan")
    if k < 0.18:
        return r.choice([name("inf"), name("ninf")])
    return fl(r.choice(EDGE))


def fam_cs_to_double(g):
    """One scenario: define `isfinite` and `cs_to_double` mirroring the C body, then probe
    `cs_to_double((hi, lo))` over edge-heavy doubles."""
    r = g.rng
    # NaN and the infinities have no float literal in the source text; bind them once.
    g.main.append(["assign", "nan", call(name("float"), lit("nan"))])
    g.main.append(["assign", "inf", call(name("float"), lit("inf"))])
    g.main.append(["assign", "ninf", call(name("float"), lit("-inf"))])

    # isfinite(x): C `isfinite`, over Python floats. False for nan (x != x) and for the
    # infinities; True otherwise.
    isfinite_body = [
        ["if", ["cmp", "!=", name("x"), name("x")], [["ret", lit(False)]], []],
        ["if", ["cmp", "==", name("x"), call(name("float"), lit("inf"))],
         [["ret", lit(False)]], []],
        ["if", ["cmp", "==", name("x"), call(name("float"), lit("-inf"))],
         [["ret", lit(False)]], []],
        ["ret", lit(True)],
    ]
    g.main.append(g.method("isfinite", "isfinite", ["x"], isfinite_body))

    # cs_to_double(total): the C body, Python/bltinmodule.c:2851-2860.
    #   hi = total[0]; lo = total[1];
    #   if (lo && isfinite(lo)) return hi + lo;   (:2856-2857)
    #   return hi;                                 (:2859)
    cs_body = [
        ["assign", "hi", ["sub", name("total"), lit(0)]],
        ["assign", "lo", ["sub", name("total"), lit(1)]],
        ["if", ["cmp", "!=", name("lo"), fl(0.0)],
         [["if", call(name("isfinite"), name("lo")),
           [["ret", ["bin", "+", name("hi"), name("lo")]]], []]],
         []],
        ["ret", name("hi")],
    ]
    g.main.append(g.method("cs_to_double", "cs_to_double", ["total"], cs_body))

    for _ in range(r.randrange(3, 10)):
        hi = float_expr(r, False)
        lo = float_expr(r, True)
        g.probe(call(name("cs_to_double"), ["tuple", [hi, lo]]))


def gen_case(rng):
    g = T.G(rng)
    fam_cs_to_double(g)
    return {"mod": "bltin", "fn": "cs_to_double", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
