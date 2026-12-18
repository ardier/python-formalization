"""Differential test of `cs_from_double` (Python/bltinmodule.c:2831-2835): the Lean model vs CPython 3.15.2.

`cs_from_double` is the initialisation step of the improved Kahan-Babuska compensated
summation (Neumaier): it takes a `double x` and returns the `CompensatedSum {hi := x,
lo := 0}`. It is a `static inline` helper of `builtin_sum_impl`, not a Python builtin,
so the difftest runs it as a `typeobj` scenario: the scenario defines a `cs_from_double`
that mirrors the C body over Python floats (which are binary64), and the top-level probes
of `cs_from_double(...)` run the Lean model (Row.lean) instead. The rest of the scenario
runs as `TypeObj.runScenario` runs it.

Edge-heavy arguments: signed zeros, +-1, the 2^53 precision boundary, the largest and
smallest finite doubles, subnormals, the infinities, a NaN, and random values across the
whole exponent range. `cs_from_double` has no `if`, no iterator and no dunder, so there
are no error branches to reach: every probe passes one exact float and must come back as
the tuple `(x, 0.0)`. NaN and the infinities have no source-text literal (see
`typeobj_diff.fl`), so they are bound to names first, as `fam_float` does.

Usage: python3 row_diff.py [--cases N] [--seed S]
"""

import common
import typeobj_diff as T
from typeobj_diff import call, lit, name

# Edge-heavy finite float arguments: every boundary that matters for a pass-through of a
# double. The infinities and the NaN are not literals (typeobj_diff.fl); they are bound
# to the names nan / inf / ninf below.
FINITE_EDGES = [
    0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 0.25, -0.25, 0.1, -0.1,
    2.0 ** 53, -(2.0 ** 53), 2.0 ** 53 + 2.0, -(2.0 ** 53 + 2.0),
    1.7976931348623157e308, -1.7976931348623157e308,    # DBL_MAX
    2.2250738585072014e-308, -2.2250738585072014e-308,   # smallest normal
    5e-324, -5e-324,                                      # smallest subnormal
    123.456, -123.456, 1e308, -1e308, 1e-308, -1e-308,
]


def rand_float(rng):
    """A random finite double across the whole exponent range, sign included."""
    return rng.uniform(-1.0, 1.0) * 2.0 ** rng.randint(-1074, 1023)


def fam_cs_from_double(g):
    """Define `cs_from_double` mirroring the C body, then probe it over edge floats."""
    r = g.rng
    # def cs_from_double(x): return (x, 0.0)  -- the CompensatedSum {hi := x, lo := 0}.
    body = [["ret", ["tuple", [name("x"), T.fl(0.0)]]]]
    params = {"pos": ["x"], "posonly": 0, "kwonly": [], "varargs": None, "varkw": None,
              "defaults": [], "kwdefaults": []}
    g.main.append(["def", "cs_from_double", "cs_from_double", params, g.code(body)])
    # The infinities and the NaN have no source-text literal; bind them to names.
    g.main.append(["assign", "nan", call(name("float"), lit("nan"))])
    g.main.append(["assign", "inf", call(name("float"), lit("inf"))])
    g.main.append(["assign", "ninf", call(name("float"), lit("-inf"))])
    specials = [name("nan"), name("inf"), name("ninf")]
    for _ in range(r.randrange(3, 12)):
        k = r.random()
        if k < 0.60:
            arg = T.fl(r.choice(FINITE_EDGES))
        elif k < 0.80:
            arg = r.choice(specials)
        else:
            arg = T.fl(rand_float(r))
        g.probe(call(name("cs_from_double"), arg))


def gen_case(rng):
    g = T.G(rng)
    fam_cs_from_double(g)
    return {"mod": "bltin", "fn": "cs_from_double", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
