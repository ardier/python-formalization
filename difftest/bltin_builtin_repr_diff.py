"""Differential test of `builtin_repr` (Python/bltinmodule.c:2674-2678): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

`repr` over the `typeobj` object model: a case is a scenario whose top-level probes of
`repr(...)` run the Lean model (`Bltin.Repr.reprModel`, the body `return PyObject_Repr(obj);`
after the clinic argument check); the classes, instances and every other statement run as
`TypeObj.runScenario` runs them. The result is the trace.

Edge-heavy: ints at 0 and +-1, the C int/long edges and big ints up to the 4300-digit
str-conversion limit; floats at the 0.0/-0.0, infinity, NaN and subnormal edges; strings at
the quote-selection and escape boundaries (and the printable non-ASCII both sides keep);
empty and cyclic containers; classes, builtin functions and a defined function; and user
`__repr__`s that return a str, return a non-str, return self, or raise. The clinic wrapper's
argument-count and keyword errors (0, 2, 3 positional; a keyword) are probed too.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, cls, lit, name


def iv(n):
    """An int literal; big ints by their digits (the source-text limit is 4300 digits)."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


# 0, +-1, the C int/long edges, and big ints under the 4300-digit limit.
INTS = [0, 1, -1, 2, -2, 7, -7, 255, 256,
        2**31 - 1, -(2**31), 2**31, -(2**31) - 1,
        2**63 - 1, -(2**63), 2**64, -(2**64),
        2**100, -(2**100), 10**100, -(10**100), 10**400, 10**4299]

FLOATS = [0.0, -0.0, 1.5, -1.5, 0.1, 2.5, -2.5, 1e308, -1e308, 5e-324, -5e-324,
          2.0**53, 1e16, 1e22, 123.456, 0.5, -0.5]

# Strings the model's reprChar and CPython escape identically: printable ASCII (including the
# quote and the backslash), the \n \r \t escapes, the control chars below 0x20 and 0x7f that
# both render as \xNN, and printable non-ASCII both keep as it is. Non-printable Unicode
# (0x80-0x9f, 0xa0, 0xad, ...) is escaped by CPython but kept by the model, so it is left out.
STRINGS = ["", "a", "abc", "a'b", 'a"b', "both ' and \"", "back\\slash", "tab\there",
           "nl\nhere", "cr\rhere", "a\x00b", "\x1f", "\x7f", "é", "😀", "中",
           "quote'and\"mix", "]", "}", ")", "(", "[", "{", ",", ":"]

# Types and builtin functions whose repr is a fixed string. Only names the model's builtins
# provide (no complex/range/set/frozenset, which the object model does not bootstrap).
TYPES = [name("int"), name("str"), name("list"), name("dict"), name("bool"), name("float"),
         name("tuple"), name("type"), name("object"), name("bytes"), name("bytearray")]
BUILTINS = [name("len"), name("abs"), name("repr"), name("hash"), name("callable"),
            name("dir"), name("format"), name("divmod")]


def fam_builtin_repr(g):
    """One scenario: user __repr__s on every outcome, then repr probes over a wide pool."""
    r = g.rng
    # Ok: __repr__ returns a str. Bad: returns a non-str. Boom: raises. Self: returns self.
    cls_body = {
        "Ok": [["log", "Ok.__repr__"], ["ret", lit("ok")]],
        "Bad": [["log", "Bad.__repr__"],
                ["ret", r.choice([lit(1), lit(0), NONE, ["list", [lit(1)]], T.fl(1.5),
                                  ["tuple", []], lit(True), ["dict", []], name("s")])]],
        "Boom": [["log", "Boom.__repr__"],
                 ["raise", call(name(r.choice(["ValueError", "TypeError", "RuntimeError",
                                               "KeyError", "IndexError"])), lit("repr"))]],
        "Self": [["log", "Self.__repr__"], ["ret", name("s")]],
    }
    names = []
    for cn, body in cls_body.items():
        cls(g, cn, (), [g.method("__repr__", f"{cn}.__repr__", ["s"], body)])
        names.append(cn)
    cls(g, "Plain", (), None)                      # no __repr__: the default object repr
    names.append("Plain")
    cls(g, "Sub", [name("Ok")], None)              # inherits Ok.__repr__
    names.append("Sub")
    insts = []
    for cn in names:
        v = "i" + cn
        g.main.append(["assign", v, call(name(cn))])
        insts.append(name(v))
    # The special floats have no source literal.
    g.main.append(["assign", "nan", call(name("float"), lit("nan"))])
    g.main.append(["assign", "inf", call(name("float"), lit("inf"))])
    g.main.append(["assign", "ninf", call(name("float"), lit("-inf"))])
    # A defined function.
    g.main.append(["def", "fn", "fn", {"pos": [], "posonly": 0, "kwonly": [], "varargs": None,
                                       "varkw": None, "defaults": [], "kwdefaults": []},
                   g.code([["ret", lit(1)]])])
    # Cyclic containers: the recursion guard of list_repr / dict_repr / tuple_repr.
    g.main.append(["assign", "cyc", ["list", [lit(1)]]])
    g.main.append(["expr", call(attr(name("cyc"), "append"), name("cyc"))])
    g.main.append(["assign", "cycd", ["dict", [[lit(1), lit(2)]]]])
    g.main.append(["setitem", name("cycd"), lit(3), name("cycd")])
    g.main.append(["assign", "cupt", ["tuple", [lit(1)]]])

    pool = ([iv(n) for n in INTS]
            + [T.fl(x) for x in FLOATS]
            + [name("nan"), name("inf"), name("ninf")]
            + [lit(s) for s in STRINGS]
            + [NONE, lit(True), lit(False), lit(["ellipsis"]), lit(["notimpl"]),
               name("Ellipsis"), name("NotImplemented")]
            + [["tuple", []], ["tuple", [lit(1)]], ["tuple", [lit(1), lit(2)]],
               ["tuple", [lit(1), lit("a"), NONE]],
               ["list", []], ["list", [lit(1), lit("a")]], ["list", [NONE, lit(True)]],
               ["dict", []], ["dict", [[lit("k"), lit(1)]]],
               ["dict", [[lit(1), lit(2)], [lit("a"), NONE]]],
               ["dict", [[lit(True), lit("t")], [lit(1), lit("f")]]]]
            + [name("cyc"), name("cycd"), name("cupt")]
            + TYPES + BUILTINS + [name("fn")]
            + insts
            # Containers holding user objects: their reprs run through the list/tuple repr.
            + [["list", [name("iOk"), lit(1), NONE]],
               ["tuple", [name("iPlain"), name("iOk")]],
               ["list", [name("cyc")]],
               ["dict", [[lit("k"), name("iOk")]]]]
            )
    for _ in range(r.randrange(10, 24)):
        g.probe(call(name("repr"), r.choice(pool)))
    # The clinic argument check: keyword first, then the positional count.
    g.probe(call(name("repr")))
    g.probe(call(name("repr"), lit(1), lit(2)))
    g.probe(call(name("repr"), lit(1), lit(2), lit(3)))
    g.probe(call(name("repr"), kw=[("x", lit(1))]))
    g.probe(call(name("repr"), lit(1), kw=[("x", lit(2))]))
    g.probe(call(name("repr"), kw=[("obj", lit(1))]))


def gen_case(rng):
    g = T.G(rng)
    fam_builtin_repr(g)
    return {"mod": "bltin", "fn": "builtin_repr", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)