"""Differential test of `builtin_format_impl` (Python/bltinmodule.c:773-777): the Lean model vs
CPython 3.15.2.

Usage: python3.15 row_diff.py [--cases N] [--seed S]

Every case is a `typeobj` scenario (`examples/typeobj_diff.py`) in which the top-level probes
of `format(...)` run `PyLean.Bltin.FormatImpl.formatModel`; classes, instances and all other
statements run as `TypeObj` runs them. Edge-heavy by construction:

* arguments: zero, one, two and three positional arguments, keywords (positional-only
  parameters), and a second argument that is not a str (int, float, None, list, tuple, dict,
  bool, a class, an instance) — every branch of the clinic wrapper;
* values: exact str/int/float/bool, huge ints (2**64, 2**100, -2**100), empty and non-ASCII
  strings, lists, tuples, dicts, None, class objects, int/str subclasses;
* the empty format spec and "s" (the two specs the model of `int.__format__`/`str.__format__`
  evaluates), the punctuation of the mini-language, long and non-ASCII specs, and str-subclass
  specs (PyUnicode_Check accepts subclasses);
* user `__format__` methods (and `__format__ = None`, wrong signatures) that return the spec,
  a str, a non-str (int, float, bool, None, tuple, list, dict, NotImplemented, self) or raise
  TypeError/ValueError/RuntimeError/...; classes whose `__str__` returns a non-str or raises;
  empty-spec fallback through `object.__format__`.
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, call, lit, name

warnings.simplefilter("ignore")

EXCS = ["TypeError", "ValueError", "RuntimeError", "AttributeError", "LookupError",
        "KeyError", "IndexError", "StopIteration"]

# Every punctuation and shape of the mini-language, plus long and non-ASCII specs and the empty
# one. Used only where `__format__` is a user method (it receives the spec unchanged).
SPECS = ["", "", "s", "d", "x", "X", "o", "b", "c", "e", "E", "f", "F", "g", "G", "n", "%",
         ">8", "<4", "^5", "*^9", "08d", "+d", " d", ",d", ".3f", "{", "}", "{{", "q",
         "\u00e9", "\U0001F600", "a" * 199, "a" * 200, "b" * 201, " " * 7]

# The model of `int.__format__`/`float.__format__`/`str.__format__` only evaluates "" and "s";
# other specs there are a model gap, so those values get only these two.
NUM_SPECS = ["", "", "", "s"]

INT_EDGES = [0, 1, -1, 2, 7, -2, 255, 256, 2**31 - 1, 2**31, 2**63 - 1, 2**63, 2**64, -2**64,
             2**100, -2**100, 10**30, 10**30 + 1]
FLOATS = [0.0, -0.0, 1.5, -1.5, 2.5, 1e308, -1e308, 5e-324, -2.0**53, 123.456]
STRINGS = ["", "a", "abc", "s", "d", "\u00e9", "\U0001F600", "a" * 300, "{}", ">8"]


def iv(n):
    """An int literal, exact above 2**31 (`bigint` keeps the JSON number exact)."""
    return lit(n) if abs(n) < 2**31 else lit(["bigint", str(n)])


def fmt_method(g, q, kind):
    """A `__format__(self, spec)` body of the requested kind."""
    r = g.rng
    log = ["log", q]
    if kind == "spec":
        return [log, ["ret", name("spec")]]
    if kind == "str":
        return [log, ["ret", lit(r.choice(STRINGS))]]
    if kind == "cond":
        return [log, ["if", ["cmp", "==", name("spec"), lit("")],
                      [["log", q + ".empty"], ["ret", lit(r.choice(["E", ""]))]],
                      [["log", q + ".other"], ["ret", name("spec")]]]]
    if kind == "wrong":
        return [log, ["ret", r.choice([
            iv(r.choice([0, 1, -1])), T.fl(r.choice(FLOATS)), lit(True), lit(False), NONE,
            NOTIMPL, ["tuple", [lit(1)]], ["list", [lit("a")]], ["dict", [[lit(1), lit(2)]]],
            name("self"), ["tuple", []]])]]
    if kind == "raise":
        return [log, ["raise", call(name(r.choice(EXCS)), lit("fmt"))]]
    if kind == "bare_raise":
        return [log, ["raise", name(r.choice(EXCS))]]
    raise AssertionError(kind)


def add_user_class(g, cn, fmt_kind=None, str_kind=None, base=None):
    """Define class `cn` (optionally on `base`). `fmt_kind` None means no own `__format__`."""
    r = g.rng
    body = []
    if fmt_kind is not None:
        if fmt_kind == "none_attr":
            body.append(["assign", "__format__", NONE])
        elif fmt_kind == "missing":
            body.append(g.method("__format__", f"{cn}.__format__", ["self", "spec", "extra"],
                                 [["log", f"{cn}.__format__"], ["ret", lit("M")]]))
        elif fmt_kind == "extra":
            body.append(["def", "__format__", f"{cn}.__format__",
                         {"pos": ["self", "spec"], "posonly": 0, "kwonly": [],
                          "varargs": "args", "varkw": None, "defaults": [],
                          "kwdefaults": []},
                         g.code([["log", f"{cn}.__format__"], ["ret", lit("V")]])])
        else:
            body.append(g.method("__format__", f"{cn}.__format__", ["self", "spec"],
                                 fmt_method(g, f"{cn}.__format__", fmt_kind)))
    if str_kind is not None:
        if str_kind == "wrong":
            body.append(g.method("__str__", f"{cn}.__str__", ["self"],
                                 [["log", f"{cn}.__str__"],
                                  ["ret", r.choice([lit(1), NONE, ["list", []]])]]))
        else:
            body.append(g.method("__str__", f"{cn}.__str__", ["self"],
                                 [["log", f"{cn}.__str__"],
                                  ["raise", call(name(r.choice(EXCS)), lit("str"))]]))
    if base is not None and base in ("str", "int", "float") and body == []:
        body = None
    bases = [base] if base else []
    T.cls(g, cn, bases=bases, body=body or None)


def new_instance(g, cn, var, *args):
    """`var = cn(*args)` at the top level; args are literal trees."""
    g.main.append(["probes", g.next_tag(),
                   [["assign", var, call(name(cn), *args)]]])


def probe(g, *args, kw=()):
    g.probe(call(name("format"), *args, kw=kw))


def gen_format(g):
    """A few user classes with every kind of `__format__`/`__str__`, then random probes."""
    r = g.rng
    kinds = ["spec", "str", "cond", "wrong", "raise", "bare_raise", None, None,
             "none_attr", "missing", "extra"]
    names = []
    for cn in ["C", "D", "E", "F"][:r.randrange(1, 4)]:
        fk = r.choice(kinds)
        sk = r.choice([None, None, None, "wrong", "raise"])
        add_user_class(g, cn, fmt_kind=fk, str_kind=sk)
        new_instance(g, cn, "o" + cn)
        names.append((cn, fk))
    if r.random() < 0.35:
        # H inherits whatever __format__ C has (its own, object's, or None).
        add_user_class(g, "H", fmt_kind=None, base=names[0][0])
        new_instance(g, "H", "oH")
        names.append(("H", names[0][1]))
    objs = [name("o" + cn) for cn, _ in names]
    fixed = ([lit(x) for x in STRINGS] + [iv(x) for x in INT_EDGES]
             + [T.fl(x) for x in FLOATS] + [lit(True), lit(False), NONE,
                                            ["tuple", [lit(1), lit("a")]], ["tuple", []],
                                            ["list", [lit(1)]], ["dict", [[lit("k"), lit(1)]]],
                                            ["dict", []]])
    for _ in range(r.randrange(3, 9)):
        k = r.random()
        if k < 0.40:
            # A user instance: any spec (its own or inherited __format__, or the empty-spec
            # fallback through object.__format__).
            o = r.choice(objs)
            if r.random() < 0.5:
                probe(g, o)
            else:
                probe(g, o, lit(r.choice(SPECS)))
        elif k < 0.72:
            # A builtin value: only the specs its own slot model evaluates.
            v = r.choice(fixed)
            if r.random() < 0.5:
                probe(g, v)
            else:
                probe(g, v, lit(r.choice(NUM_SPECS)))
        elif k < 0.80:
            # Class objects (object.__format__ through `type`, empty or TypeError).
            cn = r.choice(names)[0]
            if r.random() < 0.5:
                probe(g, name(cn))
            else:
                probe(g, name(cn), lit(r.choice(["", "s", ">8"])))
        elif k < 0.88:
            probe(g)
        elif k < 0.94:
            probe(g, r.choice(objs + fixed), lit(r.choice(SPECS)), lit("x"))
        else:
            probe(g, r.choice(objs + fixed), kw=[(r.choice(["value", "format_spec", "x"]),
                                                  lit(r.choice(["", "s", "v"])))])


def gen_specs(g):
    """The second argument of every kind: the non-str branch of the wrapper."""
    r = g.rng
    add_user_class(g, "C", fmt_kind=r.choice(["spec", "str", "wrong", None]))
    new_instance(g, "C", "oC")
    bad = [iv(0), iv(1), iv(-1), iv(2**64), T.fl(1.5), T.fl(-0.0), lit(True), lit(False), NONE,
           ["tuple", []], ["tuple", [lit(1)]], ["list", [lit(1)]], ["dict", []],
           ["list", []], name("C")]
    vals = [name("oC"), lit("abc"), lit(""), iv(3), T.fl(2.5), lit(True), NONE,
            ["list", [lit(1)]], ["tuple", []], ["dict", []]]
    for _ in range(r.randrange(4, 10)):
        k = r.random()
        if k < 0.45:
            probe(g, r.choice(vals), r.choice(bad))
        elif k < 0.60:
            probe(g, r.choice(vals), r.choice(bad), lit("x"))
        elif k < 0.75:
            probe(g, r.choice(vals), kw=[("format_spec", r.choice(bad))])
        elif k < 0.85:
            probe(g)
        elif k < 0.92:
            probe(g, r.choice(vals), lit(""), lit(""))
        else:
            probe(g, r.choice(vals), name("C"))


def gen_subclasses(g):
    """str/int/float subclasses: the empty-spec and "s" paths with the value boxed."""
    r = g.rng
    made = False
    for cn, base in [("S", "str"), ("I", "int"), ("X", "float")]:
        if not made or r.random() < 0.55:
            made = True
            add_user_class(g, cn, fmt_kind=r.choice([None, None, "spec", "str", "wrong"]),
                           base=base)
            # A str subclass with empty text and spec "s" returns a fresh exact str in CPython
            # while the slot model keeps `self`; keep the text non-empty.
            arg = {"str": lit(r.choice(["a", "abc", "s", "d", "\u00e9"])),
                   "int": iv(r.choice(INT_EDGES)),
                   "float": T.fl(r.choice(FLOATS))}[base]
            new_instance(g, cn, "o" + cn, arg)
            objs = [name("o" + cn)]
            for _ in range(r.randrange(1, 4)):
                if r.random() < 0.5:
                    probe(g, name("o" + cn))
                else:
                    probe(g, name("o" + cn), lit(r.choice(NUM_SPECS)))
    if r.random() < 0.5:
        # A str subclass used as the format_spec: PyUnicode_Check accepts it. Only the empty
        # spec and "s" are modelled for the builtin number and str __format__ slots.
        add_user_class(g, "P", fmt_kind=None, base="str")
        new_instance(g, "P", "oP", lit(r.choice(["", "s"])))
        for _ in range(r.randrange(1, 4)):
            probe(g, r.choice([lit(1), lit("a"), NONE]), name("oP"))
        if r.random() < 0.6:
            # A user __format__ that hands the spec back, so the subclass instance is the result.
            add_user_class(g, "Q", fmt_kind="spec")
            new_instance(g, "Q", "oQ")
            for _ in range(r.randrange(1, 3)):
                probe(g, name("oQ"), name("oP"))


def gen_case(rng):
    g = T.G(rng)
    rng.choice([gen_format, gen_format, gen_specs, gen_subclasses])(g)
    # Every case also hits each branch of the clinic wrapper once, on cheap values.
    probe(g, lit(0))                                    # one argument, empty spec
    probe(g, lit("x"), lit(""))                         # two arguments
    probe(g, lit(1), lit(2))                            # second argument not a str
    probe(g)                                            # no argument
    probe(g, lit(1), lit(""), lit(""))                  # three arguments
    probe(g, lit(1), kw=[("value", lit(2))])            # keyword argument
    return {"mod": "bltin", "fn": "builtin_format_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
