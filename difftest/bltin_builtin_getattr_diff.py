"""Differential test of `builtin_getattr` (Python/bltinmodule.c:1315-1334), Lean model vs. CPython 3.15.2.

A case is a `typeobj` scenario (`lean/PyLean/TypeObj`, see examples/typeobj_diff.py) whose
top-level probes of `getattr(...)` run `PyLean.Bltin.Getattr.getattrCall`; the classes,
instances and every other statement run as the model runs them. The trace is compared line by
line, so the lookup order (instance dict, descriptor, class dict, `__getattribute__`,
`__getattr__`, and the world each leaves) is checked call by call.

Edge-heavy:
* the arity checks: 0, 1, 2, 3, 4 and 7 positional arguments, every boundary of
  `_PyArg_CheckPositional("getattr", nargs, 2, 3)`;
* keywords in every position (`getattr(x=1)`, `getattr(o, name=..)`, `getattr(o, n, y=..)`);
* names that are not `str`: ints (including huge ones), bools, None, floats, tuples, lists,
  instances and classes, their type names crossing the 200-byte cut of `%.200s`;
* `str` names that are present in the instance dict, on the class, inherited, methods,
  properties, data and non-data descriptors, `__class__`/`__dict__`, and missing names
  (including empty and 300-character names);
* objects whose `__getattribute__`, `__getattr__` or descriptor `__get__` returns junk, the
  object itself, `NotImplemented` or None, or raises AttributeError (which the 3-argument form
  turns into the default and the 2-argument form propagates) or another exception (which both
  forms propagate);
* defaults of every kind (None, ints, huge ints, strings, tuples, lists, dicts, instances,
  classes, the object looked up itself) on present and missing attributes, and builtin objects
  (`int`, `str`, `list`, `dict`, `object`, `type`, instances and class objects).

Usage: python3 row_diff.py [--cases N] [--seed S]
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name

warnings.simplefilter("ignore", DeprecationWarning)


def fl(x):
    """A float literal, by its bits (as examples/typeobj_diff.py's `fl`)."""
    import struct
    return lit(["float", str(int.from_bytes(struct.pack("<d", x), "little"))])


def rg_value(r):
    return r.choice([lit(11), lit("iv"), NONE, ["tuple", [lit("i"), lit(2)]]])


def hook_body(g, tag, kind):
    """`__getattr__(self, n)`: log, then a value, the name object, or an exception."""
    r = g.rng
    out = [["log", tag]]
    if kind == "value":
        out.append(["ret", r.choice([lit(7), lit("hook"), ["tuple", [lit("h"), lit(1)]], NONE,
                                     g.value()])])
    elif kind == "name":
        out.append(["ret", name("n")])
    elif kind == "attrerror":
        out.append(["raise", call(name("AttributeError"), lit("hook"))])
    else:
        out.append(["raise", call(name(r.choice(["ValueError", "TypeError", "KeyError",
                                                 "RuntimeError", "LookupError"])), lit("hook"))])
    return out


def getattribute_body(g, tag, kind):
    """`__getattribute__(self, n)`: log, then a value, self, or an exception."""
    r = g.rng
    out = [["log", tag]]
    if kind == "value":
        out.append(["ret", r.choice([lit(5), lit("ga"), NONE, ["tuple", [lit("a"), lit(1)]],
                                     g.value()])])
    elif kind == "self":
        out.append(["ret", name("self")])
    elif kind == "attrerror":
        out.append(["raise", call(name("AttributeError"), lit("ga"))])
    else:
        out.append(["raise", call(name(r.choice(["ValueError", "TypeError", "KeyError",
                                                 "RuntimeError"])), lit("ga"))])
    return out


def descriptor_stmts(g):
    """D, a descriptor: __get__ returns a value, the object or raises; sometimes data."""
    r = g.rng
    dbody = [["log", "D.__get__"]]
    k = r.random()
    if k < 0.5:
        dbody.append(["ret", r.choice([lit(7), lit("dv"), ["tuple", [lit(1), lit(2)]], NONE])])
    elif k < 0.7:
        dbody.append(["ret", name("obj")])
    else:
        dbody.append(["raise", call(name(r.choice(["AttributeError", "ValueError",
                                                   "TypeError"])), lit("dget"))])
    body = [g.method("__get__", "D.__get__", ["self", "obj", "objtype"], dbody)]
    if r.random() < 0.5:
        body.append(g.method("__set__", "D.__set__", ["self", "obj", "value"],
                             [["log", "D.__set__"]]))
    if r.random() < 0.25:
        body.append(["assign", "__set_name__", NONE])
    T.cls(g, "D", (), body)
    # N, a non-data descriptor: returns the instance it is looked up on.
    T.cls(g, "N", (), [g.method("__get__", "N.__get__", ["self", "obj", "objtype"],
                                [["log", "N.__get__"], ["ret", name("obj")]])])


def make_class(g):
    """A class with plain/missing attributes, a method, a property, a data descriptor, a
    non-data descriptor, and optionally user `__getattribute__`/`__getattr__` hooks."""
    r = g.rng
    cname = "B"
    body = [
        ["assign", "x", lit(7)],
        ["assign", "gone", NONE],
        g.method("f", "B.f", ["s"], [["log", "B.f"], ["ret", lit(6)]]),
        g.method("p", "B.p", ["s"], [["log", "B.p"], ["ret", lit(9)]]),
        ["assign", "p", call(name("property"), name("p"))],
        ["assign", "d", call(name("D"))],
        ["assign", "nd", call(name("N"))],
    ]
    has_ga = r.random() < 0.45
    if has_ga:
        k = r.random()
        if k < 0.15:
            body.append(["assign", "__getattribute__", attr(name("object"), "__getattribute__")])
        elif k < 0.3:
            body.append(g.method("__getattribute__", "B.__getattribute__", ["self", "n"],
                                 getattribute_body(g, "B.__getattribute__", "value")))
        else:
            kind = r.choice(["value", "self", "attrerror", "other"])
            body.append(g.method("__getattribute__", "B.__getattribute__", ["self", "n"],
                                 getattribute_body(g, "B.__getattribute__", kind)))
    has_hook = r.random() < 0.6
    if has_hook:
        kind = r.choice(["value", "value", "name", "attrerror", "other"])
        body.append(g.method("__getattr__", "B.__getattr__", ["self", "n"],
                             hook_body(g, "B.__getattr__", kind)))
    if r.random() < 0.4:
        # A base class: x and f are inherited, and so may be the hooks.
        abody = [["assign", "x", lit(3)],
                 g.method("f", "A.f", ["s"], [["log", "A.f"], ["ret", lit(4)]])]
        if r.random() < 0.4:
            abody.append(g.method("__getattr__", "A.__getattr__", ["self", "n"],
                                  hook_body(g, "A.__getattr__", r.choice(["value", "attrerror"]))))
        T.cls(g, "A", (), abody)
        T.cls(g, cname, ["A"], body)
    else:
        T.cls(g, cname, (), body)
    return has_ga, has_hook


def str_names(g, has_hook):
    names = ["x", "gone", "missing", "nope", "f", "p", "d", "nd", "__class__", "__dict__",
             "__getattribute__", "__getattr__", "", "é", "a b", "a'b", "x" * 300,
             "_private", "__slots__"]
    if has_hook:
        names += ["hook"]
    return names


def bad_names(g, longo):
    bad = [lit(0), lit(1), lit(-1), lit(["bigint", str(2 ** 100)]),
           lit(["bigint", str(-2 ** 100)]), lit(True), lit(False), NONE, fl(1.5), fl(-0.0),
           ["tuple", []], ["tuple", [lit(1)]], ["list", []], ["list", [lit(1), lit(2)]],
           ["dict", []], name("b"), name("D"), name("N"), name("object"), name("type"),
           name("int"), call(name("int")), name("len")]
    if longo is not None:
        bad.append(name(longo))
    return bad


def defaults(g, longo):
    d = [NONE, lit(0), lit(-1), lit(["bigint", str(2 ** 100)]), lit("dflt"), lit(""),
         lit(True), ["tuple", [lit(1)]], ["tuple", []], ["list", []],
         ["dict", [[lit("k"), lit("v")]]], name("b"), name("D"), name("int"),
         name("object"), call(name("int"))]
    if longo is not None:
        d.append(name(longo))
    return d


def fam_getattr(g):
    r = g.rng
    descriptor_stmts(g)
    _, has_hook = make_class(g)

    # The instance, with an instance-dict attribute.
    g.probes(["assign", "b", call(name("B"))])
    if r.random() < 0.7:
        g.probes(["setattr", name("b"), r.choice(["x", "inst", "p", "d"]), rg_value(r)])
    # A class with a long name, used as a non-str name object (its tp_name crosses the
    # 200-byte cut of "%.200s").
    longo = None
    if r.random() < 0.6:
        longo = r.choice(T.LONG_CLASS_NAMES)
        T.cls(g, longo, (), [["assign", "zz", lit(1)]])
        g.probes(["assign", "longo", call(name(longo))])

    objs = [name("b"), lit(1), lit(0), lit(-1), lit(["bigint", str(2 ** 100)]),
            lit(True), lit(False), NONE, lit(""), lit("abc"), lit("é😀"),
            ["list", [lit(1), lit(2)]], ["tuple", [lit(1)]], ["dict", [[lit(1), lit(2)]]],
            fl(1.5), name("int"), name("str"), name("list"), name("dict"), name("object"),
            name("type"), name("len"), name("abs"), call(name("int")), name("D"), name("N")]
    if longo is not None:
        objs.append(name("longo"))
    # A str subclass is still a valid attribute name (PyUnicode_Check, not exact str).
    has_sname = r.random() < 0.3
    if has_sname:
        T.cls(g, "S", ["str"], [])
        g.probes(["assign", "sname",
                  call(name("S"), lit(r.choice(["x", "gone", "missing", "hook"])))])

    snames = str_names(g, has_hook)
    bnames = bad_names(g, longo)
    defs = defaults(g, longo)

    # Always put the instance's interesting attributes through both forms: present (class
    # dict, instance dict, inherited), missing, method, property, descriptors, hooks.
    for n in r.sample(["x", "gone", "missing", "f", "p", "d", "nd", "__class__", "__dict__",
                       "hook"], r.randrange(4, 8)):
        if r.random() < 0.5:
            g.probe(call(name("getattr"), name("b"), lit(n)))
        else:
            g.probe(call(name("getattr"), name("b"), lit(n), r.choice(defs)))
    g.probe(call(name("getattr"), name("b"), r.choice(bnames)))
    g.probe(call(name("getattr"), name("b"), r.choice(bnames), r.choice(defs)))
    if has_sname:
        # On builtin objects only, so the trace never has to canonicalise the str subclass
        # itself (the scenario's canon renders it as its text on the Lean side).
        g.probe(call(name("getattr"), lit(1), name("sname")))
        g.probe(call(name("getattr"), lit(1), name("sname"), lit("sd")))

    for _ in range(r.randrange(3, 10)):
        k = r.random()
        if k < 0.06:
            # Arity: zero, one, four and seven arguments.
            form = r.choice(["none", "one", "four", "seven"])
            if form == "none":
                g.probe(call(name("getattr")))
            elif form == "one":
                g.probe(call(name("getattr"), r.choice(objs)))
            else:
                nargs = 4 if form == "four" else 7
                g.probe(call(name("getattr"), *[r.choice(objs + [lit("x")])
                                                for _ in range(nargs)]))
        elif k < 0.12:
            # A keyword in every position: the METH_FASTCALL check comes first.
            form = r.choice(["only", "two", "three", "after"])
            if form == "only":
                g.probe(call(name("getattr"), kw=[(r.choice(["name", "object", "default", "x"]),
                                                   lit("x"))]))
            elif form == "two":
                g.probe(call(name("getattr"), r.choice(objs),
                             kw=[(r.choice(["name", "object", "default", "x"]), lit("x"))]))
            elif form == "three":
                g.probe(call(name("getattr"), r.choice(objs), lit(r.choice(snames)),
                             kw=[(r.choice(["default", "x", "name"]), r.choice(defs))]))
            else:
                g.probe(call(name("getattr"), r.choice(objs), lit(r.choice(snames)),
                             r.choice(defs),
                             kw=[(r.choice(["default", "x", "name"]), lit(1))]))
        elif k < 0.42:
            # A name that is not a str: TypeError from the callee's name check.
            o = r.choice(objs)
            n = r.choice(bnames)
            if r.random() < 0.5:
                g.probe(call(name("getattr"), o, n))
            else:
                g.probe(call(name("getattr"), o, n, r.choice(defs)))
        else:
            # A str name: present, inherited, descriptor, hook, or missing.
            o = r.choice(objs)
            n = r.choice(snames)
            if r.random() < 0.45:
                g.probe(call(name("getattr"), o, lit(n)))
            else:
                g.probe(call(name("getattr"), o, lit(n), r.choice(defs)))


def gen_case(rng):
    g = T.G(rng)
    fam_getattr(g)
    return {"mod": "bltin", "fn": "builtin_getattr", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
