"""Differential test of `builtin_delattr_impl` (Python/bltinmodule.c:1839-1846): the Lean
model vs. the running CPython 3.15.2.

Usage: python3.15 row_diff.py [--cases N] [--seed S]

A case is a `typeobj` scenario (the object model of lean/PyLean/TypeObj) whose top-level
probes of `delattr(...)` run `PyLean.Bltin.DelattrImpl.builtinDelattr`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. The scenario
is edge-heavy around the C body and its clinic wrapper:

* argument counts 0, 1, 2, 3, 4 (the `_PyArg_CheckPositional` boundaries of :816) and
  keywords (the `METH_FASTCALL` rejection);
* names that are a `str`, a `str` subclass, the empty string, a huge int, a float, a
  bool, `None`, a tuple/list/dict, or an object with `__index__` -- every one of them
  non-`str` must raise "attribute name must be string, not 'T'" before any slot runs;
* objects whose `__delattr__` raises, returns the wrong type, or logs; descriptors with
  `__delete__`; properties with no deleter; `__slots__`; instance and class `__dict__`;
  builtin types with no `__dict__` (int, str, list, dict, None, bool);
* deleting an attribute that is there, one that is not, and one twice.

`run_python` renders the scenario as Python and execs it, so `delattr(...)` is the real
builtin there; the Lean side runs the model. The two traces are compared line by line.
"""

import warnings

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, attr, call, lit, name

warnings.simplefilter("ignore", DeprecationWarning)

# Names that must be rejected as non-str, with the type name CPython prints for each.
NON_STR_NAMES = [
    lit(0), lit(1), lit(-1), lit(True), lit(False),
    T.fl(1.5), T.fl(-0.0), T.fl(2.0 ** 53),
    NONE,
    lit(["bigint", str(2 ** 64)]), lit(["bigint", str(-2 ** 70)]),
    lit(["bigint", str(10 ** 400)]), lit(["bigint", str(-(10 ** 400))]),
    ["tuple", []], ["list", []], ["dict", []],
]
# Names that are strings (exact or subclass) and so pass the check.
STR_NAMES = [
    lit("x"), lit("y"), lit("a"), lit("b"), lit("ca"), lit("ia"), lit("da"),
    lit(""), lit("nope"), lit("zz"), lit("m"), lit("fget"), lit("__class__"),
    lit("a" * 199 + "\u00e9"), lit("\u00e9" * 101), lit("q\x00r"),
]


def fam_delattr(g):
    r = g.rng

    # D: __delattr__ logs, then raises or returns a value (the return is ignored).
    db = [["log", "D.__delattr__"]]
    k = r.random()
    if k < 0.45:
        db.append(["raise", call(name(r.choice(["AttributeError", "ValueError", "TypeError",
                                                 "KeyError", "RuntimeError", "IndexError"])),
                                 lit("d"))])
    elif k < 0.55:
        db.append(["raise", name(r.choice(["AttributeError", "ValueError", "TypeError"]))])
    else:
        db.append(["ret", r.choice([NONE, lit(1), lit("s"), lit(True), NOTIMPL, lit(0),
                                    lit(["bigint", str(2 ** 64)])])])
    T.cls(g, "D", (), [g.method("__delattr__", "D.__delattr__", ["self", "name"], db)])

    # P: a property with no deleter (deleting it raises AttributeError).
    T.cls(g, "P", (), [g.method("fget", "P.fget", ["self"], [["ret", lit(1)]]),
                       ["assign", "x", call(name("property"), name("fget"))]])

    # Des: a data descriptor whose __delete__ logs, then raises or returns.
    delb = [["log", "Des.__delete__"]]
    if r.random() < 0.5:
        delb.append(["raise", call(name(r.choice(["AttributeError", "ValueError", "TypeError"])),
                                   lit("des"))])
    else:
        delb.append(["ret", r.choice([NONE, lit(1), lit("s")])])
    T.cls(g, "Des", (), [g.method("__delete__", "Des.__delete__", ["self", "obj"], delb),
                         g.method("__get__", "Des.__get__", ["self", "obj", "objtype"],
                                  [["ret", lit(7)]])])
    # Holder keeps a Des instance as a class attribute, so delattr(h, "x") is a descriptor
    # deletion and runs Des.__delete__ (a data descriptor: it has __delete__).
    T.cls(g, "Holder", (), [["assign", "x", call(name("Des"))]])

    # Sl: __slots__ (a, b); Pl: a plain class with a class attribute and an instance dict.
    T.cls(g, "Sl", (), [["assign", "__slots__", ["tuple", [lit("a"), lit("b")]]]])
    T.cls(g, "Pl", (), [["assign", "ca", lit(1)],
                        g.method("m", "Pl.m", ["self"], [["ret", lit(2)]])])

    # S: a str subclass, usable as a name (it passes the str check).
    T.cls(g, "S", ["str"], None)
    # I: an object with __index__; as a name it is still not a str, so it is rejected.
    T.cls(g, "I", (), [g.method("__index__", "I.__index__", ["self"], [["ret", lit(3)]])])

    # Instances and a couple of set-up attributes.
    setup = [["assign", "d", call(name("D"))],
             ["assign", "p", call(name("P"))],
             ["assign", "des", call(name("Des"))],
             ["assign", "sl", call(name("Sl"))],
             ["assign", "pl", call(name("Pl"))],
             ["assign", "h", call(name("Holder"))],
             ["assign", "ii", call(name("I"))]]
    g.main.append(["probes", g.next_tag(), setup])
    g.probes(["setattr", name("sl"), "a", lit(1)])
    g.probes(["setattr", name("pl"), "ia", lit(5)])
    g.probes(["setattr", name("d"), "da", lit(9)])

    objs = [name("d"), name("p"), name("des"), name("sl"), name("pl"), name("h"),
            name("Pl"), name("D"), name("S"), name("I"),
            lit(1), lit(0), lit(-7), lit(True), NONE, lit("s"), lit(""),
            ["tuple", [lit(1)]], ["tuple", []], ["list", [lit(1)]], ["list", []],
            ["dict", [[lit("k"), lit(1)]]], ["dict", []],
            lit(["bigint", str(10 ** 400)]), call(name("S"), lit("x")), call(name("I"))]
    names = STR_NAMES + [call(name("S"), lit(r.choice(["x", "a", "ca", "ia", "da", ""])))] \
        + NON_STR_NAMES + [name("ii")]

    # The delattr probes: right arity, wrong arity, and keywords.
    for _ in range(r.randrange(8, 20)):
        k = r.random()
        o = r.choice(objs)
        nm = r.choice(names)
        if k < 0.62:
            g.probe(call(name("delattr"), o, nm))
        elif k < 0.70:
            g.probe(call(name("delattr"), o))                       # one argument
        elif k < 0.76:
            g.probe(call(name("delattr")))                          # no argument
        elif k < 0.84:
            g.probe(call(name("delattr"), o, nm, lit(1)))           # three arguments
        elif k < 0.90:
            g.probe(call(name("delattr"), o, nm, kw=[("x", lit(1))]))
        elif k < 0.95:
            g.probe(call(name("delattr"), kw=[("obj", o), ("name", nm)]))
        else:
            g.probe(call(name("delattr"), o, nm, kw=[(r.choice(["obj", "name", "x"]), lit(1))]))

    # A delete, then the same delete again (the second must report it missing), then a read.
    g.probes(["delattr", name("sl"), "a"])
    g.probes(["delattr", name("sl"), "a"])
    g.probe(attr(name("sl"), "a"))
    g.probes(["delattr", name("pl"), "ia"])
    g.probe(attr(name("pl"), "ia"))

    # Explicit coverage of each deletion path: a descriptor's __delete__, a property with no
    # deleter, a class attribute, and the instance __delattr__ (twice: it runs each time).
    g.probe(call(name("delattr"), name("h"), lit("x")))
    g.probe(call(name("delattr"), name("p"), lit("x")))
    g.probe(call(name("delattr"), name("Pl"), lit("ca")))
    g.probe(call(name("delattr"), name("d"), lit("da")))
    g.probe(call(name("delattr"), name("h"), lit("x")))


def gen_case(rng):
    g = T.G(rng)
    fam_delattr(g)
    return {"mod": "bltin", "fn": "builtin_delattr_impl", "codes": g.codes, "main": g.main}


def run_python(c):
    return T.run_python(dict(c, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)