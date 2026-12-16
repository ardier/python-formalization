"""Differential test of `builtin_hasattr_impl` (Python/bltinmodule.c:1390-1403): the Lean
model vs CPython 3.15.2.

Usage: python3.15 row_diff.py [--cases N] [--seed S]

Each case is a `typeobj` scenario (`examples/typeobj_diff.py`) whose top-level probes of
`hasattr(...)` run the row's model.  The generated objects exercise every branch of
`PyObject_GetOptionalAttr`: generic lookup with instance and class dicts, data and non-data
descriptors, properties, `__getattr__`, a custom `__getattribute__` (delegating, answering
anything, or raising AttributeError / another exception), slots, metaclasses, and non-`str`
names (whose type name is printed, including the 200-byte cut).
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name

# Attribute names that exist somewhere in the scenarios, and names that do not.
PRESENT = ["x", "y", "z", "p", "d", "n", "m", "s", "slot", "clsattr", "__class__",
           "__dict__", "__doc__", "__getattr__", "__getattribute__", "__init__",
           "__repr__", "__slots__", "__module__", "__name__", "__bases__", "__mro__"]
MISSING = ["missing", "nope", "", "X", "__missing__", "0", "a" * 300, "\u00e9" * 101,
           "\U0001F600" * 60]
STR_NAMES = PRESENT + MISSING

# A non-str name makes PyObject_GetOptionalAttr raise before any lookup.  The base list
# covers every scalar and container type; callers add instances (and classes) so the
# TypeError names their tp_name, including long names cut at 200 UTF-8 bytes.
def iv(n):
    return lit(n) if isinstance(n, bool) or abs(n) < 2 ** 31 else lit(["bigint", str(n)])


NONSTR = [lit(0), lit(1), lit(-1), lit(True), lit(False), NONE, T.fl(1.5), T.fl(-0.0),
          iv(2 ** 70), iv(-2 ** 70), ["tuple", []], ["list", []],
          ["dict", []], ["dict", [[lit(1), lit(2)]]]]


def nonstr(*extra):
    return NONSTR + list(extra)


EXC_OTHER = ["ValueError", "TypeError", "KeyError", "RuntimeError", "IndexError"]


def action(g, tag, self_name="self", ret_self=False):
    """A method body: log, then return a value (or self), or raise AttributeError/another."""
    r = g.rng
    out = [["log", tag]]
    k = r.random()
    if k < 0.45:
        out.append(["ret", g.value()])
    elif k < 0.58 and ret_self:
        out.append(["ret", name(self_name)])
    elif k < 0.66:
        out.append(["ret", call(name("object"))])
    elif k < 0.83:
        out.append(["raise", call(name("AttributeError"), lit("missing"))])
    else:
        out.append(["raise", call(name(r.choice(EXC_OTHER)), lit("boom"))])
    return out


def descriptor_classes(g):
    """D is a data descriptor, N a non-data one; both log their __get__."""
    r = g.rng
    dbody = [g.method("__get__", "D.__get__", ["self", "obj", "objtype"],
                      action(g, "D.__get__", "obj", True)),
             g.method("__set__", "D.__set__", ["self", "obj", "value"],
                      [["log", "D.__set__"]])]
    T.cls(g, "D", (), dbody or None)
    nbody = [g.method("__get__", "N.__get__", ["self", "obj", "objtype"],
                      action(g, "N.__get__", "obj", True))]
    T.cls(g, "N", (), nbody)


def property_attr(g, cname, attrname):
    """A property whose getter is `action`."""
    r = g.rng
    q = f"{cname}.{attrname}"
    g.main.append(["def", f"_{cname}_{attrname}", q, {"pos": ["self"], "posonly": 0,
                                                       "kwonly": [], "varargs": None,
                                                       "varkw": None, "defaults": [],
                                                       "kwdefaults": []},
                   g.code(action(g, q, "self", True))])
    return ["assign", attrname,
            call(name("property"), name(f"_{cname}_{attrname}"))]


def plain_class(g, cname="A", with_hook=False):
    """x, y=None, a method, a property, a data and a non-data descriptor."""
    r = g.rng
    body = [["assign", "x", g.value()],
            ["assign", "y", NONE],
            g.method("m", f"{cname}.m", ["self"],
                     [["log", f"{cname}.m"], ["ret", g.value()]]),
            property_attr(g, cname, "p"),
            ["assign", "d", call(name("D"))],
            ["assign", "n", call(name("N"))]]
    if with_hook:
        body.append(g.method("__getattr__", f"{cname}.__getattr__", ["self", "n"],
                             action(g, f"{cname}.__getattr__", "self", True)))
    T.cls(g, cname, (), body)


def hook_class(g, cname="C", with_getattr=True):
    """A class whose __getattribute__ is scripted, optionally with a __getattr__ fallback."""
    r = g.rng
    q = f"{cname}.__getattribute__"
    body = [["log", q]]
    k = r.randrange(5)
    if k == 0:
        body.append(["raise", call(name("AttributeError"), lit("ga"))])
    elif k == 1:
        body.append(["raise", call(name(r.choice(EXC_OTHER)), lit("gv"))])
    elif k == 2:
        body.append(["ret", g.value()])
    elif k == 3:
        body.append(["ret", call(attr(name("object"), "__getattribute__"),
                                 name("self"), name("name"))])
    else:
        body.append(["ret", name("self")])
    clsbody = [g.method("__getattribute__", q, ["self", "name"], body),
               ["assign", "x", lit(7)]]
    if with_getattr:
        clsbody.append(g.method("__getattr__", f"{cname}.__getattr__", ["self", "n"],
                                action(g, f"{cname}.__getattr__", "self", True)))
    T.cls(g, cname, (), clsbody)


def slots_class(g, cname="S", base=()):
    T.cls(g, cname, base, [["assign", "__slots__", ["tuple", [lit("slot")]]],
                           ["assign", "clsattr", lit(3)]])


def meta_class(g):
    """A metaclass with __getattr__, and a class using it."""
    r = g.rng
    T.cls(g, "M", ["type"],
          [g.method("__getattr__", "M.__getattr__", ["self", "n"],
                    action(g, "M.__getattr__", "self", True))])
    T.cls(g, "MC", (), [["assign", "clsattr", lit(5)],
                        g.method("cm", "MC.cm", ["cls"], [["ret", lit(1)]])],
          kw=[["metaclass", name("M")]])


def fun(g):
    g.main.append(["def", "f", "f", {"pos": ["a"], "posonly": 0, "kwonly": [],
                                     "varargs": None, "varkw": None, "defaults": [],
                                     "kwdefaults": []}, g.code([["ret", name("a")]])])


def long_class(g):
    """A class whose tp_name is at a UTF-8 byte cut; return its name and an instance."""
    cn = g.rng.choice(T.LONG_CLASS_NAMES)
    T.cls(g, cn, (), [["assign", "x", lit(1)]])
    g.main.append(["assign", "lo", call(name(cn))])
    return cn


def probes(g, objs, names, lo=5, hi=14):
    r = g.rng
    for _ in range(r.randrange(lo, hi)):
        o = r.choice(objs)
        n = r.choice(names)
        g.probe(call(name("hasattr"), o, n))


def arity(g):
    """The clinic wrapper's boundaries: 0, 1, 3 arguments and keywords."""
    r = g.rng
    k = r.randrange(7)
    if k == 0:
        g.probe(call(name("hasattr")))
    elif k == 1:
        g.probe(call(name("hasattr"), lit(1)))
    elif k == 2:
        g.probe(call(name("hasattr"), lit(1), lit("x"), lit(2)))
    elif k == 3:
        g.probe(call(name("hasattr"), lit(1), lit(2), lit(3), lit(4)))
    elif k == 4:
        g.probe(call(name("hasattr"), lit(1), lit("x"), kw=[["name", lit("x")]]))
    elif k == 5:
        g.probe(call(name("hasattr"), kw=[["obj", lit(1)], ["name", lit("x")]]))
    else:
        g.probe(call(name("hasattr"), lit(1), kw=[["x", lit(2)]]))


def fam_plain(g):
    r = g.rng
    descriptor_classes(g)
    plain_class(g, "A", with_hook=r.random() < 0.4)
    if r.random() < 0.5:
        T.cls(g, "B", ["A"], [["assign", "z", lit(9)],
                              g.method("m", "B.m", ["self"], [["ret", lit("B")]])])
        bobs = [name("B")]
    else:
        bobs = []
    g.main.append(["assign", "a", call(name("A"))])
    if r.random() < 0.5:
        g.probes(["setattr", name("a"), r.choice(["inst", "x", "p", "d", "n"]), lit(1)])
    extra = [name("a")]
    if r.random() < 0.3:
        cn = long_class(g)
        extra += [name("lo"), name(cn)]
    objs = [name("a"), name("A")] + bobs + extra + [
        lit(0), lit("s"), ["list", [lit(1)]], ["dict", [[lit(1), lit(2)]]], name("int"), name("object")]
    names = [lit(n) for n in STR_NAMES]
    probes(g, objs, names)
    if r.random() < 0.15:
        arity(g)
    if r.random() < 0.1:
        probes(g, [r.choice(objs)], nonstr(*extra), 1, 3)


def fam_hook(g):
    r = g.rng
    hook_class(g, "C", with_getattr=r.random() < 0.75)
    g.main.append(["assign", "c", call(name("C"))])
    objs = [name("c"), name("C"), lit(1), NONE, ["list", []]]
    names = [lit(n) for n in STR_NAMES]
    probes(g, objs, names)
    if r.random() < 0.2:
        probes(g, [name("c"), name("C")], nonstr(name("c")), 1, 3)
    if r.random() < 0.12:
        arity(g)


def fam_meta(g):
    r = g.rng
    meta_class(g)
    T.cls(g, "Base", (), [["assign", "baseattr", lit(2)]])
    T.cls(g, "Sub", ["MC", "Base"], [["assign", "subattr", lit(4)]])
    objs = [name("MC"), name("Sub"), name("M"), name("Base"), lit(1)]
    names = [lit(n) for n in STR_NAMES]
    probes(g, objs, names)
    g.probe(call(name("hasattr"), name("Sub"), lit("cm")))
    g.probe(call(name("hasattr"), name("Sub"), lit("nope")))
    g.probe(call(name("hasattr"), call(name("Sub")), lit("nope")))
    if r.random() < 0.15:
        arity(g)


def fam_slots(g):
    r = g.rng
    slots_class(g, "S")
    if r.random() < 0.5:
        slots_class(g, "T", ["S"])
        tbase = ["T"]
    else:
        tbase = []
    g.main.append(["assign", "s", call(name("S"))])
    g.probes(["setattr", name("s"), "slot", lit(4)])
    if tbase:
        g.main.append(["assign", "t", call(name("T"))])
        g.probes(["setattr", name("t"), "slot", lit(5)])
    objs = [name("s")] + ([name("t")] if tbase else []) + [name("S"), name("T") if tbase else name("S")]
    objs += [lit(1), lit("s"), ["list", [lit(1)]], ["tuple", [lit(1)]]]
    names = [lit(n) for n in STR_NAMES + ["slot"]]
    probes(g, objs, names)
    if r.random() < 0.15:
        arity(g)


def fam_getattribute(g):
    r = g.rng
    hook_class(g, "E", with_getattr=r.random() < 0.5)
    T.cls(g, "F", ["E"], [["assign", "y", lit(8)]])
    g.main.append(["assign", "e", call(name("E"))])
    g.main.append(["assign", "f", call(name("F"))])
    objs = [name("e"), name("f"), name("E"), name("F"), lit(0), lit("s"), NONE]
    names = [lit(n) for n in STR_NAMES]
    probes(g, objs, names)
    if r.random() < 0.25:
        probes(g, [name("e")], nonstr(name("e")), 1, 3)
    if r.random() < 0.12:
        arity(g)


def fam_mixed(g):
    r = g.rng
    fun(g)
    descriptor_classes(g)
    plain_class(g, "A", with_hook=r.random() < 0.5)
    slots_class(g, "S")
    meta_class(g)
    g.main.append(["assign", "a", call(name("A"))])
    g.main.append(["assign", "s", call(name("S"))])
    g.probes(["setattr", name("s"), "slot", lit(1)])
    objs = [name("a"), name("A"), name("s"), name("S"), name("MC"), name("f"), name("int"), lit(0), lit(""), ["list", []], ["dict", []]]
    names = [lit(n) for n in STR_NAMES]
    probes(g, objs, names)
    if r.random() < 0.2:
        probes(g, objs, nonstr(name("a"), name("f"), name("A")), 1, 3)
    if r.random() < 0.1:
        arity(g)


FAMILIES = [fam_plain, fam_plain, fam_hook, fam_hook, fam_meta, fam_slots,
            fam_getattribute, fam_getattribute, fam_mixed]


def gen_case(rng):
    g = T.G(rng)
    rng.choice(FAMILIES)(g)
    return {"mod": "bltin", "fn": "builtin_hasattr_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
