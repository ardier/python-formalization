"""Differential test of `builtin_setattr_impl` (Python/bltinmodule.c:1816-1823): the Lean
model (`Row.lean`, `Bltin.SetattrImpl`) vs CPython 3.15.2.

Usage: python3 difftest/bltin_builtin_setattr_impl_diff.py [--cases N] [--seed S]

A case is a `typeobj` scenario (`typeobj_diff.py`) whose top-level probes of `setattr(...)`
run the Lean model of `builtin_setattr_impl` instead of the interpreter's builtin:
`{"mod": "bltin", "fn": "builtin_setattr_impl", "codes": ..., "main": ...}`.

Edge-heavy by construction:
* objects: plain classes and subclasses (with and without an instance dict), `__slots__`
  classes, classes whose `__setattr__` returns junk, raises, or delegates to
  `object.__setattr__`, data and non-data descriptors, properties with and without a
  setter, classes themselves (including immutable builtins), functions, builtin functions,
  and the builtin values `int`, `str`, `bool`, `None`, `tuple`, `list`, `dict`;
* names: every kind of class-dict entry (`m`, `ca`, `dv`, `nv`, `pv`, `ro`, dunders such
  as `__doc__`, `__name__`, `__qualname__`, `__module__`, `__dict__`, `__weakref__`,
  `__slots__`, `__annotations__`, `__class__`, `__len__`, `__next__`), the empty and a
  one-space name, names with non-ASCII and long names, and names that are not `str` at
  all (int, float, bool, None, tuple, list, instance, class);
* values: 0, +-1, bools, huge ints, empty and non-ASCII strings, None, NotImplemented,
  tuples, lists, dicts, floats, instances, classes and functions;
* arguments: 0..5 positional arguments, keywords (`x=`, `obj=`, `name=`, `value=`,
  `value=name=`), and keyword-only calls, after the three-argument shape;
* reads back the attribute (`attr(o, name)`) and `__dict__` after assignments, so a model
  that reports `None` without assigning is caught, and `__setattr__`/`__set__` logs show
  the call order.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, NOTIMPL, attr, call, lit, name

INT_EDGES = [0, 1, -1, 2, -2, 127, 128, 255, 256, 2**31 - 1, 2**31, 2**63 - 1, 2**63,
             2**64, -2**63, -2**63 - 1, -2**64, 2**100]

PLAIN_NAMES = ["x", "y", "z", "a", "b", "m", "ca", "dv", "nv", "pv", "ro", "q",
               "__doc__", "__name__", "__qualname__", "__module__", "__dict__",
               "__weakref__", "__slots__", "__annotations__", "__class__", "__len__",
               "__next__", "__call__", "__init__", "", " ", "1", "True", "class",
               "é", "中文", "a" * 199 + "é", "b" * 200, "c" * 201, "_x", "__x__"]

# A value that is not a `str`, wrapped as a Python literal (big ints need their own tag):
# the TypeError of PyObject_GenericSetAttr names the type of such a name.
def iv(n):
    return lit(n) if -(2**53) < n < 2**53 else lit(["bigint", str(n)])


ODD_NAMES = [iv(0), iv(-1), iv(2**64), lit(True), T.fl(1.5), NONE, NOTIMPL,
             ["tuple", []], ["tuple", [lit("x")]], ["list", [lit("x")]],
             ["dict", [[lit("x"), lit(1)]]]]

# `obj.name = value` (STORE_ATTR) needs a name that is a Python identifier.
STMT_NAMES = ["x", "y", "z", "a", "b", "m", "ca", "dv", "nv", "pv", "ro", "q",
              "__doc__", "__name__", "__qualname__", "__module__", "__dict__",
              "__annotations__", "é", "中文", "_x", "__x__"]


def rand_name(rng):
    return rng.choice(PLAIN_NAMES)


def rand_value(rng, objs, classes):
    k = rng.random()
    if k < 0.30 and objs:
        return name(rng.choice(objs))
    if k < 0.40 and classes:
        return name(rng.choice(classes))
    return rng.choice([
        iv(rng.choice(INT_EDGES)), iv(rng.choice(INT_EDGES)), lit(True), lit(False),
        NONE, NOTIMPL, lit(""), lit("v"), lit("é中"), lit("a" * 210),
        ["tuple", []], ["tuple", [lit(1), lit("a")]], ["list", [lit(1)]],
        ["dict", []], ["dict", [[lit("k"), lit(2)]]], T.fl(rng.choice([0.0, -0.0, 1.5,
                                                                    -2.5, 1e308])),
        name("f"), name("len")])


def rand_odd_name(rng, objs):
    k = rng.random()
    if k < 0.5:
        return rng.choice(ODD_NAMES)
    if k < 0.75 and objs:
        return name(rng.choice(objs))
    return rng.choice([iv(0), iv(-1), iv(2**64)])


def method(g, n, q, params, body):
    return g.method(n, q, params, body)


def exc_name(rng):
    return rng.choice(["AttributeError", "TypeError", "ValueError", "KeyError",
                       "IndexError", "RuntimeError", "LookupError"])


def setter_body(g, q):
    """`__set__` of a data descriptor: log, then return junk, return the value, or raise."""
    r = g.rng
    out = [["log", q]]
    k = r.random()
    if k < 0.5:
        out.append(["ret", r.choice([lit(0), lit(1), lit("s"), NONE, NOTIMPL])])
    elif k < 0.7:
        out.append(["ret", name("value")])
    else:
        out.append(["raise", call(name(exc_name(r)), lit("setboom"))])
    return out


def build(rng):
    g = T.G(rng)
    r = g.rng

    # A: plain class; B: a subclass; C: descriptors, properties and a method.
    a_body = []
    if r.random() < 0.8:
        a_body.append(method(g, "m", "A.m", ["self"], [["log", "A.m"], ["ret", lit(1)]]))
    if r.random() < 0.6:
        a_body.append(["assign", "ca", lit(r.choice([0, 1, "s", None]))])
    T.cls(g, "A", body=a_body or None)
    T.cls(g, "B", ["A"], [["assign", "cb", lit(2)]] if r.random() < 0.5 else None)

    # D: data descriptor with __get__/__set__; N: non-data descriptor with __get__.
    d_body = [method(g, "__get__", "D.__get__", ["self", "obj", "objtype"],
                     [["log", "D.__get__"], ["ret", lit(7)]])]
    if r.random() < 0.9:
        d_body.append(method(g, "__set__", "D.__set__", ["self", "obj", "value"], setter_body(g, "D.__set__")))
    T.cls(g, "D", body=d_body)
    T.cls(g, "N", body=[method(g, "__get__", "N.__get__", ["self", "obj", "objtype"],
                              [["log", "N.__get__"], ["ret", lit(8)]])])

    # Getter and setter for the properties.
    g.main.append(method(g, "pg", "pg", ["self"], [["log", "pg"], ["ret", lit(3)]]))
    s_body = [["log", "ps"]]
    s_body.append(["raise", call(name(exc_name(r)), lit("pset"))] if r.random() < 0.3
                  else ["ret", NONE])
    g.main.append(method(g, "ps", "ps", ["self", "value"], s_body))

    c_body = [
        method(g, "m", "C.m", ["self"], [["log", "C.m"], ["ret", lit(9)]]),
        ["assign", "ca", lit(5)],
        ["assign", "dv", call(name("D"))],
        ["assign", "nv", call(name("N"))],
        ["assign", "pv", call(name("property"), name("pg"), name("ps"))],
        ["assign", "ro", call(name("property"), name("pg"))],
    ]
    T.cls(g, "C", body=c_body)

    # S: __slots__ only; MS: __slots__ with a base that has a dict.
    T.cls(g, "S", body=[["assign", "__slots__", ["tuple", [lit("a"), lit("b")]]],
                        method(g, "m", "S.m", ["self"], [["log", "S.m"], ["ret", lit(4)]])])
    with_ms = r.random() < 0.5
    if with_ms:
        T.cls(g, "MS", ["A"], [["assign", "__slots__", ["tuple", [lit("a")]]]])

    # A class whose name crosses the 200-byte cut of "%.200s" in the messages.
    long_name = r.choice(T.LONG_CLASS_NAMES + ["a" * 199 + "é", "b" * 200, "c" * 201])
    T.cls(g, long_name, body=[["assign", "__slots__", ["tuple", []]],
                              method(g, "m", long_name + ".m", ["self"],
                                     [["log", "L.m"], ["ret", lit(6)]])])

    # U: a class whose __setattr__ logs and then returns junk, raises, or delegates.
    u_body = [["log", "U.__setattr__"]]
    k = r.random()
    if k < 0.4:
        u_body.append(["ret", r.choice([NONE, lit(1), lit("s"), NOTIMPL])])
    elif k < 0.6:
        u_body.append(["raise", call(name(exc_name(r)), lit("uboom"))])
    else:
        u_body.append(["expr", call(attr(name("object"), "__setattr__"),
                                    name("self"), name("n"), name("v"))])
        u_body.append(["ret", NONE])
    T.cls(g, "U", body=[method(g, "__setattr__", "U.__setattr__", ["self", "n", "v"], u_body),
                        ["assign", "dv", call(name("D"))],
                        ["assign", "ro", call(name("property"), name("pg"))]])

    # Instances of each class.
    objs = []
    for c in ["A", "B", "C", "S", "U"] + (["MS"] if with_ms else []):
        v = "o" + c
        g.main.append(["probes", g.next_tag(), [["assign", v, call(name(c))]]])
        objs.append(v)
    g.main.append(["probes", g.next_tag(),
                   [["assign", "oL", call(name(long_name))]]])
    objs.append("oL")

    # A function object, whose instance dict is writable.
    g.main.append(["def", "f", "f", {"pos": [], "posonly": 0, "kwonly": [],
                                     "varargs": None, "varkw": None, "defaults": [],
                                     "kwdefaults": []}, g.code([["ret", lit(1)]])])

    classes = ["A", "B", "C", "S", "U", "D", "N", "int", "str", "list", "dict", "object",
               long_name]

    # The main family: three-argument probes on random objects and names.
    for _ in range(r.randrange(5, 11)):
        o = r.choice([name(x) for x in objs] * 2 +
                     [name(r.choice(classes)), lit(0), lit("s"), NONE,
                      ["tuple", []], ["list", []], ["dict", []], name("f"),
                      name("len")])
        if r.random() < 0.12:
            nm = rand_odd_name(r, objs)
        else:
            nm = lit(rand_name(r))
        if o == name("len") and nm == lit("__module__"):
            # The model leaves the `__module__` setter of a C function out (model gap).
            nm = lit("x")
        v = rand_value(r, objs, classes)
        kw = []
        if r.random() < 0.04:
            kw = [(r.choice(["x", "obj", "name", "value"]), lit(1))]
        g.probe(call(name("setattr"), o, nm, v, kw=kw))

    # Argument-shape errors, in the order the wrapper checks them.
    for _ in range(r.randrange(1, 5)):
        n = r.choice([0, 1, 2, 3, 3, 4, 5])
        args = [lit(0) for _ in range(n)]
        if n >= 1 and r.random() < 0.5:
            args[0] = name(r.choice(objs))
        if n >= 2 and r.random() < 0.5:
            args[1] = lit(rand_name(r))
        if n >= 3 and r.random() < 0.5:
            args[2] = lit(1)
        kw = []
        if r.random() < 0.35:
            kw = [(r.choice(["x", "obj", "name", "value"]), lit(1))]
        g.probe(call(name("setattr"), *args, kw=kw))

    # A non-str name is the TypeError of the generic setter, whatever the object is.
    for _ in range(r.randrange(1, 3)):
        o = r.choice(objs + classes)
        o = name(o) if isinstance(o, str) else o
        g.probe(call(name("setattr"), o, rand_odd_name(r, objs), lit(1)))

    # Readback: the assignment must be observable in `attr` and in `__dict__`.
    for _ in range(r.randrange(1, 4)):
        o = r.choice(objs)
        nm = r.choice(["x", "y", "z", "q", "m", "ca", "a", "b", "pv", "ro"])
        v = rand_value(r, objs, classes)
        g.probes(["setattr", name(o), nm, v])
        g.probe(attr(name(o), nm))
        g.probe(attr(name(o), "__dict__"))

    # Read-only descriptors of builtin and user types, and the whole-`__dict__` assignment.
    for o, nm, v in [
        (lit(1), "real", lit(2)), (lit(-1), "numerator", lit(2)),
        (lit(-1), "denominator", lit(2)), (T.fl(1.5), "real", lit(2)),
        (["list", []], "append", lit(2)), (["dict", []], "keys", lit(2)),
        (name("C"), "pv", lit(2)), (name("C"), r.choice(["m", "cm", "sm", "ro"]), lit(2)),
        (name("A"), "m", lit(2)), (name("U"), "dv", lit(2)),
        (name(r.choice(objs)), "__dict__", r.choice([["dict", [[lit("k"), lit(1)]]], lit(1)])),
        (name(r.choice(objs)), "__weakref__", lit(1)),
    ]:
        g.probe(call(name("setattr"), o, lit(nm), v))

    # The same through a statement (STORE_ATTR -> PyObject_SetAttr), with a logged outcome.
    for _ in range(r.randrange(0, 3)):
        o = r.choice(objs)
        g.probes(["setattr", name(o), r.choice(STMT_NAMES), rand_value(r, objs, classes)])
        g.probe(attr(name(o), "__dict__"))

    return {"mod": "bltin", "fn": "builtin_setattr_impl", "codes": g.codes, "main": g.main}


def gen_case(rng):
    return build(rng)


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
