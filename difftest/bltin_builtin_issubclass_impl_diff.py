"""Differential test of `builtin_issubclass_impl` (Python/bltinmodule.c:3158-3168, CPython 3.15.2):
the Lean model (`PyLean.Bltin.IssubclassImpl`) vs. the running CPython.

`issubclass(cls, class_or_tuple)` is one call to `PyObject_IsSubclass` whose result
`PyBool_FromLong` turns into a `bool`, so the cases are `typeobj` scenarios (the object model of
lean/PyLean/TypeObj) whose top-level `issubclass(...)` probes run the model. Each scenario builds a
small class hierarchy -- sometimes behind a metaclass whose `__subclasscheck__` returns junk or
raises -- then probes `issubclass` at every boundary of the C body and of `PyObject_IsSubclass`:
the same class, a base, an unrelated class, `object`/`type`, tuples (empty, one element, short
circuiting on `True`, a non-class element that must raise), non-class arguments in both positions,
instances, huge ints, wrong argument counts (0, 1, 3, 4) and a keyword argument.

Usage: python3 row_diff.py [--cases N] [--seed S]
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "examples"))

import common
import typeobj_diff as T
from typeobj_diff import NONE, call, lit, name, fl


def big(n):
    """An int literal; beyond the C long range it must go as the `bigint` encoding, and a float
    as `fl`, or the model's `parseLit` rejects the raw JSON number."""
    return lit(n) if abs(n) < 2**63 else lit(["bigint", str(n)])

# Builtin classes usable as operands; all are in the scenario's `builtins` namespace.
BUILTIN_CLASSES = ["int", "str", "object", "type", "bool", "tuple", "list", "dict", "float",
                   "Exception", "ValueError", "KeyError", "BaseException", "ArithmeticError"]

# Single-inheritance builtin bases, kept conflict-free (one builtin base per class at most).
BUILTIN_BASES = ["int", "str", "Exception", "object", "bool", "tuple", "ValueError", "KeyError"]


def fam_issubclass(g):
    """One `issubclass` scenario: a class hierarchy (sometimes behind a metaclass with
    `__subclasscheck__`), instances, and probes at every boundary of the argument check and of
    `PyObject_IsSubclass`."""
    r = g.rng

    # An optional metaclass M(type) whose __subclasscheck__ returns a bool, junk of another type,
    # or raises; issubclass(X, A) for an A built with this metaclass runs it.
    metas = []
    if r.random() < 0.5:
        q = "M.__subclasscheck__"
        k = r.random()
        if k < 0.45:
            body = [g.method("__subclasscheck__", q, ["cls", "other"],
                             [["log", q], ["ret", r.choice([lit(True), lit(False)])]])]
        elif k < 0.65:
            body = [g.method("__subclasscheck__", q, ["cls", "other"],
                             [["log", q],
                              ["ret", r.choice([lit(0), lit(1), lit(""), lit("s"), NONE])]])]
        elif k < 0.85:
            body = [g.method("__subclasscheck__", q, ["cls", "other"],
                             [["log", q],
                              ["raise", call(name(r.choice(["TypeError", "ValueError", "RuntimeError",
                                                            "KeyError", "AttributeError"])),
                                             lit("sc"))]])]
        else:
            body = [g.method("__subclasscheck__", q, ["cls", "other"],
                             [["log", q],
                              ["ret", r.choice([lit(2), lit(-1), lit(0), lit(""), lit("x")])]])]
        T.cls(g, "M", bases=[name("type")], body=body)
        metas.append("M")

    # A small hierarchy: each class has at most one user base and at most one builtin base, so
    # class creation does not hit a layout conflict.
    names = []
    for c in ["A", "B", "C", "D"]:
        bases = []
        if names and r.random() < 0.6:
            bases.append(name(r.choice(names)))
        elif r.random() < 0.35:
            bases.append(name(r.choice(BUILTIN_BASES)))
        kw = []
        if metas and r.random() < 0.5:
            kw.append(["metaclass", name(r.choice(metas))])
        body = []
        if r.random() < 0.3:
            body.append(g.method("m", f"{c}.m", ["self"],
                                 [["log", f"{c}.m"], ["ret", lit(1)]]))
        T.cls(g, c, bases=bases, body=body or None, kw=kw)
        names.append(c)

    # Instances, to probe the "arg 1 must be a class" path.
    objs = []
    for c in names:
        if r.random() < 0.7:
            g.main.append(["probes", g.next_tag(), [["assign", "o" + c, call(name(c))]]])
            objs.append("o" + c)

    # Operand pool: classes, the metaclass, instances, and non-class values of every kind.
    operands = ([name(c) for c in names] + [name(b) for b in BUILTIN_CLASSES] +
                [name(m) for m in metas] + [name(o) for o in objs] +
                [lit(0), lit(1), lit(-1), lit(2), big(2**64), big(-2**64), big(2**100),
                 lit("s"), lit(""), lit("\u00e9"), lit(True), lit(False), NONE, fl(1.5),
                 ["tuple", []], ["tuple", [lit(1)]], ["list", [lit(1)]], ["dict", []],
                 name("NotImplemented")])

    def tuple_operand():
        n = r.randrange(0, 4)
        return ["tuple", [r.choice(operands) for _ in range(n)]]

    for _ in range(r.randrange(6, 16)):
        k = r.random()
        if k < 0.40:
            # issubclass(cls, class_or_tuple): two operands.
            g.probe(call(name("issubclass"), r.choice(operands), r.choice(operands)))
        elif k < 0.58:
            # A tuple target, possibly empty, short-circuiting or raising on a bad element.
            g.probe(call(name("issubclass"), r.choice(operands), tuple_operand()))
        elif k < 0.64:
            # The empty tuple is always False.
            g.probe(call(name("issubclass"), r.choice(operands), ["tuple", []]))
        elif k < 0.74:
            # _PyArg_CheckPositional boundaries: 0, 1, 3, 4 positional arguments.
            n = r.choice([0, 1, 3, 4])
            g.probe(call(name("issubclass"), *[r.choice(operands) for _ in range(n)]))
        elif k < 0.88:
            # issubclass is METH_FASTCALL without METH_KEYWORDS: any keyword is rejected.
            g.probe(call(name("issubclass"), r.choice(operands), r.choice(operands),
                         kw=[(r.choice(["x", "cls", "class_or_tuple", "other"]),
                             r.choice(operands))]))
        else:
            # A nested/mixed tuple target.
            g.probe(call(name("issubclass"), r.choice(operands),
                         ["tuple", [tuple_operand(), r.choice(operands)]]))


def gen_case(rng):
    g = T.G(rng)
    fam_issubclass(g)
    return {"mod": "bltin", "fn": "builtin_issubclass_impl", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)
