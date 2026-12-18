"""Differential test of `builtin_all` (Python/bltinmodule.c:386-421): the Lean model vs CPython 3.15.2.

Usage: python3 row_diff.py [--cases N] [--seed S]

`all(...)` is probed over a `typeobj` scenario (the classes, instances and every other
statement run as `TypeObj.runScenario` runs them; the top-level `all(...)` probes run the
row's `builtinAll`). The cases are edge-heavy around every branch of the C body:

* the clinic calling convention -- no arguments ("all() takes exactly one argument
  (0 given)"), two and three arguments ("(2 given)", "(3 given)"), and any keyword
  ("all() takes no keyword arguments"), which the convention rejects before the count;
* `PyObject_GetIter`'s failure (:393-395) -- ints, floats, bools, None, `object()`,
  classes and instances of a class with no `__iter__`, including class names past the
  200-byte cut of the "'%s' object is not iterable" message;
* the loop (:398-412) -- empty iterables (True), all-truthy (True), a falsy first item
  and a falsy item after truthy ones (False, iteration stops there), over lists,
  tuples, strs, dicts (keys), huge ints, floats, bools and None;
* `tp_iternext`'s three outcomes (:399-401) -- an item, NULL with no exception
  (exhaustion, True), and NULL with an exception: `StopIteration` or a subclass
  (cleared, True, :415-416) or any other exception (propagated, :418);
* `PyObject_IsTrue` of an item (:402-407) -- a `__bool__` that returns, returns a
  non-bool, is None, or raises, and an item with only `__len__` (0, positive, negative,
  raising);
* `__iter__` returning a non-iterator or raising, and the `__getitem__` sequence
  protocol ending in IndexError, StopIteration or another exception.
"""

import common
import typeobj_diff as T
from typeobj_diff import NONE, attr, call, lit, name


def iv(n):
    """An int literal: a plain int below 2**31, a bigint above."""
    return lit(n) if isinstance(n, bool) or abs(n) < 2**31 else lit(["bigint", str(n)])


# Falsy and truthy item values, as scenario trees (JSON-safe; no bytes/complex/range/set,
# which the object model does not carry).
FALSY_ITEMS = [lit(0), NONE, lit(""), ["list", []], ["dict", []], ["tuple", []],
               T.fl(0.0), T.fl(-0.0), lit(False), iv(0)]
TRUTHY_ITEMS = [lit(1), lit("a"), lit(True), iv(1), iv(-1), iv(2**64), iv(2**100),
                T.fl(1.5), T.fl(-2.5), ["list", [lit(1)]], ["tuple", [lit(0)]]]

# Built-in containers to iterate: empty, all-truthy, and with a falsy item.
CONTAINERS = [
    ["list", []], ["list", [lit(1)]], ["list", [lit(0)]],
    ["list", [lit(1), lit(0), lit(2)]], ["list", [lit(0), lit(1)]],
    ["list", [lit(1), lit(2), lit(3)]], ["list", [lit(1), lit(0)]],
    ["tuple", []], ["tuple", [lit(1)]], ["tuple", [lit(0)]],
    ["tuple", [lit(1), lit(0)]], ["tuple", [lit(1), lit(2)]],
    lit(""), lit("a"), lit("ab"), lit("\x00"), lit("\U0001F600"), lit("a\x00b"),
    ["dict", []], ["dict", [[lit(1), lit(0)]]], ["dict", [[lit(0), lit(1)]]],
    ["dict", [[lit(""), lit(1)]]], ["dict", [[lit("a"), lit(1)]]],
    ["dict", [[lit(1), lit(2)], [lit(3), lit(4)]]],
    # nested empties are falsy items; a nested non-empty is truthy
    ["list", [["list", []]]], ["list", [["dict", []]]], ["list", [["tuple", []]]],
    ["list", [["list", [lit(1)]]]],
    # huge ints, float and bool edges as single items
    ["list", [iv(2**63)]], ["list", [iv(2**100)]], ["list", [iv(10**400)]],
    ["list", [iv(-(2**70))]], ["list", [iv(-(10**400))]], ["list", [iv(0)]],
    ["list", [T.fl(0.0)]], ["list", [T.fl(1.5)]], ["list", [T.fl(-2.5)]],
    ["list", [lit(True)]], ["list", [lit(False)]], ["list", [NONE]],
]


def shape_calling(g):
    """The clinic calling convention: 0, 2 and 3 arguments, and keywords (rejected first)."""
    r = g.rng
    g.main.append(["assign", "e1", ["list", [lit(1)]]])
    g.main.append(["assign", "e2", ["list", [lit(0)]]])
    for _ in range(r.randrange(3, 8)):
        k = r.random()
        if k < 0.2:
            g.probe(call(name("all")))                                   # 0 given
        elif k < 0.4:
            g.probe(call(name("all"), name("e1"), name("e2")))            # 2 given
        elif k < 0.5:
            g.probe(call(name("all"), name("e1"), name("e2"), name("e1")))  # 3 given
        elif k < 0.7:
            g.probe(call(name("all"), kw=[("x", name("e1"))]))            # keyword only
        elif k < 0.85:
            g.probe(call(name("all"), name("e1"), kw=[("x", name("e2"))]))  # pos + keyword
        else:
            g.probe(call(name("all"), kw=[("a", name("e1")), ("b", name("e2"))]))


def shape_containers(g):
    """Built-in containers: empty, all-truthy, falsy first, falsy after truthy."""
    r = g.rng
    for _ in range(r.randrange(4, 10)):
        g.probe(call(name("all"), r.choice(CONTAINERS)))


def shape_noniterable(g):
    """PyObject_GetIter's failure: types and instances with no __iter__."""
    r = g.rng
    T.cls(g, "Plain")
    ln = r.choice(T.LONG_CLASS_NAMES)
    T.cls(g, ln)
    g.main.append(["assign", "po", call(name("Plain"))])
    g.main.append(["assign", "lo", call(name(ln))])
    nonit = [lit(5), lit(0), lit(-1), lit(True), NONE, T.fl(1.5), T.fl(-0.0),
             call(name("object")), name("po"), name("lo"),
             name("int"), name("str"), name("object"), name("type"), name("float"),
             name("Plain"), name(ln)]
    for _ in range(r.randrange(3, 8)):
        g.probe(call(name("all"), r.choice(nonit)))


def _iterator_class(g, cname, k, items, endexc, si):
    """A class whose __iter__ returns self and whose __next__ returns `items[0..k)` then
    raises `endexc` (a StopIteration subclass `si` when asked). Logs every call."""
    raise_expr = call(name("SI" if si else endexc), lit("e"))
    nxt = [["log", f"{cname}.__next__"],
           ["if", ["cmp", ">=", attr(name("self"), "n"), lit(k)],
            [["raise", raise_expr]], []],
           ["assign", "item", ["sub", attr(name("self"), "items"), attr(name("self"), "n")]],
           ["setattr", name("self"), "n", ["bin", "+", attr(name("self"), "n"), lit(1)]],
           ["ret", name("item")]]
    body = [g.method("__iter__", f"{cname}.__iter__", ["self"],
                     [["log", f"{cname}.__iter__"], ["ret", name("self")]]),
            g.method("__next__", f"{cname}.__next__", ["self"], nxt)]
    if si:
        T.cls(g, "SI", ["StopIteration"])
    T.cls(g, cname, [], body)


def shape_iterator(g):
    """A custom iterator: k items then StopIteration / a StopIteration subclass / another
    exception; items chosen so a falsy one stops the loop early."""
    r = g.rng
    k = r.randrange(0, 5)
    endexc = r.choice(["StopIteration", "StopIteration", "ValueError", "TypeError",
                       "KeyError", "RuntimeError"])
    si = endexc == "StopIteration" and r.random() < 0.4
    items = [r.choice(FALSY_ITEMS + TRUTHY_ITEMS) for _ in range(k)]
    _iterator_class(g, "It", k, items, endexc, si)
    for _ in range(r.randrange(1, 4)):
        g.main.append(["assign", "it", call(name("It"))])
        g.main.append(["setattr", name("it"), "n", lit(0)])
        g.main.append(["setattr", name("it"), "items", ["list", items]])
        g.probe(call(name("all"), name("it")))


def shape_iter_bad(g):
    """__iter__ returning a non-iterator, or raising; __next__ raising on the first call."""
    r = g.rng
    kind = r.randrange(3)
    if kind == 0:
        # __iter__ returns a non-iterator
        T.cls(g, "BadIt", body=[g.method("__iter__", "BadIt.__iter__", ["self"],
                                         [["log", "BadIt.__iter__"], ["ret", lit(5)]])])
    elif kind == 1:
        # __iter__ raises
        T.cls(g, "BadIt", body=[g.method("__iter__", "BadIt.__iter__", ["self"],
                                         [["log", "BadIt.__iter__"],
                                          ["raise", call(name("ValueError"), lit("i"))]])])
    else:
        # __iter__ returns self, __next__ raises immediately
        nxt = [["log", "BadIt.__next__"],
               ["raise", call(name(r.choice(["ValueError", "TypeError", "KeyError"])), lit("n"))]]
        T.cls(g, "BadIt", body=[g.method("__iter__", "BadIt.__iter__", ["self"],
                                         [["log", "BadIt.__iter__"], ["ret", name("self")]]),
                                g.method("__next__", "BadIt.__next__", ["self"], nxt)])
    g.main.append(["assign", "b", call(name("BadIt"))])
    g.probe(call(name("all"), name("b")))


def shape_item_bool(g):
    """Items whose __bool__ returns, returns a non-bool, is None, or raises; items with
    only __len__."""
    r = g.rng
    bmode = r.choice(["true", "false", "junk", "raise", "none", "noneassign"])
    bbody = []
    q = "B.__bool__"
    if bmode == "true":
        bbody = [g.method("__bool__", q, ["self"], [["log", q], ["ret", lit(True)]])]
    elif bmode == "false":
        bbody = [g.method("__bool__", q, ["self"], [["log", q], ["ret", lit(False)]])]
    elif bmode == "junk":
        bbody = [g.method("__bool__", q, ["self"],
                          [["log", q], ["ret", r.choice([lit(5), lit("s"), NONE,
                                                         T.NOTIMPL, lit(0)])]])]
    elif bmode == "raise":
        bbody = [g.method("__bool__", q, ["self"],
                          [["log", q], ["raise", call(name("ValueError"), lit("b"))]])]
    elif bmode == "none":
        bbody = [g.method("__bool__", q, ["self"], [["log", q], ["ret", NONE]])]
    else:  # __bool__ = None
        bbody = [["assign", "__bool__", NONE]]
    T.cls(g, "B", body=bbody)
    lmode = r.choice(["zero", "pos", "neg", "raise"])
    lq = "L.__len__"
    if lmode == "zero":
        lbody = [g.method("__len__", lq, ["self"], [["log", lq], ["ret", lit(0)]])]
    elif lmode == "pos":
        lbody = [g.method("__len__", lq, ["self"], [["log", lq], ["ret", lit(3)]])]
    elif lmode == "neg":
        lbody = [g.method("__len__", lq, ["self"], [["log", lq], ["ret", lit(-1)]])]
    else:
        lbody = [g.method("__len__", lq, ["self"],
                          [["log", lq], ["raise", call(name("ValueError"), lit("l"))]])]
    T.cls(g, "L", body=lbody)
    g.main.append(["assign", "b", call(name("B"))])
    g.main.append(["assign", "l", call(name("L"))])
    for _ in range(r.randrange(3, 7)):
        k = r.random()
        if k < 0.3:
            g.probe(call(name("all"), ["list", [name("b")]]))
        elif k < 0.5:
            g.probe(call(name("all"), ["list", [name("l")]]))
        elif k < 0.7:
            g.probe(call(name("all"), ["list", [lit(1), name("b"), lit(2)]]))
        elif k < 0.85:
            g.probe(call(name("all"), ["list", [name("b"), name("l")]]))
        else:
            g.probe(call(name("all"), ["list", [lit(0), name("b")]]))


def shape_getitem(g):
    """The __getitem__ sequence protocol (no __iter__): k items then IndexError,
    StopIteration or another exception."""
    r = g.rng
    k = r.randrange(0, 5)
    endexc = r.choice(["IndexError", "IndexError", "StopIteration", "ValueError", "KeyError"])
    gi = [["log", "Sq.__getitem__"],
          ["if", ["cmp", ">=", name("i"), lit(k)],
           [["raise", call(name(endexc), lit("e"))]], []],
          ["ret", r.choice([lit(1), lit(0), lit("a"), lit(""), NONE])]]
    T.cls(g, "Sq", body=[g.method("__getitem__", "Sq.__getitem__", ["self", "i"], gi)])
    for _ in range(r.randrange(1, 4)):
        g.probe(call(name("all"), call(name("Sq"))))


def shape_iter_next(g):
    """all(iter(x)) over builtin containers, and all() of an exhausted list iterator."""
    r = g.rng
    seqs = [["list", [lit(1)]], ["list", [lit(0)]], ["list", [lit(1), lit(0)]],
            ["list", []], ["tuple", [lit(1), lit(0)]], ["tuple", []],
            lit("ab"), lit(""), lit("a\x00b"),
            ["dict", [[lit(1), lit(2)]]], ["dict", [[lit(0), lit(1)]]]]
    for _ in range(r.randrange(3, 8)):
        g.probe(call(name("all"), call(name("iter"), r.choice(seqs))))


def shape_mixed(g):
    """A container probe, an iterator probe and an item-bool probe in one scenario."""
    r = g.rng
    shape_containers(g)
    shape_iterator(g)
    shape_item_bool(g)


SHAPES = [shape_calling, shape_containers, shape_noniterable, shape_iterator,
          shape_iter_bad, shape_item_bool, shape_getitem, shape_iter_next, shape_mixed]


def fam_all(g):
    r = g.rng
    r.choice(SHAPES)(g)


def gen_case(rng):
    g = T.G(rng)
    fam_all(g)
    return {"mod": "bltin", "fn": "builtin_all", "codes": g.codes, "main": g.main}


def run_python(case):
    return T.run_python(dict(case, fn="scenario"))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=50000)