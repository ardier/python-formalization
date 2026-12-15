"""Exact builtin operands. Run after building PyLean.ExactSlots."""
import operator
import random
import sys
from pathlib import Path


def enc(s):
    return ",".join(str(ord(c)) for c in s) or "-"


def outcome(f, a, b):
    try:
        return f(a, b)
    except ZeroDivisionError:
        return "zero"


def rows(r):
    edges = [0, 0, 1, -1, 2, -2, 2**30 - 1, 2**30, -2**30, 2**63 - 1, -2**64, 2**130 + 1]
    codes = [0, 32, 127, 128, 255, 256, 0xD800, 65535, 65536, 0x10FFFF]
    for i in range(17000):
        n = r.choice([0, 1, 2, 3, 17, 65]) if i % 11 == 0 else r.randrange(5)
        a = r.choice(edges + [r.randint(-2**190, 2**190)])
        b = r.choice(edges + [a, a - 1, a + 1])
        s = "".join(chr(r.choice(codes)) for _ in range(n))
        t = r.choice([s, "", chr(r.randrange(0x110000))])
        div = outcome(operator.floordiv, a, b)
        mod = outcome(operator.mod, a, b)
        assert div == outcome(int.__floordiv__, a, b) and mod == outcome(int.__mod__, a, b)
        assert operator.index(a) == a and operator.invert(a) == (a ^ -1)
        yield [a, b, operator.add(a, b), operator.sub(a, b), operator.mul(a, b), div, mod,
               operator.and_(a, b), operator.or_(a, b), operator.xor(a, b), operator.neg(a),
               operator.abs(a), operator.invert(a), int(operator.truth(a)), int(operator.not_(a)),
               operator.index(a), enc(s), enc(t), enc(operator.concat(s, t)), operator.length_hint(list(s))]


if __name__ == "__main__":
    with (Path(__file__).resolve().parents[1] / "lean/.lake/slots.tsv").open("w") as out:
        for seed in (113, 539, 20261215):
            for row in rows(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
