"""Produce native hints, yielded values, sorted values and repeat exceptions."""
import itertools
import operator
import random
import sys
from pathlib import Path


def texts(xs):
    return ";".join(",".join(map(str, map(ord, x))) or "-" for x in xs) or "."


def numbers(xs):
    return ",".join(map(str, xs)) or "."


def rows(rng):
    chars = list("aA\0ßá") + [chr(c) for c in (255, 256, 0xD800, 0xDFFF, 65535, 65536, 0x10FFFF)]
    for i in range(17000):
        m = rng.choice([0, 1, 2, 3, 5, rng.randrange(12)] if i % 20 else [17, 65, 128])
        prefix = rng.choice(["", "a", "\udfff", chr(rng.randrange(0x110000))])
        xs = [rng.choice(["", prefix, prefix + rng.choice(chars), chr(rng.randrange(0x110000))]) for _ in range(m)]
        ys = [rng.choice([-1, 0, 1, rng.randint(-2**180, 2**180)]) for _ in range(m)]
        r, s = reversed(xs), reversed(ys)
        hs = [operator.length_hint(r), operator.length_hint(s)]
        a, b = sorted(xs), sorted(ys)
        assert sorted(tuple(xs)) == sorted(reversed(xs)) == a
        assert sorted(tuple(ys)) == sorted(reversed(ys)) == b
        n = rng.choice([-2**63 - 1, -2**63, -1, 0, 1, 2, 3, 2**63, 2**128, rng.randrange(66)])
        try:
            t = itertools.repeat(prefix, n)
            rep = [operator.length_hint(t), texts(list(t))]
        except OverflowError as exc:
            rep = ["overflow", str(exc)]
        yield [texts(xs), texts(a), numbers(ys), numbers(b), *hs, texts(list(r)), numbers(list(s)),
               texts([prefix]), n, *rep]


if __name__ == "__main__":
    with (Path(__file__).resolve().parents[1] / "lean/.lake/typed-sort.tsv").open("w") as out:
        for seed in (113, 574, 20261215):
            for row in rows(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
