"""One row exercises every operation, with deletes before copy and union."""
import random
import sys
from pathlib import Path


def numbers(xs):
    return ",".join(map(str, xs)) or "."


def items(d):
    return numbers(z for k, v in d.items() for z in (token(k), v))


def token(k):
    return ord(k) if type(k) is str else k


def rows(rng):
    for i in range(17000):
        n = rng.choice([0, 1, 2, 3, 5, rng.randrange(12)] if i % 60 else [17, 65, 98])
        ints = [-1, -2, -3, -2**61, -2**61 - 1, -2**130, -rng.randrange(1, 2**180)]
        chars = list("a\0\xff\u0100\ud800\uffff\U0010ffff") + [chr(rng.randrange(0x110000))]
        pool = rng.choice([ints, chars, ints + chars])
        xs = rng.choices(pool, k=n) if i % 60 else rng.sample(range(-500, -1), n)
        ys = rng.choices(ints + chars, k=rng.randrange(9))
        d, e = {k: j for j, k in enumerate(xs)}, {k: -j - 1 for j, k in enumerate(ys)}
        s = set(xs)
        removed = rng.sample(list(d), rng.randrange(len(d) + 1))
        for k in removed:
            del d[k]
            s.remove(k)
        try:
            result = numbers(map(token, sorted(xs)))
        except TypeError:
            result = "error"
        yield (numbers(map(token, xs)), numbers(map(token, ys)), numbers(map(token, removed)),
               items(d.copy()), items(d | e), numbers(sorted(map(token, s.copy()))), result)


if __name__ == "__main__":
    with (Path(__file__).resolve().parents[1] / "lean/.lake/lengths.tsv").open("w") as out:
        for seed in (113, 574, 20261215):
            for row in rows(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
