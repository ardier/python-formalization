"""Native rows for lean/BuiltinCmpDiff.lean. Run from a built slice."""
import random
import sys
from pathlib import Path


def enc(xs):
    return ",".join(map(str, xs)) or "-"


def text(s):
    return enc(map(ord, s))


def extreme(f, xs):
    try:
        return f(xs)
    except ValueError as exc:
        return str(exc)


def cases(r):
    ints = [0, 1, -1, 2**30 - 1, 2**30, -2**30, 2**130, 2**130 + 1, -2**256]
    chars = [0, 32, 127, 128, 255, 256, 0xD800, 65535, 65536, 0x10FFFF]

    def string(n):
        return "".join(chr(r.choice(chars + [r.randrange(0x110000)])) for _ in range(n))

    for i in range(17000):
        n = 65 if i % 101 == 0 else 17 if i % 23 == 0 else r.choice([0, 1, 2, 3, 5, 8])
        x = r.choice(ints + [r.randint(-2**190, 2**190)])
        y = r.choice(ints + [x, x + 1, x - 1])
        xs = r.choices(ints + [x, y], k=n)
        if i % 5 == 0:
            xs.sort(reverse=bool(i % 2))
        s = r.choice(["a" * n, string(n), ("ab" * n)[:n]])
        sub = r.choice([s, s[n // 2:], s[:1], s + "a", "", string(r.randrange(4))])
        parts = r.choices([s, string(1), "", string(3)], k=n)
        if i % 3 == 0 and n:
            parts[-1] = (sub + "!")[:-1]
        assert (sub in s) == (s.find(sub) >= 0)
        yield [x, y, max(x, y), enc(xs), extreme(min, xs), extreme(max, xs), int(x in xs),
               text(s), text(sub), int(sub in s), "/".join(map(text, parts)) or "*", int(sub in parts)]


if __name__ == "__main__":
    with (Path(__file__).resolve().parents[1] / "lean/.lake/cmp.tsv").open("w") as out:
        for seed in (113, 539, 20261215):
            for row in cases(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
