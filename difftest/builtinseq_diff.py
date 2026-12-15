"""Generate native expected values in .lake. Run BuiltinSeqDiff.lean against them."""
import random
import sys
from pathlib import Path


def enc(xs):
    return ",".join(map(str, xs)) or "-"


def text(s):
    return enc(map(ord, s))


def cases(rng, rounds):
    edges = [0, 1, -1, 2, -(2**31), 2**64 - 1, -2**130, 2**256 + 1]
    characters = [0, 32, 127, 128, 255, 256, 0xD800, 0xFFFF, 0x10000, 0x10FFFF]

    def string(n):
        return "".join(chr(rng.choice(characters + [rng.randrange(0x110000)])) for _ in range(n))

    for i in range(rounds):
        n = (65 if i % 101 == 0 else 17 if i % 23 == 0 else rng.choice([0, 1, 2, 3, 5, 8]))
        x = rng.choice(edges + [rng.randint(-2**190, 2**190)])
        xs = rng.choices(edges + [x], k=n)
        if i % 7 == 0:
            xs.sort(reverse=bool(i % 2))
        s, b = string(n), rng.randbytes(n)
        sep = string(rng.randrange(4))
        parts = [string(rng.randrange(4)) for _ in range(rng.randrange(6))]
        yield [x, abs(x), enc(xs), len(xs), enc(sorted(xs)), enc(reversed(xs)),
               text(s), len(s), enc(b), len(b), text(sep), "/".join(map(text, parts)) or "*",
               text(sep.join(parts))]


if __name__ == "__main__":
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 17000
    with (Path(__file__).resolve().parents[1] / "lean/.lake/seq.tsv").open("w") as out:
        for seed in (113, 539, 20261215):
            for row in cases(random.Random(seed), rounds):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], rounds * 3, "native rows")
