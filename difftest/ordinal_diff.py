"""Generate native results for lean/OrdinalDiff.lean, including exception text."""
from pathlib import Path
import random
import sys


class Index:
    def __init__(self, value):
        self.value = value

    def __index__(self):
        if self.value is None:
            raise ValueError("index failed")
        return self.value


class Text(str):
    def __len__(self):
        raise AssertionError("ord used overridden length")

    def __getitem__(self, key):
        raise AssertionError("ord used overridden item access")


def result(op, arg):
    try:
        value = op(arg)
    except (ValueError, TypeError) as err:
        return type(err).__name__ + ":" + str(err)
    return ord(value) if op is chr else value


def rows(rng):
    edges = [0, 1, 127, 128, 255, 256, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 65535, 65536, 0x10FFFF]
    outside = [-1, 0x110000] + [sign * (2**b + k) for sign in (-1, 1)
                                for b in (30, 31, 32, 63, 64, 130, 1024) for k in (-1, 0, 1)]
    for i in range(17000):
        cp = rng.choice(edges + [rng.randrange(0x110000)])
        x = rng.choice([cp, rng.randrange(0x110000), rng.choice(outside), None])
        n = rng.choice([0, 1, 1, 1, 2, 3, 17, 65, rng.randrange(32)])
        codes = [rng.choice([cp, rng.randrange(0x110000)]) for _ in range(n)]
        s = "".join(map(chr, codes))
        b = bytes(v % 256 for v in codes)
        arg = Index(x) if x is None or i % 2 else x
        yield ["err" if x is None else x, result(chr, arg), ",".join(map(str, codes)) or "-",
               result(ord, s if i % 2 else Text(s)), result(ord, b), result(ord, bytearray(b)), result(ord, i)]


if __name__ == "__main__":
    with (Path(__file__).resolve().parents[1] / "lean/.lake/ordinal.tsv").open("w") as out:
        for seed in (113, 574, 20261215):
            for row in rows(random.Random(seed)):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], "51000 native rows")
