"""Generate exact-key comparison data. Use PYTHONHASHSEED=0 and the gate Python."""
import random
import sys
from pathlib import Path


def cases(rng, rounds):
    ints = [0, 1, -1, -2, 2**30, 2**61 - 1, 2**64, -(2**130), 2**256 + 1]
    pool = [0, 32, 127, 128, 255, 256, 0xD800, 0xFFFF, 0x10000, 0x10FFFF]
    for i in range(rounds):
        n = (0, 1, 2, 3, 7, 8, 9, 17, 65)[i % 9]
        x = rng.choice(ints + [rng.randint(-2**190, 2**190)])
        y = rng.choice([x, x + 1, x + 2**61 - 1, rng.choice(ints)])
        limit = rng.choice([127, 255, 0xffff, 0x10ffff])
        s = "".join(chr(rng.choice([x for x in pool if x <= limit] + [rng.randrange(limit+1)])) for _ in range(n))
        t = rng.choice([s, s[::-1], s + "\x00", s[1:]])
        enc = lambda a: ",".join(map(str, map(ord, a))) or "-"
        yield [x, y, hash(x), hash(y), int(y in {x: 0}), enc(s), enc(t),
               hash(s), hash(t), int(t in {s: 0}), int(x in {s: 0})]


if __name__ == "__main__":
    assert sys.hash_info.algorithm == "siphash13" and sys.hash_info.cutoff == 0
    assert sys.byteorder == "little" and not sys.flags.hash_randomization
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 17000
    with (Path(__file__).resolve().parents[1] / "lean/.lake/keys.tsv").open("w") as out:
        for seed in (113, 539, 20261215):
            for row in cases(random.Random(seed), rounds):
                print(*row, sep="\t", file=out)
    print(sys.version.split()[0], rounds * 3, "native rows")
