"""Composition probes for the sliced Tharkun registry, using the fork driver."""
import common

BOUNDARIES = (0, 1, -1, 0xD800, 0x10FFFF, 0x110000, -(2**31), 2**31 - 1)


def gen_case(rng):
    fn = rng.choice(("chr-length", "sorted-reversed", "minimum"))
    if fn == "chr-length":
        return {"mod": "tharkun", "fn": fn, "n": rng.choice((*BOUNDARIES, rng.randrange(0x110000)))}
    n = rng.choice((0, 1, 2, 3, 17, 65, rng.randrange(100)))
    xs = [rng.choice((*BOUNDARIES, -(2**130), 2**130, rng.randrange(-1000, 1000))) for _ in range(n)]
    return {"mod": "tharkun", "fn": fn, "xs": xs}


def run_python(case):
    return common.py_result({
        "chr-length": lambda: len(chr(case["n"])),
        "sorted-reversed": lambda: sorted(reversed(case["xs"])),
        "minimum": lambda: min(case["xs"]),
    }[case["fn"]])


if __name__ == "__main__":
    common.PYDIFF = common.ROOT / "difftest/tharkun-driver.sh"
    common.main(gen_case, run_python)
