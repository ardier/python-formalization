"""Smoke test of the statements in StripCaseLaws.lean on CPython (their rule: smoke every statement first).
Also the candidate OPEN entry str.lower idempotence: exhaustive over single code points + random strings.
usage: python3 -I smoke_cpython.py [N]"""
import random, sys, platform
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = random.Random(20261215)
ws_b = b" \t\n\r\x0b\x0c\x1c\x85\xa0ab"
ws_s = " \t\n\r\x0b\x0c\x1c\x1d\x85\xa0 　abΣσς"
def rb(k): return bytes(rng.choice(ws_b + bytes([rng.randrange(256)])) for _ in range(rng.randrange(k)))
def rs(k): return "".join(rng.choice(ws_s + chr(rng.randrange(0x110000) if rng.random() < .1 else rng.randrange(128))) for _ in range(rng.randrange(k)))
fails = []
for i in range(N):
    for s, chars in ((rb(12), None), (rb(12), rb(3)), (rs(12), None), (rs(12), rs(3))):
        if s.strip(chars) != s.lstrip(chars).rstrip(chars): fails.append(("strip-split", s, chars))
        for m in ("strip", "lstrip", "rstrip"):
            r = getattr(s, m)(chars)
            if getattr(r, m)(chars) != r: fails.append((m + "-idem", s, chars))
    b, t = rb(6), rb(6)
    if b.lower().lower() != b.lower() or b.upper().upper() != b.upper(): fails.append(("case", b))
    if (b < t) != (t > b) or (b <= t) != (t >= b): fails.append(("swap", b, t))
lower_cp = [c for c in range(0x110000) if 0xD800 > c or c > 0xDFFF if chr(c).lower().lower() != chr(c).lower()]
lower_rand = [s for s in (rs(10) for _ in range(N)) if s.lower().lower() != s.lower()]
print(f"python {platform.python_version()} N={N} failures={len(fails)} {fails[:3]}")
print(f"OPEN str.lower idempotent: single code points failing={len(lower_cp)} {lower_cp[:5]}; random strings failing={len(lower_rand)}")
if fails or lower_cp or lower_rand:
    raise SystemExit(1)
