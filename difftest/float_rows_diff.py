"""Focused differential test for the Objects/floatobject.c rows of TM-0666 round 4:
float_from_string_inner, PyFloat_FromString, float_repr, double_round and the ndigits path
of float___round___impl.

Usage: python3 difftest/float_rows_diff.py [--cases N] [--seed S]
"""
import fractions
import math
import random
import struct
import sys

import common

SIGN = 1 << 63
PLAIN = [
    0, 1, 2, 3, (1 << 52) - 1, 1 << 52, (1 << 52) + 1, (1 << 53) - 1, 1 << 53,
    0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001, 0x001fffffffffffff,
    0x0020000000000000, 0x3cb0000000000000, 0x3ca0000000000000, 0x3fe0000000000000,
    0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, 0x3ff8000000000000,
    0x4000000000000000, 0x4008000000000000, 0x4330000000000000, 0x4330000000000001,
    0x4340000000000000, 0x4340000000000001, 0x7fe0000000000000, 0x7fefffffffffffff,
    0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001,
]


def to_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def of_bits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def enc(x):
    return "nan" if x != x else to_bits(x)


def edge_bits(rng):
    k = rng.random()
    if k < 0.25:
        b = rng.choice(PLAIN)
    elif k < 0.4:
        b = (rng.randrange(0, 2047) << 52) + rng.choice([0, 1, 2, (1 << 52) - 1])
    elif k < 0.55:
        b = rng.getrandbits(rng.randrange(1, 53))
    elif k < 0.7:
        b = to_bits(float(rng.randrange(-4096, 4096)) / rng.choice([1, 2, 3, 4, 8, 10, 16, 1024]))
    elif k < 0.85:
        b = (rng.randrange(1000, 1046) << 52) | (rng.getrandbits(rng.randrange(1, 53)) << rng.randrange(0, 40)) & ((1 << 52) - 1)
    else:
        b = rng.getrandbits(64)
    if rng.random() < 0.5:
        b ^= SIGN
    return b


SPACE = [" ", "\t", "\n", "\r", "\x0b", "\x0c", ""]


def decimal_string(rng):
    k = rng.random()
    if k < 0.25:
        return repr(of_bits(edge_bits(rng)))
    if k < 0.45:
        x = abs(of_bits(edge_bits(rng) & 0x7fffffffffffffff))
        if x != x or math.isinf(x) or x == sys.float_info.max:
            x = 1.0
        q = (fractions.Fraction(x) + fractions.Fraction(math.nextafter(x, math.inf))) / 2
        e = 0
        d = q.denominator
        while d > 1:
            d >>= 1
            e += 1
        n = q.numerator * 5 ** e
        s = str(n)
        p = rng.random()
        if p < 0.4:
            s = s + "0" * rng.randrange(0, 5)
            e += len(s) - len(str(n))
        elif p < 0.6:
            s = s + "0" * rng.randrange(1, 30) + "1"
            e += len(s) - len(str(n))
        elif p < 0.8:
            s = str(n - 1) + "9" * rng.randrange(1, 30)
            e += len(s) - len(str(n))
        cut = rng.randrange(0, len(s) + 1)
        if rng.random() < 0.5:
            return f"{s[:cut] or '0'}.{s[cut:]}e{-e + len(s) - cut}"
        return f"{s}e{-e}"
    if k < 0.65:
        nd = rng.choice([1, 2, 8, 9, 10, 15, 16, 17, 18, 19, 22, 39, 40, 41, 42, 60, 100])
        digs = "".join(rng.choice("0123456789") for _ in range(nd))
        dot = rng.randrange(0, len(digs) + 1)
        s = digs[:dot] + ("." if rng.random() < 0.7 else "") + digs[dot:]
        if rng.random() < 0.5:
            s += "e" + str(rng.choice([0, 1, -1, 22, 23, -22, -23, 300, 308, -308, -324,
                                       rng.randrange(-400, 400)]))
        return s
    if k < 0.8:
        s = "".join(rng.choice("0123456789") for _ in range(rng.randrange(0, 8)))
        if rng.random() < 0.5:
            i = rng.randrange(0, len(s) + 1)
            s = s[:i] + "_" + s[i:]
        if rng.random() < 0.3:
            s = rng.choice(["_", "1_", "1__0", "1_.5", "1._5", "1e_5", "1e1_0"])
        return s
    return rng.choice(["inf", "-inf", "+INF", "infinity", "Infinity", "nan", "-nan", "+NaN",
                       "in", "infinit", "infinityx", "nanx", "0", "-0", "+0", "1.5", "1e5",
                       "1_000", "  1  ", "\t1\n", " ", "", "\x0b1", "\xa01\xa0", "١٢٣", "1٢",
                       "１２", "\u20031", "1\x00", "0x10", "1 2", ".5", "5.", "-.", "1e",
                       "1e+", "1e-", "1e+5", "1e-5", "1E5", "١_٢"])


def gen_case(rng):
    k = rng.random()
    m = {"mod": "binary64"}
    if k < 0.22:
        return {**m, "fn": "repr", "x": edge_bits(rng)}
    if k < 0.34:
        return {**m, "fn": "f_round0", "x": edge_bits(rng)}
    if k < 0.55:
        x = edge_bits(rng)
        n = rng.choice([0, 1, 2, -1, 5, 15, 16, 17, 22, 300, 308, 323, 324, -308, -309, -300,
                        2 ** 63, -2 ** 63, 2 ** 70, -2 ** 70, rng.randrange(-330, 330)])
        return {**m, "fn": "f_round", "x": x, "n": n}
    s = decimal_string(rng)
    q = rng.random()
    if q < 0.15:
        s = rng.choice(["-", "+"]) + s
    elif q < 0.3:
        s = rng.choice(SPACE) + s + rng.choice(SPACE)
    elif q < 0.4:
        i = rng.randrange(0, len(s) + 1)
        s = s[:i] + rng.choice(["x", ".", "_", "0", "-", "e", "\x00", " ", "é"]) + s[i:]
    if rng.random() < 0.25:
        return {**m, "fn": "parse", "bytes": list(s.encode("utf-8"))}
    if rng.random() < 0.1:
        return {**m, "fn": "parse", "bytearray": list(s.encode("utf-8"))}
    if rng.random() < 0.1:
        return {**m, "fn": "parse", "other": rng.choice(["list", "object"])}
    return {**m, "fn": "parse", "cps": [ord(ch) for ch in s]}


def run_python(c):
    fn = c["fn"]
    x = of_bits(c["x"]) if "x" in c else None
    if fn == "repr":
        return {"ok": repr(x)}
    if fn == "f_round0":
        return common.py_result(lambda: round(x))
    if fn == "f_round":
        return common.py_result(lambda: enc(round(x, c["n"])))
    if fn == "parse":
        if "other" in c:
            a = [] if c["other"] == "list" else object()
        elif "bytearray" in c:
            a = bytearray(c["bytearray"])
        elif "cps" in c:
            a = "".join(map(chr, c["cps"]))
        else:
            a = bytes(c["bytes"])
        return common.py_result(lambda: enc(float(a)))
    raise ValueError(fn)


if __name__ == "__main__":
    common.main(gen_case, run_python)
