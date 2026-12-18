"""Focused difftest for the changed Modules/_collectionsmodule.c rows:
deque_richcompare / dequeiter_len (ONLY=deque) and deque_dealloc (ONLY=deque_dealloc).

Usage: ONLY=deque python3 difftest/collections_rows_diff.py --cases N --seed S
"""
import os
import common
import sequences_diff as seq

ONLY = os.environ.get("ONLY", "deque")


def gen_case(rng):
    while True:
        c = seq.gen_case(rng)
        if c is not None and c["fn"] == ONLY:
            return c


if __name__ == "__main__":
    common.agree = seq.agree
    common.main(gen_case, seq.run_python)
