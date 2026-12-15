# Lengths through allocation and comparison

CPython 3.15.2 on LP64. The registry gives the C source ranges. A one-argument
sorted call on an exact list takes a private copy. Its comparison can raise
but cannot mutate either list. SortedResult identifies the returned
permutation or the comparison error after the even-rounded capacity check.
The separate pure_sort lemma discharges the exception check for total slots.
Set and dict proofs assume the existing table invariants and honest key
protocols. DictInv covers combined tables, including sparse ones. The set
starts without callback peers. These are value observations under the
component models' own allocation checks. They do not predict allocator
exhaustion or a particular object's address.

The dict test bounds both the initial estimated resize and any later
insertion resize, including during copy. Getnewargs315 bounds the live
count at a failing merge, so no successful-return hypothesis is needed.
The set test bounds the next power of two using the 16-byte setentry limit.
The growth test for inserts switches at 50,000, so it fits the same bound.
The size conditions are sufficient, not claims of failure for larger inputs.

## What wrong function would pass?

A list of zeroes could preserve length. It cannot satisfy the permutation
and exact sort-result requirements. These rely on the underlying sort for
comparison order. Returning the input in place of a copy could preserve
every length. Check ordered associations for dicts and the full set entries
up to permutation. Identity of a new result is outside these observations.
A left-biased union can have the correct size, so require ordered right-hand
updates too. Missing a comparison exception is observable even when the
partially sorted list contains all the original elements.

## Replay

Build PyLean.CollectionLengths and PyLean.DictSet.ExactKeysEntries. Run
difftest/collection_lengths_diff.py with PYTHONHASHSEED=0, then check
lean/CollectionLengthsDiff.lean against the built slice. Each seed (113,
574, 20261215) supplies 17,000 rows. Every row checks all four operations.
CPython 3.14.4 and 3.15.2 each matched 51,000 rows including sparse copies,
overwrites, collisions, wide integers, Unicode storage changes, surrogates
and mixed comparisons raising TypeError. Comparison errors are checked by
class. The four properties passed the isolated registry and axiom audit.
