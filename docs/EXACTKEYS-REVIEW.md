# Exact key protocol review

The protocol covers immutable exact str and int keys on the LP64 little-endian
CPython 3.15.2 build with SipHash13 and zero short-string cutoff. A tag
distinguishes separate equal objects. Unicode storage uses canonical widths,
including isolated surrogates. The model accepts the two hash parameters as
inputs and recomputes the pure value on a cache hit. The result is independent
of reference counts. Diagnostics use a supplied renderer. No formatting,
memory failure, subclass callback or re-entrant mutation is proved here.

A constant hash would satisfy the abstract equality contract. The slot proof
also checks the signed numeric residue, reserved error result, empty case and
Latin-1 byte equivalence. A different hash mixing function could still pass
those properties. The differential therefore compares exact native hash
results as well as equality and dict membership, including equal distinct
objects, collisions, NUL, surrogates and changes of canonical width. The
protocol theorem alone does not establish a dict copy or union theorem.

Generate the reference file with PYTHONHASHSEED=0 and
difftest/exactkeys_diff.py. Build PyLean.DictSet.ExactKeysEntries and check
lean/ExactKeysDiff.lean against that slice. There are 17,000 rows per seed
for seeds 113, 539 and 20261215. All 51,000 agreed on both CPython 3.14.4 and 3.15.2.
Both entries passed the slice audit. Other build configurations remain unverified.
