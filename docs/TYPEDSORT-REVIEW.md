# Sorting exact sequences and consuming fresh iterators

CPython 3.15.2 on LP64, stock builtins and no mutation during the calls.
Model.lean gives the slot and dispatch locations. Text.lean specializes
the existing list sort to code point comparison. Its proof assigns ranks
on the finite input solely to reuse the stability theorem for integer keys.
The comparison actually run uses unicodeCompare, including prefixes, NULs
and surrogates. Exact lists and tuples share the fast path. For iterators,
the observations are the hint before first use and the values through
exhaustion. The initial hint is exact for these two fresh producers.
Declaring a finite repeat count includes parsing it as Py_ssize_t before
clamping negatives. An omitted count is infinite and belongs to the underlying
repeat model, outside the two-argument composition.

What wrong function could pass? Returning a sorted list of constants would
preserve length and order. TextOrder requires a permutation at every length
as well. SortValues checks the allocation outcome and dispatch to the
concrete sort, with the integer sort checked by intSortStable_proven.
A shortcut returning the input on every iterator would miss the length
hint and overflow paths. ReverseValues and RepeatValues separately constrain
hint and exhaustion, including the exception on conversion. ListValues
uses the iterator extension loop, including the odd-length cutback, and
requires the exact result or the rounded pointer count failure. As in the
underlying models, physical resource exhaustion, object identity, side
effects, user comparisons and concurrent mutation are outside this scope.

Build PyLean.TypedSort, generate data with difftest/typed_sort_diff.py and
check lean/TypedSortDiff.lean against the built slice. Each of CPython 3.14.4
and 3.15.2 agreed on 51,000 rows over three seeds, including both sides
of signed conversion overflow, ties, prefixes, all Unicode storage widths,
multi-limb integers and runs crossing the insertion sort threshold. All five
new properties passed the isolated registry and axiom audit.
