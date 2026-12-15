# Exact comparisons on CPython 3.15.2

The model cites the C branch points at their definitions. The comparison
scope is exact integers, ready strings, and fixed exact lists, with total
element equality, no keyword arguments, no subclasses and no list edits.
Temporary storage must be available. The positional scan and iterable scan
both consume all items following the first. The list iterator cannot raise
on these inputs. The empty iterable raises the corresponding ValueError.

What wrong function could pass?

* A constant upper bound fails the membership part of Extrema. Taking the
  last equal item would pass the value test. No result identity is claimed.
  The two-argument maximum uses the same scan for arbitrary extra operands.
* Testing only object identity fails Membership on distinct equal values.
  The proof quantifies over every consistent identity shortcut. Reordering
  comparisons could pass. No callback ordering or reentrancy claim follows.
* Searching raw storage bytes would cross code point boundaries and fail
  TextMembership. Empty needles match at zero. A last-occurrence test could
  also satisfy this Boolean property. It does not specify a returned index.

Build PyLean.BuiltinCmp, then run difftest/builtincmp_diff.py and check
lean/BuiltinCmpDiff.lean with LEAN_PATH pointing at the built slice. The
three seeds give 51,000 cases per interpreter on CPython 3.14.4 and 3.15.2,
all agreeing. Includes wide negative and positive integers, ties, equal
copies, lone surrogates, overlapping needles, mixed widths and lengths
0, 1, 2, 3, 17 and 65. All three registry properties passed the slice audit.
