# Exact operator slots on CPython 3.15.2

The model instantiates the fork's operator protocol and the digit model.
The cited slot table fixes which method runs. Both inputs are exact builtins.
An int subclass can change truth, reflected dispatch, or both. The sequence
operations require an exact list or two exact strings. No heap identity or
resource failure outside the component models is claimed.

What wrong function could pass?

* A common wrong dispatch could pass a comparison with the direct method.
  Binary also requires the mathematical sum, difference and product, each
  two's complement bit and the defining quotient/remainder relations.
  Digit workspace is required for those results. Even without workspace,
  the two zero-divisor paths must give ZeroDivisionError. The 3.15.2 model
  spells both messages "division by zero". The cross-version native check
  compares exception classes because older releases vary the wording.
* A fixed sign predicate could agree on positive values and zero. Unary
  requires truth for negative integers as well and the actual value for
  negation, absolute value, index and inversion. The identity of the
  returned integer is outside its claim.
* A constant length estimate or reversed concatenation fails Sequence.
  These properties say nothing about custom hints or a reflected method.

Build PyLean.ExactSlots and run difftest/exactslots_diff.py followed by
lean/ExactSlotsDiff.lean with LEAN_PATH pointing at the built slice.
All 51,000 rows on each of CPython 3.14.4 and 3.15.2 agreed. Three seeds
cover both signs, equal operands, adjacent values, boundaries at 30 bits,
wide operands, zero divisors, non-BMP and surrogate strings and list and
string lengths 0, 1, 2, 3, 17 and 65. All three registry entries passed
the isolated audit.
