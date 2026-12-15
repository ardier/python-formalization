# Exact slot composition review

The definitions cite CPython v3.15.2 by file and line. The covered calls use
exact builtin receivers, one argument where applicable, no callbacks and no
concurrent edits. Bytes contain octets and strings contain Python code points.
Resource exhaustion beyond the component models is outside these claims.

| Path | What could pass a weaker test | What the proof checks |
| --- | --- | --- |
| len | Byte count of the internal Unicode storage | Code-point length, including the C integer conversion |
| abs | Identity on negative operands | Magnitude through the digit-level unary slot |
| sorted | An ordered list with lost duplicates | Same sort output, ordering and permutation after copying with checked capacity |
| reversed | A single nonrepeating prefix | All iterator steps including exhaustion and element order |
| join | A separator after the last item | Intercalation, including the empty and singleton return paths |

The claims are about returned values. An implementation with the wrong object
identity, a mutated input, or different out-of-memory behavior could satisfy
these statements. They cannot justify dropping effects or exception edges.
The length model makes no claim about objects beyond representable size.
The sort precondition concerns the rounded capacity of the new list.
Join uses the model's total output-size check.

Run difftest/builtinseq_diff.py with the reference interpreter. Build the
PyLean.BuiltinSeq slice and check lean/BuiltinSeqDiff.lean against it. Three
fixed seeds exercise 51,000 native rows including surrogates, wide integers,
duplicates and sizes 0, 1, 2, 3, 17 and 65. CPython 3.14.4 and 3.15.2 agreed on all
rows. All five registry entries passed the slice audit.
