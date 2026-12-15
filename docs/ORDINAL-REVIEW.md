# Character conversions on LP64, CPython 3.15.2

The model composes the existing integer conversion and Unicode storage models.
Character takes the stored integer for int and its subclasses, or the result
of the fallible index protocol for another object. Protocol calls and their
effects are outside this property. ReadCode takes stored values for all three
supported types including subclasses. Other objects supply the displayed
type name after precision formatting. Independent allocator failure and
object identity are outside both value observations.

What wrong function could pass? A pair that permutes the alphabet consistently
would round-trip. Character instead requires the actual singleton for every
code point, including noncharacters and surrogates. It distinguishes failure
of the index protocol from both directions of integer overflow. ReadCode
independently requires the stored unsigned value for each byte, the code
point for a single character, and the length or type error for everything
else. Overridden sequence operations must never participate.

Build PyLean.Ordinal, then run difftest/ordinal_diff.py and check
lean/OrdinalDiff.lean against the built slice. The three seeds cover empty,
singleton and longer inputs, all storage kinds, failed and successful
index conversion, C integer boundaries and integers beyond 1024 bits.
Each of CPython 3.14.4 and 3.15.2 agreed on 51,000 rows including exceptions
and their messages. The isolated registry audit passed both properties.
