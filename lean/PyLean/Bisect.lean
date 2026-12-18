import PyLean.Registry
import PyLean.Bisect.Model
import PyLean.Bisect.Diff

/-!
`Modules/_bisectmodule.c`, CPython 3.15.2: `_bisect.bisect_left`, `bisect_right`,
`insort_left`, `insort_right`, their helpers `get_sq_item` and
`internal_bisect_left`/`internal_bisect_right`, over `TypeObj` (fallible, world-changing
keys and comparisons).
-/

namespace PyLean.Bisect

open PyLean.Registry

def entries : List Entry := []

end PyLean.Bisect
