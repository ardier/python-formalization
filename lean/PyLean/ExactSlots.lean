import PyLean.ExactSlots.Props
namespace PyLean.ExactSlots
open PyLean.Registry

def entries : List Entry := [
  { id := "exactslots-binary", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_add_impl", "_operator_sub_impl", "_operator_mul_impl", "_operator_floordiv_impl",
      "_operator_mod_impl", "_operator_and__impl", "_operator_or__impl", "_operator_xor_impl",
      "binary_op1", "binary_op", "PyNumber_Add", "PyNumber_Multiply", "long_add_method", "long_sub_method",
      "long_mul_method", "long_div", "long_mod", "long_and", "long_or", "long_xor"]
    statement := "Exact int method and operator dispatch agree. With digit workspace, addition, subtraction and multiplication are exact, division is floor division, bit operations agree at every bit. A zero divisor always raises."
    source := "_operator.c:68-150,266-296 and longobject.c:6614-6648"
    status := .proven, prop := ``Binary, thm := some ``binary_proven },
  { id := "exactslots-unary", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_neg", "_operator_abs", "_operator_invert", "_operator_truth_impl", "_operator_not__impl",
      "_operator_index", "PyObject_IsTrue", "PyObject_Not", "PyNumber_Index", "_PyNumber_Index",
      "long_abs_method", "long_neg_method", "long_invert", "long_bool"]
    statement := "For every exact int, truth and not test against zero, negation, absolute value and index are exact and inversion with room for one more digit is -n-1."
    source := "_operator.c:51-57,162-218,253-257,698-702 and longobject.c:6614-6648"
    status := .proven, prop := ``Unary, thm := some ``unary_proven },
  { id := "exactslots-sequence", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_length_hint_impl", "_operator_concat_impl", "PyObject_LengthHint", "PySequence_Concat",
      "list_length", "PyUnicode_Concat"]
    statement := "The length hint of every exact list is its length. Exact string concatenation returns both strings in order when allocation checks pass."
    source := "_operator.c:461-465,826-842"
    status := .proven, prop := ``Sequence, thm := some ``sequence_proven }]
end PyLean.ExactSlots
