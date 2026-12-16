import PyLean.Tharkun.ListObservations
import PyLean.Tharkun.ShiftAndRepeat
import PyLean.Tharkun.SignedRanges
import PyLean.Tharkun.IteratorLaws
import PyLean.Tharkun.BitSums
import PyLean.Tharkun.Decisions
import PyLean.Tharkun.IntegerResults
import PyLean.Registry
import PyLean.Tharkun.Additional
import PyLean.Tharkun.SearchAndExtrema
import PyLean.Tharkun.IntegerLaws
import PyLean.Tharkun.IntRelations
import PyLean.Tharkun.BytesOps
import PyLean.Tharkun.Collections
import PyLean.Tharkun.ContractBuiltinsBuiltins
import PyLean.Tharkun.ContractBuiltinsMath
import PyLean.Tharkun.ContractBuiltinsMissing
import PyLean.Tharkun.ContractBuiltinsNumbers
import PyLean.Tharkun.ContractBuiltinsOperator
import PyLean.Tharkun.ContractBuiltinsRange
import PyLean.Tharkun.ContractBuiltinsRoundtrip
import PyLean.Tharkun.ContractContainersCollections
import PyLean.Tharkun.ContractContainersList
import PyLean.Tharkun.ContractContainersTuple
import PyLean.Tharkun.ContractItertoolsMore
import PyLean.Tharkun.ContractStringsBytes
import PyLean.Tharkun.ContractStringsStr
import PyLean.Tharkun.DictEffects
import PyLean.Tharkun.Dict
import PyLean.Tharkun.ListEffects
import PyLean.Tharkun.List
import PyLean.Tharkun.SeqTerms
import PyLean.Tharkun.Seqs
import PyLean.Tharkun.Set
import PyLean.Tharkun.StrOps
import PyLean.Tharkun.Str

/-! Scoped catalogue consequences of the CPython mirrors. These entries do
not claim additional coverage of the underlying C bodies. -/
namespace PyLean.Tharkun
open PyLean.Registry

set_option maxRecDepth 8192

def entries : List Entry := [
  { id := "tharkun-contract-itertools-more-repeat-length", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["len", "list", "itertools.repeat", "max"]
    statement := "On the catalogue premises, len(list(itertools.repeat(x, n))) == max(0, n)"
    source := "Tharkun catalogue contract-itertools-more:repeat-length"
    status := .proven, prop := ``ContractItertoolsMoreRepeatLength, thm := some ``contractItertoolsMoreRepeatLength_proven },
  { id := "tharkun-int-ops-lshift-3", pyFile := "Objects/longobject.c"
    pyFns := ["operator.lshift"]
    statement := "On the catalogue premises, x << 3 == x * 8"
    source := "Tharkun catalogue int-ops:lshift-3"
    status := .proven, prop := ``IntOpsLshift3, thm := some ``intOpsLshift3_proven },
  { id := "tharkun-int-ops-lshift-mul", pyFile := "Objects/longobject.c"
    pyFns := ["long_lshift"]
    statement := "On the catalogue premises, x << k == x * (1 << k)"
    source := "Tharkun catalogue int-ops:lshift-mul"
    status := .proven, prop := ``IntOpsLshiftMul, thm := some ``intOpsLshiftMul_proven },
  { id := "tharkun-int-ops-lshift-one-double", pyFile := "Objects/longobject.c"
    pyFns := ["long_lshift"]
    statement := "On the catalogue premises, x << 1 == x + x"
    source := "Tharkun catalogue int-ops:lshift-one-double"
    status := .proven, prop := ``IntOpsLshiftOneDouble, thm := some ``intOpsLshiftOneDouble_proven },
  { id := "tharkun-int-ops-lshift-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_lshift"]
    statement := "On the catalogue premises, x << 0 == x"
    source := "Tharkun catalogue int-ops:lshift-zero"
    status := .proven, prop := ``IntOpsLshiftZero, thm := some ``intOpsLshiftZero_proven },
  { id := "tharkun-int-ops-rshift-3", pyFile := "Objects/longobject.c"
    pyFns := ["operator.rshift"]
    statement := "On the catalogue premises, x >> 3 == x // 8"
    source := "Tharkun catalogue int-ops:rshift-3"
    status := .proven, prop := ``IntOpsRshift3, thm := some ``intOpsRshift3_proven },
  { id := "tharkun-int-ops-rshift-floordiv", pyFile := "Objects/longobject.c"
    pyFns := ["long_rshift"]
    statement := "On the catalogue premises, x >> k == x // (1 << k)"
    source := "Tharkun catalogue int-ops:rshift-floordiv"
    status := .proven, prop := ``IntOpsRshiftFloordiv, thm := some ``intOpsRshiftFloordiv_proven },
  { id := "tharkun-int-ops-rshift-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_rshift"]
    statement := "On the catalogue premises, x >> 0 == x"
    source := "Tharkun catalogue int-ops:rshift-zero"
    status := .proven, prop := ``IntOpsRshiftZero, thm := some ``intOpsRshiftZero_proven },
  { id := "tharkun-int-ops-shift-roundtrip", pyFile := "Objects/longobject.c"
    pyFns := ["long_rshift", "long_lshift"]
    statement := "On the catalogue premises, (x << k) >> k == x"
    source := "Tharkun catalogue int-ops:shift-roundtrip"
    status := .proven, prop := ``IntOpsShiftRoundtrip, thm := some ``intOpsShiftRoundtrip_proven },
  { id := "tharkun-iter-builtins-range-contains", pyFile := "Objects/rangeobject.c"
    pyFns := ["range"]
    statement := "On the catalogue premises, (x in range(a, b)) == True"
    source := "Tharkun catalogue iter-builtins:range-contains"
    status := .proven, prop := ``IterBuiltinsRangeContains, thm := some ``iterBuiltinsRangeContains_proven },
  { id := "tharkun-iter-builtins-range-contains-any-sign", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "operator.mod"]
    statement := "On the catalogue premises, (x in range(a, b, s)) == (s > 0 and a <= x < b and (x - a) % s == 0 or s < 0 and b < x <= a and (x - a) % s == 0)"
    source := "Tharkun catalogue iter-builtins:range-contains-any-sign"
    status := .proven, prop := ``IterBuiltinsRangeContainsAnySign, thm := some ``iterBuiltinsRangeContainsAnySign_proven },
  { id := "tharkun-iter-builtins-range-contains-step-neg", pyFile := "Objects/rangeobject.c"
    pyFns := ["range"]
    statement := "On the catalogue premises, (x in range(a, b, s)) == True"
    source := "Tharkun catalogue iter-builtins:range-contains-step-neg"
    status := .proven, prop := ``IterBuiltinsRangeContainsStepNeg, thm := some ``iterBuiltinsRangeContainsStepNeg_proven },
  { id := "tharkun-iter-builtins-range-contains-step-pos", pyFile := "Objects/rangeobject.c"
    pyFns := ["range"]
    statement := "On the catalogue premises, (x in range(a, b, s)) == True"
    source := "Tharkun catalogue iter-builtins:range-contains-step-pos"
    status := .proven, prop := ``IterBuiltinsRangeContainsStepPos, thm := some ``iterBuiltinsRangeContainsStepPos_proven },
  { id := "tharkun-iter-builtins-range-getitem-index", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "range.__getitem__"]
    statement := "On the catalogue premises, range(a, b, s)[i] == a + i * s"
    source := "Tharkun catalogue iter-builtins:range-getitem-index"
    status := .proven, prop := ``IterBuiltinsRangeGetitemIndex, thm := some ``iterBuiltinsRangeGetitemIndex_proven },
  { id := "tharkun-iter-builtins-range-getitem-last", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "range.__getitem__", "len", "max"]
    statement := "On the catalogue premises, range(a, b, s)[-1] == a + (len(range(a, b, s)) - 1) * s"
    source := "Tharkun catalogue iter-builtins:range-getitem-last"
    status := .proven, prop := ``IterBuiltinsRangeGetitemLast, thm := some ``iterBuiltinsRangeGetitemLast_proven },
  { id := "tharkun-iter-builtins-range-getitem-negative-index", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "range.__getitem__", "len", "max"]
    statement := "On the catalogue premises, range(a, b, s)[i] == a + (i + len(range(a, b, s))) * s"
    source := "Tharkun catalogue iter-builtins:range-getitem-negative-index"
    status := .proven, prop := ``IterBuiltinsRangeGetitemNegativeIndex, thm := some ``iterBuiltinsRangeGetitemNegativeIndex_proven },
  { id := "tharkun-iter-builtins-range-len", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "len", "max"]
    statement := "On the catalogue premises, len(range(a, b)) == max(b - a, 0)"
    source := "Tharkun catalogue iter-builtins:range-len"
    status := .proven, prop := ``IterBuiltinsRangeLen, thm := some ``iterBuiltinsRangeLen_proven },
  { id := "tharkun-iter-builtins-range-len-any-sign", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "len", "max"]
    statement := "On the catalogue premises, len(range(a, b, s)) == max(-((a - b) // s), 0)"
    source := "Tharkun catalogue iter-builtins:range-len-any-sign"
    status := .proven, prop := ``IterBuiltinsRangeLenAnySign, thm := some ``iterBuiltinsRangeLenAnySign_proven },
  { id := "tharkun-iter-builtins-range-len-step-neg", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "len", "max"]
    statement := "On the catalogue premises, len(range(a, b, s)) == max((a - b - s - 1) // -s, 0)"
    source := "Tharkun catalogue iter-builtins:range-len-step-neg"
    status := .proven, prop := ``IterBuiltinsRangeLenStepNeg, thm := some ``iterBuiltinsRangeLenStepNeg_proven },
  { id := "tharkun-iter-builtins-range-len-step-pos", pyFile := "Objects/rangeobject.c"
    pyFns := ["range", "len", "max"]
    statement := "On the catalogue premises, len(range(a, b, s)) == max((b - a + s - 1) // s, 0)"
    source := "Tharkun catalogue iter-builtins:range-len-step-pos"
    status := .proven, prop := ``IterBuiltinsRangeLenStepPos, thm := some ``iterBuiltinsRangeLenStepPos_proven },
  { id := "tharkun-iter-builtins-repeat-sum-empty", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["sum", "itertools.repeat"]
    statement := "On the catalogue premises, sum(itertools.repeat(x, n)) == 0"
    source := "Tharkun catalogue iter-builtins:repeat-sum-empty"
    status := .proven, prop := ``IterBuiltinsRepeatSumEmpty, thm := some ``iterBuiltinsRepeatSumEmpty_proven },
  { id := "tharkun-iter-builtins-repeat-sum-nonneg", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["sum", "itertools.repeat"]
    statement := "On the catalogue premises, sum(itertools.repeat(x, n)) == x * n"
    source := "Tharkun catalogue iter-builtins:repeat-sum-nonneg"
    status := .proven, prop := ``IterBuiltinsRepeatSumNonneg, thm := some ``iterBuiltinsRepeatSumNonneg_proven },
  { id := "tharkun-iter-builtins-repeat-sum-zero", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["sum", "itertools.repeat"]
    statement := "On the catalogue premises, sum(itertools.repeat(0, n)) == 0"
    source := "Tharkun catalogue iter-builtins:repeat-sum-zero"
    status := .proven, prop := ``IterBuiltinsRepeatSumZero, thm := some ``iterBuiltinsRepeatSumZero_proven },
  { id := "tharkun-iter-builtins-series-sum", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["itertools.repeat", "list", "sum", "max"]
    statement := "On the catalogue premises, sum(list(itertools.repeat(v, n))) == v * max(n, 0)"
    source := "Tharkun catalogue iter-builtins:series-sum"
    status := .proven, prop := ``IterBuiltinsSeriesSum, thm := some ``iterBuiltinsSeriesSum_proven },
  { id := "tharkun-list-effects-reverse-mirror-reference", pyFile := "Objects/listobject.c"
    pyFns := ["list.reverse", "list.__getitem__", "len"]
    statement := "On the catalogue premises, xs[k] is xs_pre[len(xs_pre) - 1 - k]"
    source := "Tharkun catalogue list-effects:reverse-mirror-reference"
    status := .proven, prop := ``ListEffectsReverseMirrorReference, thm := some ``listEffectsReverseMirrorReference_proven },
  { id := "tharkun-list-list-copy-length", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.copy"]
    statement := "On the catalogue premises, len(xs.copy()) == len(xs)"
    source := "Tharkun catalogue list:list-copy-length"
    status := .proven, prop := ``ListListCopyLength, thm := some ``listListCopyLength_proven },
  { id := "tharkun-list-list-getitem-slice-empty", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "slice"]
    statement := "On the catalogue premises, len(xs[k:k]) == 0"
    source := "Tharkun catalogue list:list-getitem-slice-empty"
    status := .proven, prop := ``ListListGetitemSliceEmpty, thm := some ``listListGetitemSliceEmpty_proven },
  { id := "tharkun-list-list-getitem-slice-length", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) == b - a"
    source := "Tharkun catalogue list:list-getitem-slice-length"
    status := .proven, prop := ``ListListGetitemSliceLength, thm := some ``listListGetitemSliceLength_proven },
  { id := "tharkun-list-list-getitem-slice-length-bound", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) <= len(xs)"
    source := "Tharkun catalogue list:list-getitem-slice-length-bound"
    status := .proven, prop := ``ListListGetitemSliceLengthBound, thm := some ``listListGetitemSliceLengthBound_proven },
  { id := "tharkun-seq-cardinality-slice-length-q1-list", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "min", "max", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) == max(0, min(b, len(xs)) - min(a, len(xs)))"
    source := "Tharkun catalogue seq-cardinality:slice-length-q1-list"
    status := .proven, prop := ``SeqCardinalitySliceLengthQ1List, thm := some ``seqCardinalitySliceLengthQ1List_proven },
  { id := "tharkun-seq-cardinality-slice-length-q2-list", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "min", "max", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) == max(0, min(max(len(xs) + b, 0), len(xs)) - min(a, len(xs)))"
    source := "Tharkun catalogue seq-cardinality:slice-length-q2-list"
    status := .proven, prop := ``SeqCardinalitySliceLengthQ2List, thm := some ``seqCardinalitySliceLengthQ2List_proven },
  { id := "tharkun-seq-cardinality-slice-length-q3-list", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "min", "max", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) == max(0, min(b, len(xs)) - min(max(len(xs) + a, 0), len(xs)))"
    source := "Tharkun catalogue seq-cardinality:slice-length-q3-list"
    status := .proven, prop := ``SeqCardinalitySliceLengthQ3List, thm := some ``seqCardinalitySliceLengthQ3List_proven },
  { id := "tharkun-seq-cardinality-slice-length-q4-list", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "min", "max", "slice"]
    statement := "On the catalogue premises, len(xs[a:b]) == max(0, min(max(len(xs) + b, 0), len(xs)) - min(max(len(xs) + a, 0), len(xs)))"
    source := "Tharkun catalogue seq-cardinality:slice-length-q4-list"
    status := .proven, prop := ``SeqCardinalitySliceLengthQ4List, thm := some ``seqCardinalitySliceLengthQ4List_proven },
  { id := "tharkun-seq-terms-copy-eq", pyFile := "Objects/listobject.c"
    pyFns := ["list.copy"]
    statement := "On the catalogue premises, xs.copy() == xs"
    source := "Tharkun catalogue seq-terms:copy-eq"
    status := .proven, prop := ``SeqTermsCopyEq, thm := some ``seqTermsCopyEq_proven },
  { id := "tharkun-seq-terms-copy-eq-int", pyFile := "Objects/listobject.c"
    pyFns := ["list.copy"]
    statement := "On the catalogue premises, xs.copy() == xs"
    source := "Tharkun catalogue seq-terms:copy-eq-int"
    status := .proven, prop := ``SeqTermsCopyEqInt, thm := some ``seqTermsCopyEqInt_proven },
  { id := "tharkun-seq-terms-copy-eq-str", pyFile := "Objects/listobject.c"
    pyFns := ["list.copy"]
    statement := "On the catalogue premises, xs.copy() == xs"
    source := "Tharkun catalogue seq-terms:copy-eq-str"
    status := .proven, prop := ``SeqTermsCopyEqStr, thm := some ``seqTermsCopyEqStr_proven },
  { id := "tharkun-seq-terms-copy-get-int", pyFile := "Objects/listobject.c"
    pyFns := ["list.copy", "list.__getitem__", "len"]
    statement := "On the catalogue premises, xs.copy()[i] == xs[i]"
    source := "Tharkun catalogue seq-terms:copy-get-int"
    status := .proven, prop := ``SeqTermsCopyGetInt, thm := some ``seqTermsCopyGetInt_proven },
  { id := "tharkun-seq-terms-copy-get-str", pyFile := "Objects/listobject.c"
    pyFns := ["list.copy", "list.__getitem__", "len"]
    statement := "On the catalogue premises, xs.copy()[i] == xs[i]"
    source := "Tharkun catalogue seq-terms:copy-get-str"
    status := .proven, prop := ``SeqTermsCopyGetStr, thm := some ``seqTermsCopyGetStr_proven },
  { id := "tharkun-seq-terms-copy-length-int", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.copy"]
    statement := "On the catalogue premises, len(xs.copy()) == len(xs)"
    source := "Tharkun catalogue seq-terms:copy-length-int"
    status := .proven, prop := ``SeqTermsCopyLengthInt, thm := some ``seqTermsCopyLengthInt_proven },
  { id := "tharkun-seq-terms-copy-length-str", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.copy"]
    statement := "On the catalogue premises, len(xs.copy()) == len(xs)"
    source := "Tharkun catalogue seq-terms:copy-length-str"
    status := .proven, prop := ``SeqTermsCopyLengthStr, thm := some ``seqTermsCopyLengthStr_proven },
  { id := "tharkun-seq-terms-slice-length-int", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "slice"]
    statement := "On the catalogue premises, len(xs[lo:hi]) == hi - lo"
    source := "Tharkun catalogue seq-terms:slice-length-int"
    status := .proven, prop := ``SeqTermsSliceLengthInt, thm := some ``seqTermsSliceLengthInt_proven },
  { id := "tharkun-seq-terms-slice-length-str", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list.__getitem__", "slice"]
    statement := "On the catalogue premises, len(xs[lo:hi]) == hi - lo"
    source := "Tharkun catalogue seq-terms:slice-length-str"
    status := .proven, prop := ``SeqTermsSliceLengthStr, thm := some ``seqTermsSliceLengthStr_proven },
  { id := "tharkun-seqs-range-len-empty-neg", pyFile := "Objects/rangeobject.c"
    pyFns := ["len", "range"]
    statement := "On the catalogue premises, len(range(a, b, c)) == 0"
    source := "Tharkun catalogue seqs:range-len-empty-neg"
    status := .proven, prop := ``SeqsRangeLenEmptyNeg, thm := some ``seqsRangeLenEmptyNeg_proven },
  { id := "tharkun-seqs-range-len-empty-pos", pyFile := "Objects/rangeobject.c"
    pyFns := ["len", "range"]
    statement := "On the catalogue premises, len(range(a, b, c)) == 0"
    source := "Tharkun catalogue seqs:range-len-empty-pos"
    status := .proven, prop := ``SeqsRangeLenEmptyPos, thm := some ``seqsRangeLenEmptyPos_proven },
  { id := "tharkun-seqs-range-len-neg", pyFile := "Objects/rangeobject.c"
    pyFns := ["len", "range"]
    statement := "On the catalogue premises, len(range(a, b, c)) == (a - b + (-c) - 1) // (-c)"
    source := "Tharkun catalogue seqs:range-len-neg"
    status := .proven, prop := ``SeqsRangeLenNeg, thm := some ``seqsRangeLenNeg_proven },
  { id := "tharkun-seqs-range-len-pos", pyFile := "Objects/rangeobject.c"
    pyFns := ["len", "range"]
    statement := "On the catalogue premises, len(range(a, b, c)) == (b - a + c - 1) // c"
    source := "Tharkun catalogue seqs:range-len-pos"
    status := .proven, prop := ``SeqsRangeLenPos, thm := some ``seqsRangeLenPos_proven },
  { id := "tharkun-int-ops-and-plus-or", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x & y) + (x | y) == x + y"
    source := "Tharkun catalogue int-ops:and-plus-or"
    status := .proven, prop := ``IntOpsAndPlusOr, thm := some ``intOpsAndPlusOr_proven },
  { id := "tharkun-int-ops-and-plus-xor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x & y) + (x ^ y) == x | y"
    source := "Tharkun catalogue int-ops:and-plus-xor"
    status := .proven, prop := ``IntOpsAndPlusXor, thm := some ``intOpsAndPlusXor_proven },
  { id := "tharkun-int-bounds-and-subsume-ge", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((v >= i) and (v >= j)) == (v >= i)"
    source := "Tharkun catalogue int-bounds:and-subsume-ge"
    status := .proven, prop := ``IntBoundsAndSubsumeGe, thm := some ``intBoundsAndSubsumeGe_proven },
  { id := "tharkun-int-bounds-and-subsume-gt", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((v > i) and (v > j)) == (v > i)"
    source := "Tharkun catalogue int-bounds:and-subsume-gt"
    status := .proven, prop := ``IntBoundsAndSubsumeGt, thm := some ``intBoundsAndSubsumeGt_proven },
  { id := "tharkun-int-bounds-and-subsume-le", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((v <= i) and (v <= j)) == (v <= i)"
    source := "Tharkun catalogue int-bounds:and-subsume-le"
    status := .proven, prop := ``IntBoundsAndSubsumeLe, thm := some ``intBoundsAndSubsumeLe_proven },
  { id := "tharkun-int-bounds-and-subsume-lt", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((v < i) and (v < j)) == (v < i)"
    source := "Tharkun catalogue int-bounds:and-subsume-lt"
    status := .proven, prop := ``IntBoundsAndSubsumeLt, thm := some ``intBoundsAndSubsumeLt_proven },
  { id := "tharkun-int-bounds-pow2-lower", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, 2 ** k >= 1"
    source := "Tharkun catalogue int-bounds:pow2-lower"
    status := .proven, prop := ``IntBoundsPow2Lower, thm := some ``intBoundsPow2Lower_proven },
  { id := "tharkun-int-bounds-pow4-nonneg", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 4 >= 0"
    source := "Tharkun catalogue int-bounds:pow4-nonneg"
    status := .proven, prop := ``IntBoundsPow4Nonneg, thm := some ``intBoundsPow4Nonneg_proven },
  { id := "tharkun-int-bounds-pow6-nonneg", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 6 >= 0"
    source := "Tharkun catalogue int-bounds:pow6-nonneg"
    status := .proven, prop := ``IntBoundsPow6Nonneg, thm := some ``intBoundsPow6Nonneg_proven },
  { id := "tharkun-int-builtins-int-pow-0", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 0 == 1"
    source := "Tharkun catalogue int-builtins:int-pow-0"
    status := .proven, prop := ``IntBuiltinsIntPow0, thm := some ``intBuiltinsIntPow0_proven },
  { id := "tharkun-int-builtins-int-pow-1", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 1 == x"
    source := "Tharkun catalogue int-builtins:int-pow-1"
    status := .proven, prop := ``IntBuiltinsIntPow1, thm := some ``intBuiltinsIntPow1_proven },
  { id := "tharkun-int-builtins-int-pow-2", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 2 == x * x"
    source := "Tharkun catalogue int-builtins:int-pow-2"
    status := .proven, prop := ``IntBuiltinsIntPow2, thm := some ``intBuiltinsIntPow2_proven },
  { id := "tharkun-int-builtins-int-pow-3", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, x ** 3 == x * x * x"
    source := "Tharkun catalogue int-builtins:int-pow-3"
    status := .proven, prop := ``IntBuiltinsIntPow3, thm := some ``intBuiltinsIntPow3_proven },
  { id := "tharkun-int-builtins-max-bnot", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, max(~x, ~y) == ~min(x, y)"
    source := "Tharkun catalogue int-builtins:max-bnot"
    status := .proven, prop := ``IntBuiltinsMaxBnot, thm := some ``intBuiltinsMaxBnot_proven },
  { id := "tharkun-int-builtins-min-bnot", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, min(~x, ~y) == ~max(x, y)"
    source := "Tharkun catalogue int-builtins:min-bnot"
    status := .proven, prop := ``IntBuiltinsMinBnot, thm := some ``intBuiltinsMinBnot_proven },
  { id := "tharkun-int-builtins-pow-diff-square", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, (x - y) * (x + y) == x ** 2 - y ** 2"
    source := "Tharkun catalogue int-builtins:pow-diff-square"
    status := .proven, prop := ``IntBuiltinsPowDiffSquare, thm := some ``intBuiltinsPowDiffSquare_proven },
  { id := "tharkun-int-builtins-pow-neg-even", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, (-x) ** 2 == x ** 2"
    source := "Tharkun catalogue int-builtins:pow-neg-even"
    status := .proven, prop := ``IntBuiltinsPowNegEven, thm := some ``intBuiltinsPowNegEven_proven },
  { id := "tharkun-int-builtins-pow-neg-odd", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, (-x) ** 3 == -(x ** 3)"
    source := "Tharkun catalogue int-builtins:pow-neg-odd"
    status := .proven, prop := ``IntBuiltinsPowNegOdd, thm := some ``intBuiltinsPowNegOdd_proven },
  { id := "tharkun-int-ops-add-minus-band", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x + y) - (x & y) == x | y"
    source := "Tharkun catalogue int-ops:add-minus-band"
    status := .proven, prop := ``IntOpsAddMinusBand, thm := some ``intOpsAddMinusBand_proven },
  { id := "tharkun-int-ops-add-minus-bor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x + y) - (x | y) == x & y"
    source := "Tharkun catalogue int-ops:add-minus-bor"
    status := .proven, prop := ``IntOpsAddMinusBor, thm := some ``intOpsAddMinusBor_proven },
  { id := "tharkun-int-ops-band-mask-seven", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & 7 == x % 8"
    source := "Tharkun catalogue int-ops:band-mask-seven"
    status := .proven, prop := ``IntOpsBandMaskSeven, thm := some ``intOpsBandMaskSeven_proven },
  { id := "tharkun-int-ops-band-mask-three", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & 3 == x % 4"
    source := "Tharkun catalogue int-ops:band-mask-three"
    status := .proven, prop := ``IntOpsBandMaskThree, thm := some ``intOpsBandMaskThree_proven },
  { id := "tharkun-int-ops-band-minus-bor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x & y) - (x | y) == -(x ^ y)"
    source := "Tharkun catalogue int-ops:band-minus-bor"
    status := .proven, prop := ``IntOpsBandMinusBor, thm := some ``intOpsBandMinusBor_proven },
  { id := "tharkun-int-ops-band-one-mod-two", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x & 1) == x % 2"
    source := "Tharkun catalogue int-ops:band-one-mod-two"
    status := .proven, prop := ``IntOpsBandOneModTwo, thm := some ``intOpsBandOneModTwo_proven },
  { id := "tharkun-int-ops-bor-minus-add", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x | y) - (x + y) == -(x & y)"
    source := "Tharkun catalogue int-ops:bor-minus-add"
    status := .proven, prop := ``IntOpsBorMinusAdd, thm := some ``intOpsBorMinusAdd_proven },
  { id := "tharkun-int-ops-bor-minus-xor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x | y) - (x ^ y) == x & y"
    source := "Tharkun catalogue int-ops:bor-minus-xor"
    status := .proven, prop := ``IntOpsBorMinusXor, thm := some ``intOpsBorMinusXor_proven },
  { id := "tharkun-int-ops-or-minus-and", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x | y) - (x & y) == x ^ y"
    source := "Tharkun catalogue int-ops:or-minus-and"
    status := .proven, prop := ``IntOpsOrMinusAnd, thm := some ``intOpsOrMinusAnd_proven },
  { id := "tharkun-int-ops-pow-mul", pyFile := "Objects/longobject.c"
    pyFns := ["long_pow"]
    statement := "On the catalogue premises, (x * y) ** 2 == (x ** 2) * (y ** 2)"
    source := "Tharkun catalogue int-ops:pow-mul"
    status := .proven, prop := ``IntOpsPowMul, thm := some ``intOpsPowMul_proven },
  { id := "tharkun-int-ops-select-add", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((a + k) if c else (b + k)) == (a if c else b) + k"
    source := "Tharkun catalogue int-ops:select-add"
    status := .proven, prop := ``IntOpsSelectAdd, thm := some ``intOpsSelectAdd_proven },
  { id := "tharkun-int-ops-select-false", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a if False else b) == b"
    source := "Tharkun catalogue int-ops:select-false"
    status := .proven, prop := ``IntOpsSelectFalse, thm := some ``intOpsSelectFalse_proven },
  { id := "tharkun-int-ops-select-max", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (b if a < b else a) == max(a, b)"
    source := "Tharkun catalogue int-ops:select-max"
    status := .proven, prop := ``IntOpsSelectMax, thm := some ``intOpsSelectMax_proven },
  { id := "tharkun-int-ops-select-min", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a if a < b else b) == min(a, b)"
    source := "Tharkun catalogue int-ops:select-min"
    status := .proven, prop := ``IntOpsSelectMin, thm := some ``intOpsSelectMin_proven },
  { id := "tharkun-int-ops-select-mul", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((a * k) if c else (b * k)) == (a if c else b) * k"
    source := "Tharkun catalogue int-ops:select-mul"
    status := .proven, prop := ``IntOpsSelectMul, thm := some ``intOpsSelectMul_proven },
  { id := "tharkun-int-ops-select-neg", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((-a) if c else (-b)) == -(a if c else b)"
    source := "Tharkun catalogue int-ops:select-neg"
    status := .proven, prop := ``IntOpsSelectNeg, thm := some ``intOpsSelectNeg_proven },
  { id := "tharkun-int-ops-select-not-swap", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a if not c else b) == (b if c else a)"
    source := "Tharkun catalogue int-ops:select-not-swap"
    status := .proven, prop := ``IntOpsSelectNotSwap, thm := some ``intOpsSelectNotSwap_proven },
  { id := "tharkun-int-ops-select-same", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a if c else a) == a"
    source := "Tharkun catalogue int-ops:select-same"
    status := .proven, prop := ``IntOpsSelectSame, thm := some ``intOpsSelectSame_proven },
  { id := "tharkun-int-ops-select-true", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a if True else b) == a"
    source := "Tharkun catalogue int-ops:select-true"
    status := .proven, prop := ``IntOpsSelectTrue, thm := some ``intOpsSelectTrue_proven },
  { id := "tharkun-int-ops-sub-x-and", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x - (x & y) == x & ~y"
    source := "Tharkun catalogue int-ops:sub-x-and"
    status := .proven, prop := ``IntOpsSubXAnd, thm := some ``intOpsSubXAnd_proven },
  { id := "tharkun-int-ops-xor-minus-bor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x ^ y) - (x | y) == -(x & y)"
    source := "Tharkun catalogue int-ops:xor-minus-bor"
    status := .proven, prop := ``IntOpsXorMinusBor, thm := some ``intOpsXorMinusBor_proven },
  { id := "tharkun-int-ops-xor-plus-2and", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x ^ y) + 2 * (x & y) == x + y"
    source := "Tharkun catalogue int-ops:xor-plus-2and"
    status := .proven, prop := ``IntOpsXorPlus2and, thm := some ``intOpsXorPlus2and_proven },
  { id := "tharkun-int-relations-bool-and-absorb-or", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and (a or b)) == a"
    source := "Tharkun catalogue int-relations:bool-and-absorb-or"
    status := .proven, prop := ``IntRelationsBoolAndAbsorbOr, thm := some ``intRelationsBoolAndAbsorbOr_proven },
  { id := "tharkun-int-relations-bool-and-assoc", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((a and b) and c) == (a and (b and c))"
    source := "Tharkun catalogue int-relations:bool-and-assoc"
    status := .proven, prop := ``IntRelationsBoolAndAssoc, thm := some ``intRelationsBoolAndAssoc_proven },
  { id := "tharkun-int-relations-bool-and-comm", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and b) == (b and a)"
    source := "Tharkun catalogue int-relations:bool-and-comm"
    status := .proven, prop := ``IntRelationsBoolAndComm, thm := some ``intRelationsBoolAndComm_proven },
  { id := "tharkun-int-relations-bool-and-false", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and False) == False"
    source := "Tharkun catalogue int-relations:bool-and-false"
    status := .proven, prop := ``IntRelationsBoolAndFalse, thm := some ``intRelationsBoolAndFalse_proven },
  { id := "tharkun-int-relations-bool-and-idem", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and a) == a"
    source := "Tharkun catalogue int-relations:bool-and-idem"
    status := .proven, prop := ``IntRelationsBoolAndIdem, thm := some ``intRelationsBoolAndIdem_proven },
  { id := "tharkun-int-relations-bool-and-not-self", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and (not a)) == False"
    source := "Tharkun catalogue int-relations:bool-and-not-self"
    status := .proven, prop := ``IntRelationsBoolAndNotSelf, thm := some ``intRelationsBoolAndNotSelf_proven },
  { id := "tharkun-int-relations-bool-and-true", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a and True) == a"
    source := "Tharkun catalogue int-relations:bool-and-true"
    status := .proven, prop := ``IntRelationsBoolAndTrue, thm := some ``intRelationsBoolAndTrue_proven },
  { id := "tharkun-int-relations-bool-demorgan-and", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a and b)) == ((not a) or (not b))"
    source := "Tharkun catalogue int-relations:bool-demorgan-and"
    status := .proven, prop := ``IntRelationsBoolDemorganAnd, thm := some ``intRelationsBoolDemorganAnd_proven },
  { id := "tharkun-int-relations-bool-demorgan-or", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a or b)) == ((not a) and (not b))"
    source := "Tharkun catalogue int-relations:bool-demorgan-or"
    status := .proven, prop := ``IntRelationsBoolDemorganOr, thm := some ``intRelationsBoolDemorganOr_proven },
  { id := "tharkun-int-relations-bool-eq-true", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, (b == True) == b"
    source := "Tharkun catalogue int-relations:bool-eq-true"
    status := .proven, prop := ``IntRelationsBoolEqTrue, thm := some ``intRelationsBoolEqTrue_proven },
  { id := "tharkun-int-relations-bool-not-not", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (not a)) == a"
    source := "Tharkun catalogue int-relations:bool-not-not"
    status := .proven, prop := ``IntRelationsBoolNotNot, thm := some ``intRelationsBoolNotNot_proven },
  { id := "tharkun-int-relations-bool-or-absorb-and", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or (a and b)) == a"
    source := "Tharkun catalogue int-relations:bool-or-absorb-and"
    status := .proven, prop := ``IntRelationsBoolOrAbsorbAnd, thm := some ``intRelationsBoolOrAbsorbAnd_proven },
  { id := "tharkun-int-relations-bool-or-assoc", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, ((a or b) or c) == (a or (b or c))"
    source := "Tharkun catalogue int-relations:bool-or-assoc"
    status := .proven, prop := ``IntRelationsBoolOrAssoc, thm := some ``intRelationsBoolOrAssoc_proven },
  { id := "tharkun-int-relations-bool-or-comm", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or b) == (b or a)"
    source := "Tharkun catalogue int-relations:bool-or-comm"
    status := .proven, prop := ``IntRelationsBoolOrComm, thm := some ``intRelationsBoolOrComm_proven },
  { id := "tharkun-int-relations-bool-or-false", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or False) == a"
    source := "Tharkun catalogue int-relations:bool-or-false"
    status := .proven, prop := ``IntRelationsBoolOrFalse, thm := some ``intRelationsBoolOrFalse_proven },
  { id := "tharkun-int-relations-bool-or-idem", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or a) == a"
    source := "Tharkun catalogue int-relations:bool-or-idem"
    status := .proven, prop := ``IntRelationsBoolOrIdem, thm := some ``intRelationsBoolOrIdem_proven },
  { id := "tharkun-int-relations-bool-or-not-self", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or (not a)) == True"
    source := "Tharkun catalogue int-relations:bool-or-not-self"
    status := .proven, prop := ``IntRelationsBoolOrNotSelf, thm := some ``intRelationsBoolOrNotSelf_proven },
  { id := "tharkun-int-relations-bool-or-true", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (a or True) == True"
    source := "Tharkun catalogue int-relations:bool-or-true"
    status := .proven, prop := ``IntRelationsBoolOrTrue, thm := some ``intRelationsBoolOrTrue_proven },
  { id := "tharkun-int-relations-eq-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, (x == x) == True"
    source := "Tharkun catalogue int-relations:eq-self"
    status := .proven, prop := ``IntRelationsEqSelf, thm := some ``intRelationsEqSelf_proven },
  { id := "tharkun-int-relations-le-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, (x <= x) == True"
    source := "Tharkun catalogue int-relations:le-self"
    status := .proven, prop := ``IntRelationsLeSelf, thm := some ``intRelationsLeSelf_proven },
  { id := "tharkun-int-relations-lt-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, (x < x) == False"
    source := "Tharkun catalogue int-relations:lt-self"
    status := .proven, prop := ``IntRelationsLtSelf, thm := some ``intRelationsLtSelf_proven },
  { id := "tharkun-int-relations-ne-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, (x != x) == False"
    source := "Tharkun catalogue int-relations:ne-self"
    status := .proven, prop := ``IntRelationsNeSelf, thm := some ``intRelationsNeSelf_proven },
  { id := "tharkun-int-relations-not-eq", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a == b)) == (a != b)"
    source := "Tharkun catalogue int-relations:not-eq"
    status := .proven, prop := ``IntRelationsNotEq, thm := some ``intRelationsNotEq_proven },
  { id := "tharkun-int-relations-not-ge", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a >= b)) == (a < b)"
    source := "Tharkun catalogue int-relations:not-ge"
    status := .proven, prop := ``IntRelationsNotGe, thm := some ``intRelationsNotGe_proven },
  { id := "tharkun-int-relations-not-gt", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a > b)) == (a <= b)"
    source := "Tharkun catalogue int-relations:not-gt"
    status := .proven, prop := ``IntRelationsNotGt, thm := some ``intRelationsNotGt_proven },
  { id := "tharkun-int-relations-not-le", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a <= b)) == (a > b)"
    source := "Tharkun catalogue int-relations:not-le"
    status := .proven, prop := ``IntRelationsNotLe, thm := some ``intRelationsNotLe_proven },
  { id := "tharkun-int-relations-not-lt", pyFile := "Objects/object.c"
    pyFns := ["PyObject_IsTrue"]
    statement := "On the catalogue premises, (not (a < b)) == (a >= b)"
    source := "Tharkun catalogue int-relations:not-lt"
    status := .proven, prop := ``IntRelationsNotLt, thm := some ``intRelationsNotLt_proven },
  { id := "tharkun-int-relations-parity-and", pyFile := "Objects/longobject.c"
    pyFns := ["long_mul", "long_mod"]
    statement := "On the catalogue premises, (x % 2) * (y % 2) == (x * y) % 2"
    source := "Tharkun catalogue int-relations:parity-and"
    status := .proven, prop := ``IntRelationsParityAnd, thm := some ``intRelationsParityAnd_proven },
  { id := "tharkun-iter-builtins-sum-empty", pyFile := "Python/bltinmodule.c"
    pyFns := ["sum", "len"]
    statement := "On the catalogue premises, sum(xs) == 0"
    source := "Tharkun catalogue iter-builtins:sum-empty"
    status := .proven, prop := ``IterBuiltinsSumEmpty, thm := some ``iterBuiltinsSumEmpty_proven },
  { id := "tharkun-strwindows-find-below-rfind", pyFile := "Objects/unicodeobject.c"
    pyFns := ["str.find", "str.rfind"]
    statement := "On the catalogue premises, s.find(t) <= s.rfind(t)"
    source := "Tharkun catalogue strwindows:find-below-rfind"
    status := .proven, prop := ``StrwindowsFindBelowRfind, thm := some ``strwindowsFindBelowRfind_proven },
  { id := "tharkun-strwindows-split-rsplit-agree", pyFile := "Objects/unicodeobject.c"
    pyFns := ["str.split", "str.rsplit", "len"]
    statement := "On the catalogue premises, s.split(sep) == s.rsplit(sep)"
    source := "Tharkun catalogue strwindows:split-rsplit-agree"
    status := .proven, prop := ``StrwindowsSplitRsplitAgree, thm := some ``strwindowsSplitRsplitAgree_proven },
  { id := "tharkun-contract-builtins-builtins-len-nonneg-plain-list", pyFile := "Objects/listobject.c"
    pyFns := ["len"]
    statement := "On the catalogue premises, len(xs) >= 0"
    source := "Tharkun catalogue contract-builtins-builtins:len-nonneg-plain-list"
    status := .proven, prop := ``ContractBuiltinsBuiltinsLenNonnegPlainList, thm := some ``contractBuiltinsBuiltinsLenNonnegPlainList_proven },
  { id := "tharkun-seq-terms-len-nonneg-int", pyFile := "Objects/listobject.c"
    pyFns := ["len"]
    statement := "On the catalogue premises, len(xs) >= 0"
    source := "Tharkun catalogue seq-terms:len-nonneg-int"
    status := .proven, prop := ``SeqTermsLenNonnegInt, thm := some ``seqTermsLenNonnegInt_proven },
  { id := "tharkun-seq-terms-len-nonneg-str", pyFile := "Objects/listobject.c"
    pyFns := ["len"]
    statement := "On the catalogue premises, len(xs) >= 0"
    source := "Tharkun catalogue seq-terms:len-nonneg-str"
    status := .proven, prop := ``SeqTermsLenNonnegStr, thm := some ``seqTermsLenNonnegStr_proven },
  { id := "tharkun-seq-terms-tuple-len-nonneg-int", pyFile := "Objects/tupleobject.c"
    pyFns := ["len"]
    statement := "On the catalogue premises, len(t) >= 0"
    source := "Tharkun catalogue seq-terms:tuple-len-nonneg-int"
    status := .proven, prop := ``SeqTermsTupleLenNonnegInt, thm := some ``seqTermsTupleLenNonnegInt_proven },
  { id := "tharkun-seq-terms-tuple-len-nonneg-str", pyFile := "Objects/tupleobject.c"
    pyFns := ["len"]
    statement := "On the catalogue premises, len(t) >= 0"
    source := "Tharkun catalogue seq-terms:tuple-len-nonneg-str"
    status := .proven, prop := ``SeqTermsTupleLenNonnegStr, thm := some ``seqTermsTupleLenNonnegStr_proven },
  { id := "tharkun-iter-builtins-reversed-list-length", pyFile := "Objects/listobject.c"
    pyFns := ["len", "list", "reversed"]
    statement := "On the catalogue premises, len(list(reversed(xs))) == len(xs)"
    source := "Tharkun catalogue iter-builtins:reversed-list-length"
    status := .proven, prop := ``IterBuiltinsReversedListLength, thm := some ``iterBuiltinsReversedListLength_proven },
  { id := "tharkun-math-gcd-zero", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.gcd", "abs"]
    statement := "On the catalogue premises, math.gcd(a, 0) == abs(a)"
    source := "Tharkun catalogue math:gcd-zero"
    status := .proven, prop := ``MathGcdZero, thm := some ``mathGcdZero_proven },
  { id := "tharkun-int-bounds-square-nonneg", pyFile := "Objects/longobject.c"
    pyFns := ["long_mul"]
    statement := "On the catalogue premises, x * x >= 0"
    source := "Tharkun catalogue int-bounds:square-nonneg"
    status := .proven, prop := ``IntBoundsSquareNonneg, thm := some ``intBoundsSquareNonneg_proven },
  { id := "tharkun-int-bounds-floordiv-le-self", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, x // m <= x"
    source := "Tharkun catalogue int-bounds:floordiv-le-self"
    status := .proven, prop := ``IntBoundsFloordivLeSelf, thm := some ``intBoundsFloordivLeSelf_proven },
  { id := "tharkun-int-bounds-floordiv-mono", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, a // m <= b // m"
    source := "Tharkun catalogue int-bounds:floordiv-mono"
    status := .proven, prop := ``IntBoundsFloordivMono, thm := some ``intBoundsFloordivMono_proven },
  { id := "tharkun-int-ops-div-self", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, x // x == 1"
    source := "Tharkun catalogue int-ops:div-self"
    status := .proven, prop := ``IntOpsDivSelf, thm := some ``intOpsDivSelf_proven },
  { id := "tharkun-int-ops-mod-self", pyFile := "Objects/longobject.c"
    pyFns := ["operator.mod"]
    statement := "On the catalogue premises, x % x == 0"
    source := "Tharkun catalogue int-ops:mod-self"
    status := .proven, prop := ``IntOpsModSelf, thm := some ``intOpsModSelf_proven },
  { id := "tharkun-int-ops-mul-div-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, (x * y) // y == x"
    source := "Tharkun catalogue int-ops:mul-div-cancel"
    status := .proven, prop := ``IntOpsMulDivCancel, thm := some ``intOpsMulDivCancel_proven },
  { id := "tharkun-int-ops-mul-mod-zero", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, (x * y) % y == 0"
    source := "Tharkun catalogue int-ops:mul-mod-zero"
    status := .proven, prop := ``IntOpsMulModZero, thm := some ``intOpsMulModZero_proven },
  { id := "tharkun-int-ops-floordiv-double-neg", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, (-x) // (-y) == x // y"
    source := "Tharkun catalogue int-ops:floordiv-double-neg"
    status := .proven, prop := ``IntOpsFloordivDoubleNeg, thm := some ``intOpsFloordivDoubleNeg_proven },
  { id := "tharkun-int-ops-mod-double-neg", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, (-x) % (-y) == -(x % y)"
    source := "Tharkun catalogue int-ops:mod-double-neg"
    status := .proven, prop := ``IntOpsModDoubleNeg, thm := some ``intOpsModDoubleNeg_proven },
  { id := "tharkun-int-bounds-floordiv-lower", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, (x // y) * y <= x"
    source := "Tharkun catalogue int-bounds:floordiv-lower"
    status := .proven, prop := ``IntBoundsFloordivLower, thm := some ``intBoundsFloordivLower_proven },
  { id := "tharkun-int-bounds-floordiv-upper", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, x < ((x // y) + 1) * y"
    source := "Tharkun catalogue int-bounds:floordiv-upper"
    status := .proven, prop := ``IntBoundsFloordivUpper, thm := some ``intBoundsFloordivUpper_proven },
  { id := "tharkun-int-bounds-half-lt-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_mul"]
    statement := "On the catalogue premises, (n - 1) // 2 < n"
    source := "Tharkun catalogue int-bounds:half-lt-self"
    status := .proven, prop := ``IntBoundsHalfLtSelf, thm := some ``intBoundsHalfLtSelf_proven },
  { id := "tharkun-int-builtins-abs-max-min", pyFile := "Python/bltinmodule.c"
    pyFns := ["abs", "max", "min"]
    statement := "On the catalogue premises, abs(x - y) == max(x, y) - min(x, y)"
    source := "Tharkun catalogue int-builtins:abs-max-min"
    status := .proven, prop := ``IntBuiltinsAbsMaxMin, thm := some ``intBuiltinsAbsMaxMin_proven },
  { id := "tharkun-int-builtins-abs-max-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["max", "abs"]
    statement := "On the catalogue premises, max(-x, x) == abs(x)"
    source := "Tharkun catalogue int-builtins:abs-max-neg"
    status := .proven, prop := ``IntBuiltinsAbsMaxNeg, thm := some ``intBuiltinsAbsMaxNeg_proven },
  { id := "tharkun-int-builtins-abs-min-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "abs"]
    statement := "On the catalogue premises, min(-x, x) == -abs(x)"
    source := "Tharkun catalogue int-builtins:abs-min-neg"
    status := .proven, prop := ``IntBuiltinsAbsMinNeg, thm := some ``intBuiltinsAbsMinNeg_proven },
  { id := "tharkun-int-builtins-abs-square", pyFile := "Python/bltinmodule.c"
    pyFns := ["abs"]
    statement := "On the catalogue premises, abs(x) * abs(x) == x * x"
    source := "Tharkun catalogue int-builtins:abs-square"
    status := .proven, prop := ``IntBuiltinsAbsSquare, thm := some ``intBuiltinsAbsSquare_proven },
  { id := "tharkun-int-builtins-max-assoc-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["max"]
    statement := "On the catalogue premises, max(max(x, y), x) == max(x, y)"
    source := "Tharkun catalogue int-builtins:max-assoc-absorb"
    status := .proven, prop := ``IntBuiltinsMaxAssocAbsorb, thm := some ``intBuiltinsMaxAssocAbsorb_proven },
  { id := "tharkun-int-builtins-max-min-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["max", "min"]
    statement := "On the catalogue premises, max(min(x, y), y) == y"
    source := "Tharkun catalogue int-builtins:max-min-absorb"
    status := .proven, prop := ``IntBuiltinsMaxMinAbsorb, thm := some ``intBuiltinsMaxMinAbsorb_proven },
  { id := "tharkun-int-builtins-max-minus-min", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "max", "abs"]
    statement := "On the catalogue premises, max(x, y) - min(x, y) == abs(x - y)"
    source := "Tharkun catalogue int-builtins:max-minus-min"
    status := .proven, prop := ``IntBuiltinsMaxMinusMin, thm := some ``intBuiltinsMaxMinusMin_proven },
  { id := "tharkun-int-builtins-max-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["max", "min"]
    statement := "On the catalogue premises, max(-x, -y) == -min(x, y)"
    source := "Tharkun catalogue int-builtins:max-neg"
    status := .proven, prop := ``IntBuiltinsMaxNeg, thm := some ``intBuiltinsMaxNeg_proven },
  { id := "tharkun-int-builtins-min-assoc-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["min"]
    statement := "On the catalogue premises, min(min(x, y), x) == min(x, y)"
    source := "Tharkun catalogue int-builtins:min-assoc-absorb"
    status := .proven, prop := ``IntBuiltinsMinAssocAbsorb, thm := some ``intBuiltinsMinAssocAbsorb_proven },
  { id := "tharkun-int-builtins-min-max-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "max"]
    statement := "On the catalogue premises, min(max(x, y), y) == y"
    source := "Tharkun catalogue int-builtins:min-max-absorb"
    status := .proven, prop := ``IntBuiltinsMinMaxAbsorb, thm := some ``intBuiltinsMinMaxAbsorb_proven },
  { id := "tharkun-int-builtins-min-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "max"]
    statement := "On the catalogue premises, min(-x, -y) == -max(x, y)"
    source := "Tharkun catalogue int-builtins:min-neg"
    status := .proven, prop := ``IntBuiltinsMinNeg, thm := some ``intBuiltinsMinNeg_proven },
  { id := "tharkun-int-builtins-min-plus-max", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "max"]
    statement := "On the catalogue premises, min(x, y) + max(x, y) == x + y"
    source := "Tharkun catalogue int-builtins:min-plus-max"
    status := .proven, prop := ``IntBuiltinsMinPlusMax, thm := some ``intBuiltinsMinPlusMax_proven },
  { id := "tharkun-int-relations-cdiv-lower-bound", pyFile := "Objects/longobject.c"
    pyFns := ["divmod"]
    statement := "On the catalogue premises, -(-a // b) * b >= a"
    source := "Tharkun catalogue int-relations:cdiv-lower-bound"
    status := .proven, prop := ``IntRelationsCdivLowerBound, thm := some ``intRelationsCdivLowerBound_proven },
  { id := "tharkun-int-relations-max-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["max", "min"]
    statement := "On the catalogue premises, max(a, min(a, b)) == a"
    source := "Tharkun catalogue int-relations:max-absorb"
    status := .proven, prop := ``IntRelationsMaxAbsorb, thm := some ``intRelationsMaxAbsorb_proven },
  { id := "tharkun-int-relations-min-absorb", pyFile := "Python/bltinmodule.c"
    pyFns := ["min", "max"]
    statement := "On the catalogue premises, min(a, max(a, b)) == a"
    source := "Tharkun catalogue int-relations:min-absorb"
    status := .proven, prop := ``IntRelationsMinAbsorb, thm := some ``intRelationsMinAbsorb_proven },
  { id := "tharkun-int-relations-min-down", pyFile := "Python/bltinmodule.c"
    pyFns := ["min"]
    statement := "On the catalogue premises, min(a, b) == a"
    source := "Tharkun catalogue int-relations:min-down"
    status := .proven, prop := ``IntRelationsMinDown, thm := some ``intRelationsMinDown_proven },
  { id := "tharkun-int-relations-parity-complement", pyFile := "Objects/longobject.c"
    pyFns := ["long_mul"]
    statement := "On the catalogue premises, (x % 2) + ((x + 1) % 2) == 1"
    source := "Tharkun catalogue int-relations:parity-complement"
    status := .proven, prop := ``IntRelationsParityComplement, thm := some ``intRelationsParityComplement_proven },
  { id := "tharkun-int-relations-parity-idempotent", pyFile := "Objects/longobject.c"
    pyFns := ["long_mul"]
    statement := "On the catalogue premises, (x % 2) * (x % 2) == x % 2"
    source := "Tharkun catalogue int-relations:parity-idempotent"
    status := .proven, prop := ``IntRelationsParityIdempotent, thm := some ``intRelationsParityIdempotent_proven },
  { id := "tharkun-strsearch-zfill-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["str.zfill"]
    statement := "On the catalogue premises, len(s.zfill(width)) == max(len(s), width)"
    source := "Tharkun catalogue strsearch:zfill-length"
    status := .proven, prop := ``StrsearchZfillLength, thm := some ``strsearchZfillLength_proven },
  { id := "tharkun-strsearch-center-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["str.center"]
    statement := "On the catalogue premises, len(s.center(width)) == max(len(s), width)"
    source := "Tharkun catalogue strsearch:center-length"
    status := .proven, prop := ``StrsearchCenterLength, thm := some ``strsearchCenterLength_proven },
  { id := "tharkun-strsearch-rfind-bound", pyFile := "Objects/stringlib/fastsearch.h"
    pyFns := ["str.rfind"]
    statement := "On the catalogue premises, s.rfind(t) <= len(s) - len(t)"
    source := "Tharkun catalogue strsearch:rfind-bound"
    status := .proven, prop := ``StrsearchRfindBound, thm := some ``strsearchRfindBound_proven },
  { id := "tharkun-strsearch-partition-rejoin", pyFile := "Objects/stringlib/partition.h"
    pyFns := ["str.partition"]
    statement := "On the catalogue premises, ''.join(s.partition(sep)) == s"
    source := "Tharkun catalogue strsearch:partition-rejoin"
    status := .proven, prop := ``StrsearchPartitionRejoin, thm := some ``strsearchPartitionRejoin_proven },
  { id := "tharkun-strsearch-expandtabs-str-bytes", pyFile := "Objects/stringlib/transmogrify.h"
    pyFns := ["str.expandtabs", "bytes.expandtabs"]
    statement := "On the catalogue premises, ''.join(map(chr, b.expandtabs(t))) == ''.join(map(chr, b)).expandtabs(t)"
    source := "Tharkun catalogue strsearch:expandtabs-str-bytes"
    status := .proven, prop := ``StrsearchExpandtabsStrBytes, thm := some ``strsearchExpandtabsStrBytes_proven },
  { id := "tharkun-strsearch-splitlines-str-bytes", pyFile := "Objects/stringlib/split.h"
    pyFns := ["str.splitlines", "bytes.splitlines"]
    statement := "On the catalogue premises, [''.join(map(chr, x)) for x in b.splitlines(keep)] == ''.join(map(chr, b)).splitlines(keep)"
    source := "Tharkun catalogue strsearch:splitlines-str-bytes"
    status := .proven, prop := ``StrsearchSplitlinesStrBytes, thm := some ``strsearchSplitlinesStrBytes_proven },
  { id := "tharkun-int-relations-abs-mul", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x * y) == abs(x) * abs(y)"
    source := "Tharkun catalogue int-relations:abs-mul"
    status := .proven, prop := ``IntRelationsAbsMul, thm := some ``intRelationsAbsMul_proven },
  { id := "tharkun-int-relations-abs-sign-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(a - b) == b - a"
    source := "Tharkun catalogue int-relations:abs-sign-neg"
    status := .proven, prop := ``IntRelationsAbsSignNeg, thm := some ``intRelationsAbsSignNeg_proven },
  { id := "tharkun-int-relations-abs-sign-nonneg", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(a - b) == a - b"
    source := "Tharkun catalogue int-relations:abs-sign-nonneg"
    status := .proven, prop := ``IntRelationsAbsSignNonneg, thm := some ``intRelationsAbsSignNonneg_proven },
  { id := "tharkun-int-relations-max-up", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_max", "min_max"]
    statement := "On the catalogue premises, max(a, b) == b"
    source := "Tharkun catalogue int-relations:max-up"
    status := .proven, prop := ``IntRelationsMaxUp, thm := some ``intRelationsMaxUp_proven },
  { id := "tharkun-int-bounds-max-ge-left", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_max"]
    statement := "On the catalogue premises, max(x, y) >= x"
    source := "Tharkun catalogue int-bounds:max-ge-left"
    status := .proven, prop := ``IntBoundsMaxGeLeft, thm := some ``intBoundsMaxGeLeft_proven },
  { id := "tharkun-int-bounds-min-le-left", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_min"]
    statement := "On the catalogue premises, min(x, y) <= x"
    source := "Tharkun catalogue int-bounds:min-le-left"
    status := .proven, prop := ``IntBoundsMinLeLeft, thm := some ``intBoundsMinLeLeft_proven },
  { id := "tharkun-int-bounds-abs-ge-self", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x) >= x"
    source := "Tharkun catalogue int-bounds:abs-ge-self"
    status := .proven, prop := ``IntBoundsAbsGeSelf, thm := some ``intBoundsAbsGeSelf_proven },
  { id := "tharkun-int-bounds-abs-ge-neg", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x) >= -x"
    source := "Tharkun catalogue int-bounds:abs-ge-neg"
    status := .proven, prop := ``IntBoundsAbsGeNeg, thm := some ``intBoundsAbsGeNeg_proven },
  { id := "tharkun-int-builtins-abs-idempotent", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(abs(x)) == abs(x)"
    source := "Tharkun catalogue int-builtins:abs-idempotent"
    status := .proven, prop := ``IntBuiltinsAbsIdempotent, thm := some ``intBuiltinsAbsIdempotent_proven },
  { id := "tharkun-int-builtins-abs-negate", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(-x) == abs(x)"
    source := "Tharkun catalogue int-builtins:abs-negate"
    status := .proven, prop := ``IntBuiltinsAbsNegate, thm := some ``intBuiltinsAbsNegate_proven },
  { id := "tharkun-int-builtins-abs-nonnegative", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x) >= 0"
    source := "Tharkun catalogue int-builtins:abs-nonnegative"
    status := .proven, prop := ``IntBuiltinsAbsNonnegative, thm := some ``intBuiltinsAbsNonnegative_proven },
  { id := "tharkun-int-builtins-min-commute", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_min"]
    statement := "On the catalogue premises, min(x, y) == min(y, x)"
    source := "Tharkun catalogue int-builtins:min-commute"
    status := .proven, prop := ``IntBuiltinsMinCommute, thm := some ``intBuiltinsMinCommute_proven },
  { id := "tharkun-int-builtins-max-commute", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_max"]
    statement := "On the catalogue premises, max(x, y) == max(y, x)"
    source := "Tharkun catalogue int-builtins:max-commute"
    status := .proven, prop := ``IntBuiltinsMaxCommute, thm := some ``intBuiltinsMaxCommute_proven },
  { id := "tharkun-int-builtins-min-idempotent", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_min"]
    statement := "On the catalogue premises, min(x, x) == x"
    source := "Tharkun catalogue int-builtins:min-idempotent"
    status := .proven, prop := ``IntBuiltinsMinIdempotent, thm := some ``intBuiltinsMinIdempotent_proven },
  { id := "tharkun-int-builtins-max-idempotent", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_max"]
    statement := "On the catalogue premises, max(x, x) == x"
    source := "Tharkun catalogue int-builtins:max-idempotent"
    status := .proven, prop := ``IntBuiltinsMaxIdempotent, thm := some ``intBuiltinsMaxIdempotent_proven },
  { id := "tharkun-int-builtins-min-below-max", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_min", "builtin_max"]
    statement := "On the catalogue premises, min(x, y) <= max(x, y)"
    source := "Tharkun catalogue int-builtins:min-below-max"
    status := .proven, prop := ``IntBuiltinsMinBelowMax, thm := some ``intBuiltinsMinBelowMax_proven },
  { id := "tharkun-int-builtins-floordiv-mod-reconstruct", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, (x // y) * y + x % y == x"
    source := "Tharkun catalogue int-builtins:floordiv-mod-reconstruct"
    status := .proven, prop := ``IntBuiltinsFloordivModReconstruct, thm := some ``intBuiltinsFloordivModReconstruct_proven },
  { id := "tharkun-int-builtins-mod-below-positive-divisor", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % y < y"
    source := "Tharkun catalogue int-builtins:mod-below-positive-divisor"
    status := .proven, prop := ``IntBuiltinsModBelowPositiveDivisor, thm := some ``intBuiltinsModBelowPositiveDivisor_proven },
  { id := "tharkun-int-builtins-mod-nonnegative-for-positive-divisor", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % y >= 0"
    source := "Tharkun catalogue int-builtins:mod-nonnegative-for-positive-divisor"
    status := .proven, prop := ``IntBuiltinsModNonnegativeForPositiveDivisor, thm := some ``intBuiltinsModNonnegativeForPositiveDivisor_proven },
  { id := "tharkun-int-builtins-abs-diff", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x - y) == abs(y - x)"
    source := "Tharkun catalogue int-builtins:abs-diff"
    status := .proven, prop := ``IntBuiltinsAbsDiff, thm := some ``intBuiltinsAbsDiff_proven },
  { id := "tharkun-int-ops-divmod-ident", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, (x // k) * k + x % k == x"
    source := "Tharkun catalogue int-ops:divmod-ident"
    status := .proven, prop := ``IntOpsDivmodIdent, thm := some ``intOpsDivmodIdent_proven },
  { id := "tharkun-int-ops-floordiv-met-mod", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x // y == (x - x % y) // y"
    source := "Tharkun catalogue int-ops:floordiv-met-mod"
    status := .proven, prop := ``IntOpsFloordivMetMod, thm := some ``intOpsFloordivMetMod_proven },
  { id := "tharkun-int-ops-mod-lower-pos", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % k >= 0"
    source := "Tharkun catalogue int-ops:mod-lower-pos"
    status := .proven, prop := ``IntOpsModLowerPos, thm := some ``intOpsModLowerPos_proven },
  { id := "tharkun-int-ops-mod-upper-pos", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % k < k"
    source := "Tharkun catalogue int-ops:mod-upper-pos"
    status := .proven, prop := ``IntOpsModUpperPos, thm := some ``intOpsModUpperPos_proven },
  { id := "tharkun-int-ops-mod-lower-neg", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % k > k"
    source := "Tharkun catalogue int-ops:mod-lower-neg"
    status := .proven, prop := ``IntOpsModLowerNeg, thm := some ``intOpsModLowerNeg_proven },
  { id := "tharkun-int-ops-mod-upper-neg", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % k <= 0"
    source := "Tharkun catalogue int-ops:mod-upper-neg"
    status := .proven, prop := ``IntOpsModUpperNeg, thm := some ``intOpsModUpperNeg_proven },
  { id := "tharkun-int-ops-floordiv-one", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x // 1 == x"
    source := "Tharkun catalogue int-ops:floordiv-one"
    status := .proven, prop := ``IntOpsFloordivOne, thm := some ``intOpsFloordivOne_proven },
  { id := "tharkun-int-ops-mod-one", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % 1 == 0"
    source := "Tharkun catalogue int-ops:mod-one"
    status := .proven, prop := ``IntOpsModOne, thm := some ``intOpsModOne_proven },
  { id := "tharkun-int-ops-invert-neg", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "long_neg", "long_bitwise"]
    statement := "On the catalogue premises, ~x == -(x + 1)"
    source := "Tharkun catalogue int-ops:invert-neg"
    status := .proven, prop := ``IntOpsInvertNeg, thm := some ``intOpsInvertNeg_proven },
  { id := "tharkun-int-ops-xor-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x ^ x == 0"
    source := "Tharkun catalogue int-ops:xor-self"
    status := .proven, prop := ``IntOpsXorSelf, thm := some ``intOpsXorSelf_proven },
  { id := "tharkun-int-ops-and-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & 0 == 0"
    source := "Tharkun catalogue int-ops:and-zero"
    status := .proven, prop := ``IntOpsAndZero, thm := some ``intOpsAndZero_proven },
  { id := "tharkun-int-ops-or-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x | 0 == x"
    source := "Tharkun catalogue int-ops:or-zero"
    status := .proven, prop := ``IntOpsOrZero, thm := some ``intOpsOrZero_proven },
  { id := "tharkun-int-ops-and-comm", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & y == y & x"
    source := "Tharkun catalogue int-ops:and-comm"
    status := .proven, prop := ``IntOpsAndComm, thm := some ``intOpsAndComm_proven },
  { id := "tharkun-int-ops-or-comm", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x | y == y | x"
    source := "Tharkun catalogue int-ops:or-comm"
    status := .proven, prop := ``IntOpsOrComm, thm := some ``intOpsOrComm_proven },
  { id := "tharkun-int-ops-xor-comm", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x ^ y == y ^ x"
    source := "Tharkun catalogue int-ops:xor-comm"
    status := .proven, prop := ``IntOpsXorComm, thm := some ``intOpsXorComm_proven },
  { id := "tharkun-int-ops-add-zero-right", pyFile := "Objects/longobject.c"
    pyFns := ["x_add"]
    statement := "On the catalogue premises, x + 0 == x"
    source := "Tharkun catalogue int-ops:add-zero-right"
    status := .proven, prop := ``IntOpsAddZeroRight, thm := some ``intOpsAddZeroRight_proven },
  { id := "tharkun-int-ops-add-zero-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_add"]
    statement := "On the catalogue premises, 0 + x == x"
    source := "Tharkun catalogue int-ops:add-zero-left"
    status := .proven, prop := ``IntOpsAddZeroLeft, thm := some ``intOpsAddZeroLeft_proven },
  { id := "tharkun-int-ops-sub-zero", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub"]
    statement := "On the catalogue premises, x - 0 == x"
    source := "Tharkun catalogue int-ops:sub-zero"
    status := .proven, prop := ``IntOpsSubZero, thm := some ``intOpsSubZero_proven },
  { id := "tharkun-int-ops-mul-one-right", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul"]
    statement := "On the catalogue premises, x * 1 == x"
    source := "Tharkun catalogue int-ops:mul-one-right"
    status := .proven, prop := ``IntOpsMulOneRight, thm := some ``intOpsMulOneRight_proven },
  { id := "tharkun-int-ops-mul-one-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul"]
    statement := "On the catalogue premises, 1 * x == x"
    source := "Tharkun catalogue int-ops:mul-one-left"
    status := .proven, prop := ``IntOpsMulOneLeft, thm := some ``intOpsMulOneLeft_proven },
  { id := "tharkun-int-ops-sub-self", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub"]
    statement := "On the catalogue premises, x - x == 0"
    source := "Tharkun catalogue int-ops:sub-self"
    status := .proven, prop := ``IntOpsSubSelf, thm := some ``intOpsSubSelf_proven },
  { id := "tharkun-int-ops-add-comm", pyFile := "Objects/longobject.c"
    pyFns := ["x_add"]
    statement := "On the catalogue premises, x + y == y + x"
    source := "Tharkun catalogue int-ops:add-comm"
    status := .proven, prop := ``IntOpsAddComm, thm := some ``intOpsAddComm_proven },
  { id := "tharkun-int-ops-mul-comm", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul"]
    statement := "On the catalogue premises, x * y == y * x"
    source := "Tharkun catalogue int-ops:mul-comm"
    status := .proven, prop := ``IntOpsMulComm, thm := some ``intOpsMulComm_proven },
  { id := "tharkun-int-ops-neg-neg", pyFile := "Objects/longobject.c"
    pyFns := ["long_neg"]
    statement := "On the catalogue premises, -(-x) == x"
    source := "Tharkun catalogue int-ops:neg-neg"
    status := .proven, prop := ``IntOpsNegNeg, thm := some ``intOpsNegNeg_proven },
  { id := "tharkun-int-ops-neg-mul-neg", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul", "long_neg"]
    statement := "On the catalogue premises, (-x) * (-y) == x * y"
    source := "Tharkun catalogue int-ops:neg-mul-neg"
    status := .proven, prop := ``IntOpsNegMulNeg, thm := some ``intOpsNegMulNeg_proven },
  { id := "tharkun-int-ops-mul-neg-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul", "long_neg"]
    statement := "On the catalogue premises, (-x) * y == -(x * y)"
    source := "Tharkun catalogue int-ops:mul-neg-left"
    status := .proven, prop := ``IntOpsMulNegLeft, thm := some ``intOpsMulNegLeft_proven },
  { id := "tharkun-int-ops-add-neg", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub", "long_neg"]
    statement := "On the catalogue premises, x + (-y) == x - y"
    source := "Tharkun catalogue int-ops:add-neg"
    status := .proven, prop := ``IntOpsAddNeg, thm := some ``intOpsAddNeg_proven },
  { id := "tharkun-int-ops-sub-neg", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub", "long_neg"]
    statement := "On the catalogue premises, x - (-y) == x + y"
    source := "Tharkun catalogue int-ops:sub-neg"
    status := .proven, prop := ``IntOpsSubNeg, thm := some ``intOpsSubNeg_proven },
  { id := "tharkun-int-ops-neg-sub", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_neg"]
    statement := "On the catalogue premises, -(x - y) == y - x"
    source := "Tharkun catalogue int-ops:neg-sub"
    status := .proven, prop := ``IntOpsNegSub, thm := some ``intOpsNegSub_proven },
  { id := "tharkun-int-ops-mul-neg-one", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul", "long_neg"]
    statement := "On the catalogue premises, x * -1 == -x"
    source := "Tharkun catalogue int-ops:mul-neg-one"
    status := .proven, prop := ``IntOpsMulNegOne, thm := some ``intOpsMulNegOne_proven },
  { id := "tharkun-int-ops-sub-add-cancel-right", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x + y) - y == x"
    source := "Tharkun catalogue int-ops:sub-add-cancel-right"
    status := .proven, prop := ``IntOpsSubAddCancelRight, thm := some ``intOpsSubAddCancelRight_proven },
  { id := "tharkun-int-ops-sub-add-cancel-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x + y) - x == y"
    source := "Tharkun catalogue int-ops:sub-add-cancel-left"
    status := .proven, prop := ``IntOpsSubAddCancelLeft, thm := some ``intOpsSubAddCancelLeft_proven },
  { id := "tharkun-int-ops-add-sub-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, x + (y - x) == y"
    source := "Tharkun catalogue int-ops:add-sub-cancel"
    status := .proven, prop := ``IntOpsAddSubCancel, thm := some ``intOpsAddSubCancel_proven },
  { id := "tharkun-int-ops-sub-sub-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub"]
    statement := "On the catalogue premises, x - (x - y) == y"
    source := "Tharkun catalogue int-ops:sub-sub-cancel"
    status := .proven, prop := ``IntOpsSubSubCancel, thm := some ``intOpsSubSubCancel_proven },
  { id := "tharkun-int-ops-sub-add-left-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x - y) + y == x"
    source := "Tharkun catalogue int-ops:sub-add-left-cancel"
    status := .proven, prop := ``IntOpsSubAddLeftCancel, thm := some ``intOpsSubAddLeftCancel_proven },
  { id := "tharkun-int-ops-sub-neg-self", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_neg"]
    statement := "On the catalogue premises, (x - y) - x == -y"
    source := "Tharkun catalogue int-ops:sub-neg-self"
    status := .proven, prop := ``IntOpsSubNegSelf, thm := some ``intOpsSubNegSelf_proven },
  { id := "tharkun-int-ops-sub-from-add", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub", "long_neg"]
    statement := "On the catalogue premises, x - (x + y) == -y"
    source := "Tharkun catalogue int-ops:sub-from-add"
    status := .proven, prop := ``IntOpsSubFromAdd, thm := some ``intOpsSubFromAdd_proven },
  { id := "tharkun-int-ops-sub-shared-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x + y) - (x + z) == y - z"
    source := "Tharkun catalogue int-ops:sub-shared-left"
    status := .proven, prop := ``IntOpsSubSharedLeft, thm := some ``intOpsSubSharedLeft_proven },
  { id := "tharkun-int-ops-sub-diff-shared", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub"]
    statement := "On the catalogue premises, (x - z) - (y - z) == x - y"
    source := "Tharkun catalogue int-ops:sub-diff-shared"
    status := .proven, prop := ``IntOpsSubDiffShared, thm := some ``intOpsSubDiffShared_proven },
  { id := "tharkun-int-ops-add-neg-self", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "long_neg"]
    statement := "On the catalogue premises, x + (-x) == 0"
    source := "Tharkun catalogue int-ops:add-neg-self"
    status := .proven, prop := ``IntOpsAddNegSelf, thm := some ``intOpsAddNegSelf_proven },
  { id := "tharkun-int-ops-zero-sub", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_neg"]
    statement := "On the catalogue premises, 0 - x == -x"
    source := "Tharkun catalogue int-ops:zero-sub"
    status := .proven, prop := ``IntOpsZeroSub, thm := some ``intOpsZeroSub_proven },
  { id := "tharkun-int-ops-div-neg-one", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x // -1 == -x"
    source := "Tharkun catalogue int-ops:div-neg-one"
    status := .proven, prop := ``IntOpsDivNegOne, thm := some ``intOpsDivNegOne_proven },
  { id := "tharkun-int-ops-mod-neg-one", pyFile := "Objects/longobject.c"
    pyFns := ["l_divmod"]
    statement := "On the catalogue premises, x % -1 == 0"
    source := "Tharkun catalogue int-ops:mod-neg-one"
    status := .proven, prop := ``IntOpsModNegOne, thm := some ``intOpsModNegOne_proven },
  { id := "tharkun-int-ops-mul-zero", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul"]
    statement := "On the catalogue premises, x * 0 == 0"
    source := "Tharkun catalogue int-ops:mul-zero"
    status := .proven, prop := ``IntOpsMulZero, thm := some ``intOpsMulZero_proven },
  { id := "tharkun-int-ops-bnot-bnot", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, ~(~x) == x"
    source := "Tharkun catalogue int-ops:bnot-bnot"
    status := .proven, prop := ``IntOpsBnotBnot, thm := some ``intOpsBnotBnot_proven },
  { id := "tharkun-int-ops-bnot-add-one", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "long_neg", "long_bitwise"]
    statement := "On the catalogue premises, (~x) + 1 == -x"
    source := "Tharkun catalogue int-ops:bnot-add-one"
    status := .proven, prop := ``IntOpsBnotAddOne, thm := some ``intOpsBnotAddOne_proven },
  { id := "tharkun-int-ops-bnot-neg", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_neg", "long_bitwise"]
    statement := "On the catalogue premises, ~(-x) == x - 1"
    source := "Tharkun catalogue int-ops:bnot-neg"
    status := .proven, prop := ``IntOpsBnotNeg, thm := some ``intOpsBnotNeg_proven },
  { id := "tharkun-int-ops-neg-one-sub", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_bitwise"]
    statement := "On the catalogue premises, -1 - x == ~x"
    source := "Tharkun catalogue int-ops:neg-one-sub"
    status := .proven, prop := ``IntOpsNegOneSub, thm := some ``intOpsNegOneSub_proven },
  { id := "tharkun-int-ops-bnot-add-self", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "long_bitwise"]
    statement := "On the catalogue premises, (~x) + x == -1"
    source := "Tharkun catalogue int-ops:bnot-add-self"
    status := .proven, prop := ``IntOpsBnotAddSelf, thm := some ``intOpsBnotAddSelf_proven },
  { id := "tharkun-int-ops-bnot-and-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) & x == 0"
    source := "Tharkun catalogue int-ops:bnot-and-self"
    status := .proven, prop := ``IntOpsBnotAndSelf, thm := some ``intOpsBnotAndSelf_proven },
  { id := "tharkun-int-ops-bnot-or-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) | x == -1"
    source := "Tharkun catalogue int-ops:bnot-or-self"
    status := .proven, prop := ``IntOpsBnotOrSelf, thm := some ``intOpsBnotOrSelf_proven },
  { id := "tharkun-int-ops-bnot-xor-self", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) ^ x == -1"
    source := "Tharkun catalogue int-ops:bnot-xor-self"
    status := .proven, prop := ``IntOpsBnotXorSelf, thm := some ``intOpsBnotXorSelf_proven },
  { id := "tharkun-int-ops-bor-same", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x | x == x"
    source := "Tharkun catalogue int-ops:bor-same"
    status := .proven, prop := ``IntOpsBorSame, thm := some ``intOpsBorSame_proven },
  { id := "tharkun-int-ops-bxor-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x ^ 0 == x"
    source := "Tharkun catalogue int-ops:bxor-zero"
    status := .proven, prop := ``IntOpsBxorZero, thm := some ``intOpsBxorZero_proven },
  { id := "tharkun-int-ops-band-minus-one", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & -1 == x"
    source := "Tharkun catalogue int-ops:band-minus-one"
    status := .proven, prop := ``IntOpsBandMinusOne, thm := some ``intOpsBandMinusOne_proven },
  { id := "tharkun-int-ops-bor-minus-one", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x | -1 == -1"
    source := "Tharkun catalogue int-ops:bor-minus-one"
    status := .proven, prop := ``IntOpsBorMinusOne, thm := some ``intOpsBorMinusOne_proven },
  { id := "tharkun-int-ops-xor-xor-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x ^ y) ^ y == x"
    source := "Tharkun catalogue int-ops:xor-xor-cancel"
    status := .proven, prop := ``IntOpsXorXorCancel, thm := some ``intOpsXorXorCancel_proven },
  { id := "tharkun-int-ops-or-and-absorb", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x | (x & y) == x"
    source := "Tharkun catalogue int-ops:or-and-absorb"
    status := .proven, prop := ``IntOpsOrAndAbsorb, thm := some ``intOpsOrAndAbsorb_proven },
  { id := "tharkun-int-ops-and-or-absorb", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & (x | y) == x"
    source := "Tharkun catalogue int-ops:and-or-absorb"
    status := .proven, prop := ``IntOpsAndOrAbsorb, thm := some ``intOpsAndOrAbsorb_proven },
  { id := "tharkun-int-ops-and-xor-x", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, x & (x ^ y) == x & ~y"
    source := "Tharkun catalogue int-ops:and-xor-x"
    status := .proven, prop := ``IntOpsAndXorX, thm := some ``intOpsAndXorX_proven },
  { id := "tharkun-int-ops-band-xor-or", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (x & y) ^ (x ^ y) == x | y"
    source := "Tharkun catalogue int-ops:band-xor-or"
    status := .proven, prop := ``IntOpsBandXorOr, thm := some ``intOpsBandXorOr_proven },
  { id := "tharkun-int-ops-bnot-and", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) & (~y) == ~(x | y)"
    source := "Tharkun catalogue int-ops:bnot-and"
    status := .proven, prop := ``IntOpsBnotAnd, thm := some ``intOpsBnotAnd_proven },
  { id := "tharkun-int-ops-bnot-or", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) | (~y) == ~(x & y)"
    source := "Tharkun catalogue int-ops:bnot-or"
    status := .proven, prop := ``IntOpsBnotOr, thm := some ``intOpsBnotOr_proven },
  { id := "tharkun-int-ops-bnot-xor", pyFile := "Objects/longobject.c"
    pyFns := ["long_bitwise"]
    statement := "On the catalogue premises, (~x) ^ (~y) == x ^ y"
    source := "Tharkun catalogue int-ops:bnot-xor"
    status := .proven, prop := ``IntOpsBnotXor, thm := some ``intOpsBnotXor_proven },
  { id := "tharkun-int-ops-sub-shared-add", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x + z) - (y + z) == x - y"
    source := "Tharkun catalogue int-ops:sub-shared-add"
    status := .proven, prop := ``IntOpsSubSharedAdd, thm := some ``intOpsSubSharedAdd_proven },
  { id := "tharkun-int-ops-add-sub-shared", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x - y) + (y + z) == x + z"
    source := "Tharkun catalogue int-ops:add-sub-shared"
    status := .proven, prop := ``IntOpsAddSubShared, thm := some ``intOpsAddSubShared_proven },
  { id := "tharkun-int-ops-add-nested-sub", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, x + (y + (z - x)) == y + z"
    source := "Tharkun catalogue int-ops:add-nested-sub"
    status := .proven, prop := ``IntOpsAddNestedSub, thm := some ``intOpsAddNestedSub_proven },
  { id := "tharkun-int-ops-neg-add", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "long_neg"]
    statement := "On the catalogue premises, -(x + y) == (-x) + (-y)"
    source := "Tharkun catalogue int-ops:neg-add"
    status := .proven, prop := ``IntOpsNegAdd, thm := some ``intOpsNegAdd_proven },
  { id := "tharkun-int-ops-bnot-def", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "long_neg", "long_bitwise"]
    statement := "On the catalogue premises, ~x == -x - 1"
    source := "Tharkun catalogue int-ops:bnot-def"
    status := .proven, prop := ``IntOpsBnotDef, thm := some ``intOpsBnotDef_proven },
  { id := "tharkun-int-ops-add-assoc", pyFile := "Objects/longobject.c"
    pyFns := ["x_add"]
    statement := "On the catalogue premises, (x + y) + z == x + (y + z)"
    source := "Tharkun catalogue int-ops:add-assoc"
    status := .proven, prop := ``IntOpsAddAssoc, thm := some ``intOpsAddAssoc_proven },
  { id := "tharkun-int-ops-mul-assoc", pyFile := "Objects/longobject.c"
    pyFns := ["x_mul"]
    statement := "On the catalogue premises, (x * y) * z == x * (y * z)"
    source := "Tharkun catalogue int-ops:mul-assoc"
    status := .proven, prop := ``IntOpsMulAssoc, thm := some ``intOpsMulAssoc_proven },
  { id := "tharkun-int-ops-mul-distrib-add-left", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_mul"]
    statement := "On the catalogue premises, x * (y + z) == x * y + x * z"
    source := "Tharkun catalogue int-ops:mul-distrib-add-left"
    status := .proven, prop := ``IntOpsMulDistribAddLeft, thm := some ``intOpsMulDistribAddLeft_proven },
  { id := "tharkun-int-ops-mul-distrib-add-right", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_mul"]
    statement := "On the catalogue premises, (x + y) * z == x * z + y * z"
    source := "Tharkun catalogue int-ops:mul-distrib-add-right"
    status := .proven, prop := ``IntOpsMulDistribAddRight, thm := some ``intOpsMulDistribAddRight_proven },
  { id := "tharkun-int-ops-mul-distrib-sub", pyFile := "Objects/longobject.c"
    pyFns := ["x_sub", "x_mul"]
    statement := "On the catalogue premises, x * (y - z) == x * y - x * z"
    source := "Tharkun catalogue int-ops:mul-distrib-sub"
    status := .proven, prop := ``IntOpsMulDistribSub, thm := some ``intOpsMulDistribSub_proven },
  { id := "tharkun-int-ops-sub-add-shift", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x - y) + z == x + (z - y)"
    source := "Tharkun catalogue int-ops:sub-add-shift"
    status := .proven, prop := ``IntOpsSubAddShift, thm := some ``intOpsSubAddShift_proven },
  { id := "tharkun-int-ops-sub-add-assoc", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_sub"]
    statement := "On the catalogue premises, (x + y) - z == x + (y - z)"
    source := "Tharkun catalogue int-ops:sub-add-assoc"
    status := .proven, prop := ``IntOpsSubAddAssoc, thm := some ``intOpsSubAddAssoc_proven },
  { id := "tharkun-int-ops-mul-add-factor", pyFile := "Objects/longobject.c"
    pyFns := ["x_add", "x_mul"]
    statement := "On the catalogue premises, a * x + a == a * (x + 1)"
    source := "Tharkun catalogue int-ops:mul-add-factor"
    status := .proven, prop := ``IntOpsMulAddFactor, thm := some ``intOpsMulAddFactor_proven },
  { id := "tharkun-int-relations-lt-implies-ne", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, a != b"
    source := "Tharkun catalogue int-relations:lt-implies-ne"
    status := .proven, prop := ``IntRelationsLtImpliesNe, thm := some ``intRelationsLtImpliesNe_proven },
  { id := "tharkun-int-relations-lt-lte-trans", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, a < c"
    source := "Tharkun catalogue int-relations:lt-lte-trans"
    status := .proven, prop := ``IntRelationsLtLteTrans, thm := some ``intRelationsLtLteTrans_proven },
  { id := "tharkun-int-relations-lt-trans", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, a < c"
    source := "Tharkun catalogue int-relations:lt-trans"
    status := .proven, prop := ``IntRelationsLtTrans, thm := some ``intRelationsLtTrans_proven },
  { id := "tharkun-int-relations-lte-lt-trans", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, a < c"
    source := "Tharkun catalogue int-relations:lte-lt-trans"
    status := .proven, prop := ``IntRelationsLteLtTrans, thm := some ``intRelationsLteLtTrans_proven },
  { id := "tharkun-int-relations-lte-trans", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "On the catalogue premises, a <= c"
    source := "Tharkun catalogue int-relations:lte-trans"
    status := .proven, prop := ``IntRelationsLteTrans, thm := some ``intRelationsLteTrans_proven },
  { id := "tharkun-int-relations-triangle", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "On the catalogue premises, abs(x + y) <= abs(x) + abs(y)"
    source := "Tharkun catalogue int-relations:triangle"
    status := .proven, prop := ``IntRelationsTriangle, thm := some ``intRelationsTriangle_proven },
  { id := "tharkun-int-relations-lt-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a < b) == (b > a)"
    source := "Tharkun catalogue int-relations:lt-flip"
    status := .proven, prop := ``IntRelationsLtFlip, thm := some ``intRelationsLtFlip_proven },
  { id := "tharkun-int-relations-gt-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a > b) == (b < a)"
    source := "Tharkun catalogue int-relations:gt-flip"
    status := .proven, prop := ``IntRelationsGtFlip, thm := some ``intRelationsGtFlip_proven },
  { id := "tharkun-int-relations-le-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a <= b) == (b >= a)"
    source := "Tharkun catalogue int-relations:le-flip"
    status := .proven, prop := ``IntRelationsLeFlip, thm := some ``intRelationsLeFlip_proven },
  { id := "tharkun-int-relations-ge-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a >= b) == (b <= a)"
    source := "Tharkun catalogue int-relations:ge-flip"
    status := .proven, prop := ``IntRelationsGeFlip, thm := some ``intRelationsGeFlip_proven },
  { id := "tharkun-int-relations-eq-symm", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a == b) == (b == a)"
    source := "Tharkun catalogue int-relations:eq-symm"
    status := .proven, prop := ``IntRelationsEqSymm, thm := some ``intRelationsEqSymm_proven },
  { id := "tharkun-int-relations-ne-symm", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (a != b) == (b != a)"
    source := "Tharkun catalogue int-relations:ne-symm"
    status := .proven, prop := ``IntRelationsNeSymm, thm := some ``intRelationsNeSymm_proven },
  { id := "tharkun-int-relations-lin-add-lt", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) < c) == (t < (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-lt"
    status := .proven, prop := ``IntRelationsLinAddLt, thm := some ``intRelationsLinAddLt_proven },
  { id := "tharkun-int-relations-lin-sub-lt", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) < c) == (t < (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-lt"
    status := .proven, prop := ``IntRelationsLinSubLt, thm := some ``intRelationsLinSubLt_proven },
  { id := "tharkun-int-relations-lin-add-le", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) <= c) == (t <= (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-le"
    status := .proven, prop := ``IntRelationsLinAddLe, thm := some ``intRelationsLinAddLe_proven },
  { id := "tharkun-int-relations-lin-sub-le", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) <= c) == (t <= (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-le"
    status := .proven, prop := ``IntRelationsLinSubLe, thm := some ``intRelationsLinSubLe_proven },
  { id := "tharkun-int-relations-lin-add-gt", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) > c) == (t > (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-gt"
    status := .proven, prop := ``IntRelationsLinAddGt, thm := some ``intRelationsLinAddGt_proven },
  { id := "tharkun-int-relations-lin-sub-gt", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) > c) == (t > (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-gt"
    status := .proven, prop := ``IntRelationsLinSubGt, thm := some ``intRelationsLinSubGt_proven },
  { id := "tharkun-int-relations-lin-add-ge", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) >= c) == (t >= (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-ge"
    status := .proven, prop := ``IntRelationsLinAddGe, thm := some ``intRelationsLinAddGe_proven },
  { id := "tharkun-int-relations-lin-sub-ge", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) >= c) == (t >= (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-ge"
    status := .proven, prop := ``IntRelationsLinSubGe, thm := some ``intRelationsLinSubGe_proven },
  { id := "tharkun-int-relations-lin-add-eq", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) == c) == (t == (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-eq"
    status := .proven, prop := ``IntRelationsLinAddEq, thm := some ``intRelationsLinAddEq_proven },
  { id := "tharkun-int-relations-lin-sub-eq", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) == c) == (t == (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-eq"
    status := .proven, prop := ``IntRelationsLinSubEq, thm := some ``intRelationsLinSubEq_proven },
  { id := "tharkun-int-relations-lin-add-ne", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t + k) != c) == (t != (c - k))"
    source := "Tharkun catalogue int-relations:lin-add-ne"
    status := .proven, prop := ``IntRelationsLinAddNe, thm := some ``intRelationsLinAddNe_proven },
  { id := "tharkun-int-relations-lin-sub-ne", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((t - k) != c) == (t != (c + k))"
    source := "Tharkun catalogue int-relations:lin-sub-ne"
    status := .proven, prop := ``IntRelationsLinSubNe, thm := some ``intRelationsLinSubNe_proven },
  { id := "tharkun-int-relations-lt-iff-le-pred", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x < y) == (x <= y - 1)"
    source := "Tharkun catalogue int-relations:lt-iff-le-pred"
    status := .proven, prop := ``IntRelationsLtIffLePred, thm := some ``intRelationsLtIffLePred_proven },
  { id := "tharkun-int-relations-le-iff-lt-succ", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x <= y) == (x < y + 1)"
    source := "Tharkun catalogue int-relations:le-iff-lt-succ"
    status := .proven, prop := ``IntRelationsLeIffLtSucc, thm := some ``intRelationsLeIffLtSucc_proven },
  { id := "tharkun-int-relations-lt-iff-add-one-le", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x < y) == (x + 1 <= y)"
    source := "Tharkun catalogue int-relations:lt-iff-add-one-le"
    status := .proven, prop := ``IntRelationsLtIffAddOneLe, thm := some ``intRelationsLtIffAddOneLe_proven },
  { id := "tharkun-int-relations-gt-iff-succ-ge", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x > y) == (x - 1 >= y)"
    source := "Tharkun catalogue int-relations:gt-iff-succ-ge"
    status := .proven, prop := ``IntRelationsGtIffSuccGe, thm := some ``intRelationsGtIffSuccGe_proven },
  { id := "tharkun-int-relations-ge-iff-lt-succ", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x >= y) == (y < x + 1)"
    source := "Tharkun catalogue int-relations:ge-iff-lt-succ"
    status := .proven, prop := ``IntRelationsGeIffLtSucc, thm := some ``intRelationsGeIffLtSucc_proven },
  { id := "tharkun-int-relations-eq-sub-zero", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((x - y) == 0) == (x == y)"
    source := "Tharkun catalogue int-relations:eq-sub-zero"
    status := .proven, prop := ``IntRelationsEqSubZero, thm := some ``intRelationsEqSubZero_proven },
  { id := "tharkun-int-relations-eq-add-cancel", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((x + y) == y) == (x == 0)"
    source := "Tharkun catalogue int-relations:eq-add-cancel"
    status := .proven, prop := ``IntRelationsEqAddCancel, thm := some ``intRelationsEqAddCancel_proven },
  { id := "tharkun-int-relations-eq-neg", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, ((-x) == (-y)) == (x == y)"
    source := "Tharkun catalogue int-relations:eq-neg"
    status := .proven, prop := ``IntRelationsEqNeg, thm := some ``intRelationsEqNeg_proven },
  { id := "tharkun-int-relations-le-neg-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x <= y) == (-y <= -x)"
    source := "Tharkun catalogue int-relations:le-neg-flip"
    status := .proven, prop := ``IntRelationsLeNegFlip, thm := some ``intRelationsLeNegFlip_proven },
  { id := "tharkun-int-relations-lt-neg-flip", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x < y) == (-y < -x)"
    source := "Tharkun catalogue int-relations:lt-neg-flip"
    status := .proven, prop := ``IntRelationsLtNegFlip, thm := some ``intRelationsLtNegFlip_proven },
  { id := "tharkun-int-relations-lt-zero-le-negone", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x < 0) == (x <= -1)"
    source := "Tharkun catalogue int-relations:lt-zero-le-negone"
    status := .proven, prop := ``IntRelationsLtZeroLeNegone, thm := some ``intRelationsLtZeroLeNegone_proven },
  { id := "tharkun-int-relations-le-zero-lt-one", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x <= 0) == (x < 1)"
    source := "Tharkun catalogue int-relations:le-zero-lt-one"
    status := .proven, prop := ``IntRelationsLeZeroLtOne, thm := some ``intRelationsLeZeroLtOne_proven },
  { id := "tharkun-int-relations-gt-zero-ge-one", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x > 0) == (x >= 1)"
    source := "Tharkun catalogue int-relations:gt-zero-ge-one"
    status := .proven, prop := ``IntRelationsGtZeroGeOne, thm := some ``intRelationsGtZeroGeOne_proven },
  { id := "tharkun-int-relations-ge-zero-gt-negone", pyFile := "Objects/longobject.c"
    pyFns := ["long_richcompare"]
    statement := "For exact integers, (x >= 0) == (x > -1)"
    source := "Tharkun catalogue int-relations:ge-zero-gt-negone"
    status := .proven, prop := ``IntRelationsGeZeroGtNegone, thm := some ``intRelationsGeZeroGtNegone_proven },
  { id := "tharkun-bytes-ops-capitalize-idempotent", pyFile := "Objects/bytes_methods.c"
    pyFns := ["_Py_bytes_capitalize"]
    statement := "For all inputs satisfying the exact type and operation premises, b.capitalize().capitalize() == b.capitalize()"
    source := "Tharkun catalogue bytes-ops:capitalize-idempotent"
    status := .proven, prop := ``BytesOpsCapitalizeIdempotent, thm := some ``bytesOpsCapitalizeIdempotent_proven },
  { id := "tharkun-bytes-ops-concat-assoc", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, (b + c) + d == b + (c + d)"
    source := "Tharkun catalogue bytes-ops:concat-assoc"
    status := .proven, prop := ``BytesOpsConcatAssoc, thm := some ``bytesOpsConcatAssoc_proven },
  { id := "tharkun-bytes-ops-concat-empty-left", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, b'' + b == b"
    source := "Tharkun catalogue bytes-ops:concat-empty-left"
    status := .proven, prop := ``BytesOpsConcatEmptyLeft, thm := some ``bytesOpsConcatEmptyLeft_proven },
  { id := "tharkun-bytes-ops-concat-empty-right", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, b + b'' == b"
    source := "Tharkun catalogue bytes-ops:concat-empty-right"
    status := .proven, prop := ``BytesOpsConcatEmptyRight, thm := some ``bytesOpsConcatEmptyRight_proven },
  { id := "tharkun-bytes-ops-concat-length", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b + t) == len(b) + len(t)"
    source := "Tharkun catalogue bytes-ops:concat-length"
    status := .proven, prop := ``BytesOpsConcatLength, thm := some ``bytesOpsConcatLength_proven },
  { id := "tharkun-bytes-ops-encode-decode-roundtrip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_decode_impl", "unicode_encode_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.encode().decode() == s"
    source := "Tharkun catalogue bytes-ops:encode-decode-roundtrip"
    status := .proven, prop := ``BytesOpsEncodeDecodeRoundtrip, thm := some ``bytesOpsEncodeDecodeRoundtrip_proven },
  { id := "tharkun-bytes-ops-endswith-concat", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat", "bytes_endswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (b + t).endswith(t) == True"
    source := "Tharkun catalogue bytes-ops:endswith-concat"
    status := .proven, prop := ``BytesOpsEndswithConcat, thm := some ``bytesOpsEndswithConcat_proven },
  { id := "tharkun-bytes-ops-endswith-empty", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_endswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.endswith(b'') == True"
    source := "Tharkun catalogue bytes-ops:endswith-empty"
    status := .proven, prop := ``BytesOpsEndswithEmpty, thm := some ``bytesOpsEndswithEmpty_proven },
  { id := "tharkun-bytes-ops-eq-symm", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b == t) == (t == b)"
    source := "Tharkun catalogue bytes-ops:eq-symm"
    status := .proven, prop := ``BytesOpsEqSymm, thm := some ``bytesOpsEqSymm_proven },
  { id := "tharkun-bytes-ops-find-bound", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_find_impl", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, b.find(t) <= len(b) - len(t)"
    source := "Tharkun catalogue bytes-ops:find-bound"
    status := .proven, prop := ``BytesOpsFindBound, thm := some ``bytesOpsFindBound_proven },
  { id := "tharkun-bytes-ops-find-missing", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_find_impl", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, b.find(t) == -1"
    source := "Tharkun catalogue bytes-ops:find-missing"
    status := .proven, prop := ``BytesOpsFindMissing, thm := some ``bytesOpsFindMissing_proven },
  { id := "tharkun-bytes-ops-ge-flip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b >= t) == (t <= b)"
    source := "Tharkun catalogue bytes-ops:ge-flip"
    status := .proven, prop := ``BytesOpsGeFlip, thm := some ``bytesOpsGeFlip_proven },
  { id := "tharkun-bytes-ops-gt-flip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b > t) == (t < b)"
    source := "Tharkun catalogue bytes-ops:gt-flip"
    status := .proven, prop := ``BytesOpsGtFlip, thm := some ``bytesOpsGtFlip_proven },
  { id := "tharkun-bytes-ops-hex-length", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_hex_impl", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b.hex()) == 2 * len(b)"
    source := "Tharkun catalogue bytes-ops:hex-length"
    status := .proven, prop := ``BytesOpsHexLength, thm := some ``bytesOpsHexLength_proven },
  { id := "tharkun-bytes-ops-hex-roundtrip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_fromhex_impl", "bytes_hex_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, bytes.fromhex(b.hex()) == b"
    source := "Tharkun catalogue bytes-ops:hex-roundtrip"
    status := .proven, prop := ``BytesOpsHexRoundtrip, thm := some ``bytesOpsHexRoundtrip_proven },
  { id := "tharkun-bytes-ops-le-flip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b <= t) == (t >= b)"
    source := "Tharkun catalogue bytes-ops:le-flip"
    status := .proven, prop := ``BytesOpsLeFlip, thm := some ``bytesOpsLeFlip_proven },
  { id := "tharkun-bytes-ops-lower-idempotent", pyFile := "Objects/bytes_methods.c"
    pyFns := ["_Py_bytes_lower"]
    statement := "For all inputs satisfying the exact type and operation premises, b.lower().lower() == b.lower()"
    source := "Tharkun catalogue bytes-ops:lower-idempotent"
    status := .proven, prop := ``BytesOpsLowerIdempotent, thm := some ``bytesOpsLowerIdempotent_proven },
  { id := "tharkun-bytes-ops-lower-length-preserved", pyFile := "Objects/bytesobject.c"
    pyFns := ["_Py_bytes_lower", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b.lower()) == len(b)"
    source := "Tharkun catalogue bytes-ops:lower-length-preserved"
    status := .proven, prop := ``BytesOpsLowerLengthPreserved, thm := some ``bytesOpsLowerLengthPreserved_proven },
  { id := "tharkun-bytes-ops-lstrip-idempotent", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_lstrip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.lstrip().lstrip() == b.lstrip()"
    source := "Tharkun catalogue bytes-ops:lstrip-idempotent"
    status := .proven, prop := ``BytesOpsLstripIdempotent, thm := some ``bytesOpsLstripIdempotent_proven },
  { id := "tharkun-bytes-ops-lt-flip", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b < t) == (t > b)"
    source := "Tharkun catalogue bytes-ops:lt-flip"
    status := .proven, prop := ``BytesOpsLtFlip, thm := some ``bytesOpsLtFlip_proven },
  { id := "tharkun-bytes-ops-mult-one", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_repeat"]
    statement := "For all inputs satisfying the exact type and operation premises, b * 1 == b"
    source := "Tharkun catalogue bytes-ops:mult-one"
    status := .proven, prop := ``BytesOpsMultOne, thm := some ``bytesOpsMultOne_proven },
  { id := "tharkun-bytes-ops-mult-zero", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_repeat"]
    statement := "For all inputs satisfying the exact type and operation premises, b * 0 == b\"\""
    source := "Tharkun catalogue bytes-ops:mult-zero"
    status := .proven, prop := ``BytesOpsMultZero, thm := some ``bytesOpsMultZero_proven },
  { id := "tharkun-bytes-ops-ne-symm", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (b != t) == (t != b)"
    source := "Tharkun catalogue bytes-ops:ne-symm"
    status := .proven, prop := ``BytesOpsNeSymm, thm := some ``bytesOpsNeSymm_proven },
  { id := "tharkun-bytes-ops-not-eq", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_richcompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (not (b == t)) == (b != t)"
    source := "Tharkun catalogue bytes-ops:not-eq"
    status := .proven, prop := ``BytesOpsNotEq, thm := some ``bytesOpsNotEq_proven },
  { id := "tharkun-bytes-ops-removeprefix-empty", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_removeprefix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.removeprefix(b'') == b"
    source := "Tharkun catalogue bytes-ops:removeprefix-empty"
    status := .proven, prop := ``BytesOpsRemoveprefixEmpty, thm := some ``bytesOpsRemoveprefixEmpty_proven },
  { id := "tharkun-bytes-ops-removeprefix-self", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_removeprefix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.removeprefix(b) == b''"
    source := "Tharkun catalogue bytes-ops:removeprefix-self"
    status := .proven, prop := ``BytesOpsRemoveprefixSelf, thm := some ``bytesOpsRemoveprefixSelf_proven },
  { id := "tharkun-bytes-ops-removesuffix-empty", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_removesuffix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.removesuffix(b'') == b"
    source := "Tharkun catalogue bytes-ops:removesuffix-empty"
    status := .proven, prop := ``BytesOpsRemovesuffixEmpty, thm := some ``bytesOpsRemovesuffixEmpty_proven },
  { id := "tharkun-bytes-ops-removesuffix-self", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_removesuffix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.removesuffix(b) == b''"
    source := "Tharkun catalogue bytes-ops:removesuffix-self"
    status := .proven, prop := ``BytesOpsRemovesuffixSelf, thm := some ``bytesOpsRemovesuffixSelf_proven },
  { id := "tharkun-bytes-ops-repeat-length", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_repeat", "builtin_len", "builtin_max", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b * n) == len(b) * max(n, 0)"
    source := "Tharkun catalogue bytes-ops:repeat-length"
    status := .proven, prop := ``BytesOpsRepeatLength, thm := some ``bytesOpsRepeatLength_proven },
  { id := "tharkun-bytes-ops-replace-self", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_replace_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.replace(t, t) == b"
    source := "Tharkun catalogue bytes-ops:replace-self"
    status := .proven, prop := ``BytesOpsReplaceSelf, thm := some ``bytesOpsReplaceSelf_proven },
  { id := "tharkun-bytes-ops-rstrip-idempotent", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_rstrip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.rstrip().rstrip() == b.rstrip()"
    source := "Tharkun catalogue bytes-ops:rstrip-idempotent"
    status := .proven, prop := ``BytesOpsRstripIdempotent, thm := some ``bytesOpsRstripIdempotent_proven },
  { id := "tharkun-bytes-ops-startswith-concat", pyFile := "Objects/bytesobject.c"
    pyFns := ["_PyBytes_Concat", "bytes_startswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (b + t).startswith(b) == True"
    source := "Tharkun catalogue bytes-ops:startswith-concat"
    status := .proven, prop := ``BytesOpsStartswithConcat, thm := some ``bytesOpsStartswithConcat_proven },
  { id := "tharkun-bytes-ops-startswith-empty", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_startswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.startswith(b'') == True"
    source := "Tharkun catalogue bytes-ops:startswith-empty"
    status := .proven, prop := ``BytesOpsStartswithEmpty, thm := some ``bytesOpsStartswithEmpty_proven },
  { id := "tharkun-bytes-ops-strip-chars-idempotent", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.strip(c).strip(c) == b.strip(c)"
    source := "Tharkun catalogue bytes-ops:strip-chars-idempotent"
    status := .proven, prop := ``BytesOpsStripCharsIdempotent, thm := some ``bytesOpsStripCharsIdempotent_proven },
  { id := "tharkun-bytes-ops-strip-idempotent", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.strip().strip() == b.strip()"
    source := "Tharkun catalogue bytes-ops:strip-idempotent"
    status := .proven, prop := ``BytesOpsStripIdempotent, thm := some ``bytesOpsStripIdempotent_proven },
  { id := "tharkun-bytes-ops-strip-length-bound", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_strip_impl", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b.strip()) <= len(b)"
    source := "Tharkun catalogue bytes-ops:strip-length-bound"
    status := .proven, prop := ``BytesOpsStripLengthBound, thm := some ``bytesOpsStripLengthBound_proven },
  { id := "tharkun-bytes-ops-strip-split", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_lstrip_impl", "bytes_rstrip_impl", "bytes_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.strip() == b.lstrip().rstrip()"
    source := "Tharkun catalogue bytes-ops:strip-split"
    status := .proven, prop := ``BytesOpsStripSplit, thm := some ``bytesOpsStripSplit_proven },
  { id := "tharkun-bytes-ops-swapcase-involution", pyFile := "Objects/bytes_methods.c"
    pyFns := ["_Py_bytes_swapcase"]
    statement := "For all inputs satisfying the exact type and operation premises, b.swapcase().swapcase() == b"
    source := "Tharkun catalogue bytes-ops:swapcase-involution"
    status := .proven, prop := ``BytesOpsSwapcaseInvolution, thm := some ``bytesOpsSwapcaseInvolution_proven },
  { id := "tharkun-bytes-ops-title-idempotent", pyFile := "Objects/bytes_methods.c"
    pyFns := ["_Py_bytes_title"]
    statement := "For all inputs satisfying the exact type and operation premises, b.title().title() == b.title()"
    source := "Tharkun catalogue bytes-ops:title-idempotent"
    status := .proven, prop := ``BytesOpsTitleIdempotent, thm := some ``bytesOpsTitleIdempotent_proven },
  { id := "tharkun-bytes-ops-upper-idempotent", pyFile := "Objects/bytes_methods.c"
    pyFns := ["_Py_bytes_upper"]
    statement := "For all inputs satisfying the exact type and operation premises, b.upper().upper() == b.upper()"
    source := "Tharkun catalogue bytes-ops:upper-idempotent"
    status := .proven, prop := ``BytesOpsUpperIdempotent, thm := some ``bytesOpsUpperIdempotent_proven },
  { id := "tharkun-bytes-ops-upper-length-preserved", pyFile := "Objects/bytesobject.c"
    pyFns := ["_Py_bytes_upper", "builtin_len", "bytes_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(b.upper()) == len(b)"
    source := "Tharkun catalogue bytes-ops:upper-length-preserved"
    status := .proven, prop := ``BytesOpsUpperLengthPreserved, thm := some ``bytesOpsUpperLengthPreserved_proven },
  { id := "tharkun-collections-deque-append-length-lower", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_append_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) >= len(dq_pre)"
    source := "Tharkun catalogue collections:deque-append-length-lower"
    status := .proven, prop := ``CollectionsDequeAppendLengthLower, thm := some ``collectionsDequeAppendLengthLower_proven },
  { id := "tharkun-collections-deque-append-length-upper", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_append_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) <= len(dq_pre) + 1"
    source := "Tharkun catalogue collections:deque-append-length-upper"
    status := .proven, prop := ``CollectionsDequeAppendLengthUpper, thm := some ``collectionsDequeAppendLengthUpper_proven },
  { id := "tharkun-collections-deque-append-right-end", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_append_impl", "deque_get_maxlen", "deque_item"]
    statement := "For all inputs satisfying the exact type and operation premises, dq.maxlen != 0 and dq[-1] is x"
    source := "Tharkun catalogue collections:deque-append-right-end"
    status := .proven, prop := ``CollectionsDequeAppendRightEnd, thm := some ``collectionsDequeAppendRightEnd_proven },
  { id := "tharkun-collections-deque-appendleft-left-end", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_appendleft_impl", "deque_item"]
    statement := "For all inputs satisfying the exact type and operation premises, dq.maxlen != 0 and dq[0] is x"
    source := "Tharkun catalogue collections:deque-appendleft-left-end"
    status := .proven, prop := ``CollectionsDequeAppendleftLeftEnd, thm := some ``collectionsDequeAppendleftLeftEnd_proven },
  { id := "tharkun-collections-deque-appendleft-length-lower", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_appendleft_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) >= len(dq_pre)"
    source := "Tharkun catalogue collections:deque-appendleft-length-lower"
    status := .proven, prop := ``CollectionsDequeAppendleftLengthLower, thm := some ``collectionsDequeAppendleftLengthLower_proven },
  { id := "tharkun-collections-deque-appendleft-length-upper", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_appendleft_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) <= len(dq_pre) + 1"
    source := "Tharkun catalogue collections:deque-appendleft-length-upper"
    status := .proven, prop := ``CollectionsDequeAppendleftLengthUpper, thm := some ``collectionsDequeAppendleftLengthUpper_proven },
  { id := "tharkun-collections-deque-pop-length", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_pop_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) == len(dq_pre) - 1"
    source := "Tharkun catalogue collections:deque-pop-length"
    status := .proven, prop := ``CollectionsDequePopLength, thm := some ``collectionsDequePopLength_proven },
  { id := "tharkun-collections-deque-pop-new-right", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_pop_impl", "deque_item"]
    statement := "For all inputs satisfying the exact type and operation premises, dq[-1] is dq_pre[-2]"
    source := "Tharkun catalogue collections:deque-pop-new-right"
    status := .proven, prop := ``CollectionsDequePopNewRight, thm := some ``collectionsDequePopNewRight_proven },
  { id := "tharkun-collections-deque-popleft-length", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_popleft_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) == len(dq_pre) - 1"
    source := "Tharkun catalogue collections:deque-popleft-length"
    status := .proven, prop := ``CollectionsDequePopleftLength, thm := some ``collectionsDequePopleftLength_proven },
  { id := "tharkun-collections-deque-popleft-new-left", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_popleft_impl", "deque_item"]
    statement := "For all inputs satisfying the exact type and operation premises, dq[0] is dq_pre[1]"
    source := "Tharkun catalogue collections:deque-popleft-new-left"
    status := .proven, prop := ``CollectionsDequePopleftNewLeft, thm := some ``collectionsDequePopleftNewLeft_proven },
  { id := "tharkun-contract-builtins-builtins-len-nonneg-bytes", pyFile := "Python/bltinmodule.c"
    pyFns := ["bytes_length", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s) >= 0"
    source := "Tharkun catalogue contract-builtins-builtins:len-nonneg-bytes"
    status := .proven, prop := ``ContractBuiltinsBuiltinsLenNonnegBytes, thm := some ``contractBuiltinsBuiltinsLenNonnegBytes_proven },
  { id := "tharkun-contract-builtins-builtins-len-nonneg-plain-dict", pyFile := "Python/bltinmodule.c"
    pyFns := ["dict_length", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(d) >= 0"
    source := "Tharkun catalogue contract-builtins-builtins:len-nonneg-plain-dict"
    status := .proven, prop := ``ContractBuiltinsBuiltinsLenNonnegPlainDict, thm := some ``contractBuiltinsBuiltinsLenNonnegPlainDict_proven },
  { id := "tharkun-contract-builtins-builtins-len-nonneg-set", pyFile := "Python/bltinmodule.c"
    pyFns := ["set_len", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s) >= 0"
    source := "Tharkun catalogue contract-builtins-builtins:len-nonneg-set"
    status := .proven, prop := ``ContractBuiltinsBuiltinsLenNonnegSet, thm := some ``contractBuiltinsBuiltinsLenNonnegSet_proven },
  { id := "tharkun-contract-builtins-builtins-len-nonneg-str", pyFile := "Python/bltinmodule.c"
    pyFns := ["unicode_length", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s) >= 0"
    source := "Tharkun catalogue contract-builtins-builtins:len-nonneg-str"
    status := .proven, prop := ``ContractBuiltinsBuiltinsLenNonnegStr, thm := some ``contractBuiltinsBuiltinsLenNonnegStr_proven },
  { id := "tharkun-contract-builtins-builtins-min-at-most-max", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_len", "builtin_max", "builtin_min"]
    statement := "For all inputs satisfying the exact type and operation premises, min(xs) <= max(xs)"
    source := "Tharkun catalogue contract-builtins-builtins:min-at-most-max"
    status := .proven, prop := ``ContractBuiltinsBuiltinsMinAtMostMax, thm := some ``contractBuiltinsBuiltinsMinAtMostMax_proven },
  { id := "tharkun-contract-builtins-builtins-round-int-identity", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_round_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, round(n) == n"
    source := "Tharkun catalogue contract-builtins-builtins:round-int-identity"
    status := .proven, prop := ``ContractBuiltinsBuiltinsRoundIntIdentity, thm := some ``contractBuiltinsBuiltinsRoundIntIdentity_proven },
  { id := "tharkun-contract-builtins-math-comb-self", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_comb_impl", "perm_comb_small", "perm_comb"]
    statement := "For all inputs satisfying the exact type and operation premises, math.comb(n, n) == 1"
    source := "Tharkun catalogue contract-builtins-math:comb-self"
    status := .proven, prop := ``ContractBuiltinsMathCombSelf, thm := some ``contractBuiltinsMathCombSelf_proven },
  { id := "tharkun-contract-builtins-math-comb-zero-k", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_comb_impl", "perm_comb_small", "perm_comb"]
    statement := "For all inputs satisfying the exact type and operation premises, math.comb(n, 0) == 1"
    source := "Tharkun catalogue contract-builtins-math:comb-zero-k"
    status := .proven, prop := ``ContractBuiltinsMathCombZeroK, thm := some ``contractBuiltinsMathCombZeroK_proven },
  { id := "tharkun-contract-builtins-math-gcd-nonneg", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_gcd_impl", "_PyLong_GCD"]
    statement := "For all inputs satisfying the exact type and operation premises, math.gcd(a, b) >= 0"
    source := "Tharkun catalogue contract-builtins-math:gcd-nonneg"
    status := .proven, prop := ``ContractBuiltinsMathGcdNonneg, thm := some ``contractBuiltinsMathGcdNonneg_proven },
  { id := "tharkun-contract-builtins-math-gcd-symmetric", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_gcd_impl", "_PyLong_GCD"]
    statement := "For all inputs satisfying the exact type and operation premises, math.gcd(a, b) == math.gcd(b, a)"
    source := "Tharkun catalogue contract-builtins-math:gcd-symmetric"
    status := .proven, prop := ``ContractBuiltinsMathGcdSymmetric, thm := some ``contractBuiltinsMathGcdSymmetric_proven },
  { id := "tharkun-contract-builtins-math-isfinite-int", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_isfinite_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, math.isfinite(n) == True"
    source := "Tharkun catalogue contract-builtins-math:isfinite-int"
    status := .proven, prop := ``ContractBuiltinsMathIsfiniteInt, thm := some ``contractBuiltinsMathIsfiniteInt_proven },
  { id := "tharkun-contract-builtins-math-isinf-int", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_isinf_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, math.isinf(n) == False"
    source := "Tharkun catalogue contract-builtins-math:isinf-int"
    status := .proven, prop := ``ContractBuiltinsMathIsinfInt, thm := some ``contractBuiltinsMathIsinfInt_proven },
  { id := "tharkun-contract-builtins-math-isnan-int", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_isnan_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, math.isnan(n) == False"
    source := "Tharkun catalogue contract-builtins-math:isnan-int"
    status := .proven, prop := ``ContractBuiltinsMathIsnanInt, thm := some ``contractBuiltinsMathIsnanInt_proven },
  { id := "tharkun-contract-builtins-math-isqrt-nonneg", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_isqrt", "_approximate_isqrt"]
    statement := "For all inputs satisfying the exact type and operation premises, math.isqrt(n) >= 0"
    source := "Tharkun catalogue contract-builtins-math:isqrt-nonneg"
    status := .proven, prop := ``ContractBuiltinsMathIsqrtNonneg, thm := some ``contractBuiltinsMathIsqrtNonneg_proven },
  { id := "tharkun-contract-builtins-math-isqrt-square-lower", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_isqrt", "_approximate_isqrt"]
    statement := "For all inputs satisfying the exact type and operation premises, math.isqrt(n) ** 2 <= n"
    source := "Tharkun catalogue contract-builtins-math:isqrt-square-lower"
    status := .proven, prop := ``ContractBuiltinsMathIsqrtSquareLower, thm := some ``contractBuiltinsMathIsqrtSquareLower_proven },
  { id := "tharkun-contract-builtins-math-isqrt-square-upper", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_isqrt", "_approximate_isqrt"]
    statement := "For all inputs satisfying the exact type and operation premises, n < (math.isqrt(n) + 1) ** 2"
    source := "Tharkun catalogue contract-builtins-math:isqrt-square-upper"
    status := .proven, prop := ``ContractBuiltinsMathIsqrtSquareUpper, thm := some ``contractBuiltinsMathIsqrtSquareUpper_proven },
  { id := "tharkun-contract-builtins-math-lcm-nonneg", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_lcm_impl", "long_lcm"]
    statement := "For all inputs satisfying the exact type and operation premises, math.lcm(a, b) >= 0"
    source := "Tharkun catalogue contract-builtins-math:lcm-nonneg"
    status := .proven, prop := ``ContractBuiltinsMathLcmNonneg, thm := some ``contractBuiltinsMathLcmNonneg_proven },
  { id := "tharkun-contract-builtins-math-lcm-zero", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_lcm_impl", "long_lcm"]
    statement := "For all inputs satisfying the exact type and operation premises, math.lcm(a, 0) == 0"
    source := "Tharkun catalogue contract-builtins-math:lcm-zero"
    status := .proven, prop := ``ContractBuiltinsMathLcmZero, thm := some ``contractBuiltinsMathLcmZero_proven },
  { id := "tharkun-contract-builtins-math-perm-one-k", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_perm_impl", "perm_comb_small", "perm_comb"]
    statement := "For all inputs satisfying the exact type and operation premises, math.perm(n, 1) == n"
    source := "Tharkun catalogue contract-builtins-math:perm-one-k"
    status := .proven, prop := ``ContractBuiltinsMathPermOneK, thm := some ``contractBuiltinsMathPermOneK_proven },
  { id := "tharkun-contract-builtins-math-perm-zero-k", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math_integer_perm_impl", "perm_comb_small", "perm_comb"]
    statement := "For all inputs satisfying the exact type and operation premises, math.perm(n, 0) == 1"
    source := "Tharkun catalogue contract-builtins-math:perm-zero-k"
    status := .proven, prop := ``ContractBuiltinsMathPermZeroK, thm := some ``contractBuiltinsMathPermZeroK_proven },
  { id := "tharkun-contract-builtins-math-trunc-int", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_trunc"]
    statement := "For all inputs satisfying the exact type and operation premises, math.trunc(n) == n"
    source := "Tharkun catalogue contract-builtins-math:trunc-int"
    status := .proven, prop := ``ContractBuiltinsMathTruncInt, thm := some ``contractBuiltinsMathTruncInt_proven },
  { id := "tharkun-contract-builtins-missing-bin-length-at-least-three", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_bin", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(bin(n)) >= 3"
    source := "Tharkun catalogue contract-builtins-missing:bin-length-at-least-three"
    status := .proven, prop := ``ContractBuiltinsMissingBinLengthAtLeastThree, thm := some ``contractBuiltinsMissingBinLengthAtLeastThree_proven },
  { id := "tharkun-contract-builtins-missing-bool-is-nonzero", pyFile := "Objects/longobject.c"
    pyFns := ["long_bool"]
    statement := "For all inputs satisfying the exact type and operation premises, bool(n) == (n != 0)"
    source := "Tharkun catalogue contract-builtins-missing:bool-is-nonzero"
    status := .proven, prop := ``ContractBuiltinsMissingBoolIsNonzero, thm := some ``contractBuiltinsMissingBoolIsNonzero_proven },
  { id := "tharkun-contract-builtins-missing-chr-length-one", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_chr", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(chr(n)) == 1"
    source := "Tharkun catalogue contract-builtins-missing:chr-length-one"
    status := .proven, prop := ``ContractBuiltinsMissingChrLengthOne, thm := some ``contractBuiltinsMissingChrLengthOne_proven },
  { id := "tharkun-contract-builtins-missing-ord-of-chr-is-the-codepoint", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_chr", "builtin_ord"]
    statement := "For all inputs satisfying the exact type and operation premises, ord(chr(n)) == n"
    source := "Tharkun catalogue contract-builtins-missing:ord-of-chr-is-the-codepoint"
    status := .proven, prop := ``ContractBuiltinsMissingOrdOfChrIsTheCodepoint, thm := some ``contractBuiltinsMissingOrdOfChrIsTheCodepoint_proven },
  { id := "tharkun-contract-builtins-numbers-bit-count-abs", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.bit_count(n) == int.bit_count(-n)"
    source := "Tharkun catalogue contract-builtins-numbers:bit-count-abs"
    status := .proven, prop := ``ContractBuiltinsNumbersBitCountAbs, thm := some ``contractBuiltinsNumbersBitCountAbs_proven },
  { id := "tharkun-contract-builtins-numbers-bit-count-at-most-bit-length", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_count_impl", "int_bit_length_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.bit_count(n) <= int.bit_length(n)"
    source := "Tharkun catalogue contract-builtins-numbers:bit-count-at-most-bit-length"
    status := .proven, prop := ``ContractBuiltinsNumbersBitCountAtMostBitLength, thm := some ``contractBuiltinsNumbersBitCountAtMostBitLength_proven },
  { id := "tharkun-contract-builtins-numbers-bit-count-nonneg", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.bit_count(n) >= 0"
    source := "Tharkun catalogue contract-builtins-numbers:bit-count-nonneg"
    status := .proven, prop := ``ContractBuiltinsNumbersBitCountNonneg, thm := some ``contractBuiltinsNumbersBitCountNonneg_proven },
  { id := "tharkun-contract-builtins-numbers-bit-count-zero-iff-zero", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (int.bit_count(n) == 0) == (n == 0)"
    source := "Tharkun catalogue contract-builtins-numbers:bit-count-zero-iff-zero"
    status := .proven, prop := ``ContractBuiltinsNumbersBitCountZeroIffZero, thm := some ``contractBuiltinsNumbersBitCountZeroIffZero_proven },
  { id := "tharkun-contract-builtins-numbers-bit-length-abs", pyFile := "Objects/longobject.c"
    pyFns := ["builtin_abs", "int_bit_length_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.bit_length(n) == int.bit_length(abs(n))"
    source := "Tharkun catalogue contract-builtins-numbers:bit-length-abs"
    status := .proven, prop := ``ContractBuiltinsNumbersBitLengthAbs, thm := some ``contractBuiltinsNumbersBitLengthAbs_proven },
  { id := "tharkun-contract-builtins-numbers-bit-length-nonneg", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_length_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.bit_length(n) >= 0"
    source := "Tharkun catalogue contract-builtins-numbers:bit-length-nonneg"
    status := .proven, prop := ``ContractBuiltinsNumbersBitLengthNonneg, thm := some ``contractBuiltinsNumbersBitLengthNonneg_proven },
  { id := "tharkun-contract-builtins-numbers-bit-length-upper", pyFile := "Objects/longobject.c"
    pyFns := ["builtin_abs", "int_bit_length_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, abs(n) < 2 ** int.bit_length(n)"
    source := "Tharkun catalogue contract-builtins-numbers:bit-length-upper"
    status := .proven, prop := ``ContractBuiltinsNumbersBitLengthUpper, thm := some ``contractBuiltinsNumbersBitLengthUpper_proven },
  { id := "tharkun-contract-builtins-numbers-bit-length-zero-iff-zero", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_length_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (int.bit_length(n) == 0) == (n == 0)"
    source := "Tharkun catalogue contract-builtins-numbers:bit-length-zero-iff-zero"
    status := .proven, prop := ``ContractBuiltinsNumbersBitLengthZeroIffZero, thm := some ``contractBuiltinsNumbersBitLengthZeroIffZero_proven },
  { id := "tharkun-contract-builtins-numbers-int-conjugate-identity", pyFile := "Objects/longobject.c"
    pyFns := ["long_long_meth"]
    statement := "For all inputs satisfying the exact type and operation premises, int.conjugate(n) == n"
    source := "Tharkun catalogue contract-builtins-numbers:int-conjugate-identity"
    status := .proven, prop := ``ContractBuiltinsNumbersIntConjugateIdentity, thm := some ``contractBuiltinsNumbersIntConjugateIdentity_proven },
  { id := "tharkun-contract-builtins-numbers-int-floordiv-is-the-operator", pyFile := "Objects/longobject.c"
    pyFns := ["long_div"]
    statement := "For all inputs satisfying the exact type and operation premises, int.__floordiv__(a, b) == a // b"
    source := "Tharkun catalogue contract-builtins-numbers:int-floordiv-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsNumbersIntFloordivIsTheOperator, thm := some ``contractBuiltinsNumbersIntFloordivIsTheOperator_proven },
  { id := "tharkun-contract-builtins-numbers-int-is-integer-true", pyFile := "Objects/longobject.c"
    pyFns := ["int_is_integer_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, int.is_integer(n) == True"
    source := "Tharkun catalogue contract-builtins-numbers:int-is-integer-true"
    status := .proven, prop := ``ContractBuiltinsNumbersIntIsIntegerTrue, thm := some ``contractBuiltinsNumbersIntIsIntegerTrue_proven },
  { id := "tharkun-contract-builtins-numbers-int-mod-is-the-operator", pyFile := "Objects/longobject.c"
    pyFns := ["long_mod"]
    statement := "For all inputs satisfying the exact type and operation premises, int.__mod__(a, b) == a % b"
    source := "Tharkun catalogue contract-builtins-numbers:int-mod-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsNumbersIntModIsTheOperator, thm := some ``contractBuiltinsNumbersIntModIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-abs-is-the-builtin", pyFile := "Modules/_operator.c"
    pyFns := ["builtin_abs", "_operator_abs"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.abs(n) == abs(n)"
    source := "Tharkun catalogue contract-builtins-operator:abs-is-the-builtin"
    status := .proven, prop := ``ContractBuiltinsOperatorAbsIsTheBuiltin, thm := some ``contractBuiltinsOperatorAbsIsTheBuiltin_proven },
  { id := "tharkun-contract-builtins-operator-add-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_add_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.add(a, b) == a + b"
    source := "Tharkun catalogue contract-builtins-operator:add-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorAddIsTheOperator, thm := some ``contractBuiltinsOperatorAddIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-and_-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_and__impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.and_(a, b) == a & b"
    source := "Tharkun catalogue contract-builtins-operator:and_-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorAndIsTheOperator, thm := some ``contractBuiltinsOperatorAndIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-concat-is-add", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_concat_impl", "PyUnicode_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.concat(s, t) == s + t"
    source := "Tharkun catalogue contract-builtins-operator:concat-is-add"
    status := .proven, prop := ``ContractBuiltinsOperatorConcatIsAdd, thm := some ``contractBuiltinsOperatorConcatIsAdd_proven },
  { id := "tharkun-contract-builtins-operator-floordiv-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_floordiv_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.floordiv(a, b) == a // b"
    source := "Tharkun catalogue contract-builtins-operator:floordiv-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorFloordivIsTheOperator, thm := some ``contractBuiltinsOperatorFloordivIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-index-is-identity", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_index"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.index(n) == n"
    source := "Tharkun catalogue contract-builtins-operator:index-is-identity"
    status := .proven, prop := ``ContractBuiltinsOperatorIndexIsIdentity, thm := some ``contractBuiltinsOperatorIndexIsIdentity_proven },
  { id := "tharkun-contract-builtins-operator-invert-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_invert"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.invert(n) == ~n"
    source := "Tharkun catalogue contract-builtins-operator:invert-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorInvertIsTheOperator, thm := some ``contractBuiltinsOperatorInvertIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-length-hint-is-len", pyFile := "Modules/_operator.c"
    pyFns := ["builtin_len", "_operator_length_hint_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.length_hint(xs) == len(xs)"
    source := "Tharkun catalogue contract-builtins-operator:length-hint-is-len"
    status := .proven, prop := ``ContractBuiltinsOperatorLengthHintIsLen, thm := some ``contractBuiltinsOperatorLengthHintIsLen_proven },
  { id := "tharkun-contract-builtins-operator-mod-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_mod_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.mod(a, b) == a % b"
    source := "Tharkun catalogue contract-builtins-operator:mod-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorModIsTheOperator, thm := some ``contractBuiltinsOperatorModIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-mul-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_mul_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.mul(a, b) == a * b"
    source := "Tharkun catalogue contract-builtins-operator:mul-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorMulIsTheOperator, thm := some ``contractBuiltinsOperatorMulIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-neg-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_neg"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.neg(n) == -n"
    source := "Tharkun catalogue contract-builtins-operator:neg-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorNegIsTheOperator, thm := some ``contractBuiltinsOperatorNegIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-not-is-zero", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_not__impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.not_(n) == (n == 0)"
    source := "Tharkun catalogue contract-builtins-operator:not-is-zero"
    status := .proven, prop := ``ContractBuiltinsOperatorNotIsZero, thm := some ``contractBuiltinsOperatorNotIsZero_proven },
  { id := "tharkun-contract-builtins-operator-or_-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_or__impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.or_(a, b) == a | b"
    source := "Tharkun catalogue contract-builtins-operator:or_-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorOrIsTheOperator, thm := some ``contractBuiltinsOperatorOrIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-sub-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_sub_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.sub(a, b) == a - b"
    source := "Tharkun catalogue contract-builtins-operator:sub-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorSubIsTheOperator, thm := some ``contractBuiltinsOperatorSubIsTheOperator_proven },
  { id := "tharkun-contract-builtins-operator-truth-is-nonzero", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_truth_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.truth(n) == (n != 0)"
    source := "Tharkun catalogue contract-builtins-operator:truth-is-nonzero"
    status := .proven, prop := ``ContractBuiltinsOperatorTruthIsNonzero, thm := some ``contractBuiltinsOperatorTruthIsNonzero_proven },
  { id := "tharkun-contract-builtins-operator-xor-is-the-operator", pyFile := "Modules/_operator.c"
    pyFns := ["_operator_xor_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, operator.xor(a, b) == a ^ b"
    source := "Tharkun catalogue contract-builtins-operator:xor-is-the-operator"
    status := .proven, prop := ``ContractBuiltinsOperatorXorIsTheOperator, thm := some ``contractBuiltinsOperatorXorIsTheOperator_proven },
  { id := "tharkun-contract-builtins-range-count-at-most-length", pyFile := "Objects/rangeobject.c"
    pyFns := ["builtin_len", "range_new", "range_count", "range_length"]
    statement := "For all inputs satisfying the exact type and operation premises, range(a, b, c).count(n) <= len(range(a, b, c))"
    source := "Tharkun catalogue contract-builtins-range:count-at-most-length"
    status := .proven, prop := ``ContractBuiltinsRangeCountAtMostLength, thm := some ``contractBuiltinsRangeCountAtMostLength_proven },
  { id := "tharkun-contract-builtins-range-count-at-most-one", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_new", "range_count"]
    statement := "For all inputs satisfying the exact type and operation premises, range(a, b, c).count(n) <= 1"
    source := "Tharkun catalogue contract-builtins-range:count-at-most-one"
    status := .proven, prop := ``ContractBuiltinsRangeCountAtMostOne, thm := some ``contractBuiltinsRangeCountAtMostOne_proven },
  { id := "tharkun-contract-builtins-range-count-nonneg", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_new", "range_count"]
    statement := "For all inputs satisfying the exact type and operation premises, range(a, b, c).count(n) >= 0"
    source := "Tharkun catalogue contract-builtins-range:count-nonneg"
    status := .proven, prop := ``ContractBuiltinsRangeCountNonneg, thm := some ``contractBuiltinsRangeCountNonneg_proven },
  { id := "tharkun-contract-builtins-range-index-below-length", pyFile := "Objects/rangeobject.c"
    pyFns := ["builtin_len", "range_new", "range_index", "range_length"]
    statement := "For all inputs satisfying the exact type and operation premises, range(a, b, c).index(n) < len(range(a, b, c))"
    source := "Tharkun catalogue contract-builtins-range:index-below-length"
    status := .proven, prop := ``ContractBuiltinsRangeIndexBelowLength, thm := some ``contractBuiltinsRangeIndexBelowLength_proven },
  { id := "tharkun-contract-builtins-range-index-nonneg", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_new", "range_index"]
    statement := "For all inputs satisfying the exact type and operation premises, range(a, b, c).index(n) >= 0"
    source := "Tharkun catalogue contract-builtins-range:index-nonneg"
    status := .proven, prop := ``ContractBuiltinsRangeIndexNonneg, thm := some ``contractBuiltinsRangeIndexNonneg_proven },
  { id := "tharkun-contract-builtins-roundtrip-bin-round-trip", pyFile := "Objects/longobject.c"
    pyFns := ["builtin_bin", "PyLong_FromString", "_PyLong_Format"]
    statement := "For all inputs satisfying the exact type and operation premises, int(bin(n), 2) == n"
    source := "Tharkun catalogue contract-builtins-roundtrip:bin-round-trip"
    status := .proven, prop := ``ContractBuiltinsRoundtripBinRoundTrip, thm := some ``contractBuiltinsRoundtripBinRoundTrip_proven },
  { id := "tharkun-contract-builtins-roundtrip-hex-round-trip", pyFile := "Objects/longobject.c"
    pyFns := ["builtin_hex", "PyLong_FromString", "_PyLong_Format"]
    statement := "For all inputs satisfying the exact type and operation premises, int(hex(n), 16) == n"
    source := "Tharkun catalogue contract-builtins-roundtrip:hex-round-trip"
    status := .proven, prop := ``ContractBuiltinsRoundtripHexRoundTrip, thm := some ``contractBuiltinsRoundtripHexRoundTrip_proven },
  { id := "tharkun-contract-builtins-roundtrip-oct-round-trip", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_FromString", "builtin_oct", "_PyLong_Format"]
    statement := "For all inputs satisfying the exact type and operation premises, int(oct(n), 8) == n"
    source := "Tharkun catalogue contract-builtins-roundtrip:oct-round-trip"
    status := .proven, prop := ``ContractBuiltinsRoundtripOctRoundTrip, thm := some ``contractBuiltinsRoundtripOctRoundTrip_proven },
  { id := "tharkun-contract-containers-collections-deque-rotate-length", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_rotate_impl", "builtin_len", "deque_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(dq) == len(dq_pre)"
    source := "Tharkun catalogue contract-containers-collections:deque-rotate-length"
    status := .proven, prop := ``ContractContainersCollectionsDequeRotateLength, thm := some ``contractContainersCollectionsDequeRotateLength_proven },
  { id := "tharkun-contract-containers-list-copy-element-is-shared", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_subscript", "list_copy_impl", "list_length"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.copy()[i] is xs[i]"
    source := "Tharkun catalogue contract-containers-list:copy-element-is-shared"
    status := .proven, prop := ``ContractContainersListCopyElementIsShared, thm := some ``contractContainersListCopyElementIsShared_proven },
  { id := "tharkun-contract-containers-list-count-nonneg", pyFile := "Objects/listobject.c"
    pyFns := ["list_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.count(x) >= 0"
    source := "Tharkun catalogue contract-containers-list:count-nonneg"
    status := .proven, prop := ``ContractContainersListCountNonneg, thm := some ``contractContainersListCountNonneg_proven },
  { id := "tharkun-contract-containers-list-index-nonneg", pyFile := "Objects/listobject.c"
    pyFns := ["list_contains", "list_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.index(x) >= 0"
    source := "Tharkun catalogue contract-containers-list:index-nonneg"
    status := .proven, prop := ``ContractContainersListIndexNonneg, thm := some ``contractContainersListIndexNonneg_proven },
  { id := "tharkun-contract-containers-tuple-count-nonneg", pyFile := "Objects/tupleobject.c"
    pyFns := ["tuple_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, t.count(x) >= 0"
    source := "Tharkun catalogue contract-containers-tuple:count-nonneg"
    status := .proven, prop := ``ContractContainersTupleCountNonneg, thm := some ``contractContainersTupleCountNonneg_proven },
  { id := "tharkun-contract-containers-tuple-index-below-length", pyFile := "Objects/tupleobject.c"
    pyFns := ["builtin_len", "tuple_index_impl", "tuple_length"]
    statement := "For all inputs satisfying the exact type and operation premises, t.index(x) < len(t)"
    source := "Tharkun catalogue contract-containers-tuple:index-below-length"
    status := .proven, prop := ``ContractContainersTupleIndexBelowLength, thm := some ``contractContainersTupleIndexBelowLength_proven },
  { id := "tharkun-contract-containers-tuple-index-nonneg", pyFile := "Objects/tupleobject.c"
    pyFns := ["tuple_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, t.index(x) >= 0"
    source := "Tharkun catalogue contract-containers-tuple:index-nonneg"
    status := .proven, prop := ``ContractContainersTupleIndexNonneg, thm := some ``contractContainersTupleIndexNonneg_proven },
  { id := "tharkun-contract-itertools-more-repeat-length-str", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["repeat_new", "builtin_len", "list_extend_fast", "builtin_max", "repeat_len", "repeat_next"]
    statement := "For all inputs satisfying the exact type and operation premises, len(list(itertools.repeat(x, n))) == max(0, n)"
    source := "Tharkun catalogue contract-itertools-more:repeat-length-str"
    status := .proven, prop := ``ContractItertoolsMoreRepeatLengthStr, thm := some ``contractItertoolsMoreRepeatLengthStr_proven },
  { id := "tharkun-contract-strings-bytes-bytes-getitem-int-lower", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_subscript", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, b[k] >= 0"
    source := "Tharkun catalogue contract-strings-bytes:bytes-getitem-int-lower"
    status := .proven, prop := ``ContractStringsBytesBytesGetitemIntLower, thm := some ``contractStringsBytesBytesGetitemIntLower_proven },
  { id := "tharkun-contract-strings-bytes-bytes-getitem-int-upper", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_subscript", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, b[k] <= 255"
    source := "Tharkun catalogue contract-strings-bytes:bytes-getitem-int-upper"
    status := .proven, prop := ``ContractStringsBytesBytesGetitemIntUpper, thm := some ``contractStringsBytesBytesGetitemIntUpper_proven },
  { id := "tharkun-contract-strings-bytes-bytes-index-lower", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, b.index(sub) >= 0"
    source := "Tharkun catalogue contract-strings-bytes:bytes-index-lower"
    status := .proven, prop := ``ContractStringsBytesBytesIndexLower, thm := some ``contractStringsBytesBytesIndexLower_proven },
  { id := "tharkun-contract-strings-bytes-bytes-index-upper", pyFile := "Objects/bytesobject.c"
    pyFns := ["bytes_index_impl", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, b.index(sub) <= len(b) - len(sub)"
    source := "Tharkun catalogue contract-strings-bytes:bytes-index-upper"
    status := .proven, prop := ``ContractStringsBytesBytesIndexUpper, thm := some ``contractStringsBytesBytesIndexUpper_proven },
  { id := "tharkun-contract-strings-str-join-length-lower", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_join"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sep.join(xs)) >= len(sep) * (len(xs) - 1)"
    source := "Tharkun catalogue contract-strings-str:join-length-lower"
    status := .proven, prop := ``ContractStringsStrJoinLengthLower, thm := some ``contractStringsStrJoinLengthLower_proven },
  { id := "tharkun-contract-strings-str-str-index-lower", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.index(sub) >= 0"
    source := "Tharkun catalogue contract-strings-str:str-index-lower"
    status := .proven, prop := ``ContractStringsStrStrIndexLower, thm := some ``contractStringsStrStrIndexLower_proven },
  { id := "tharkun-contract-strings-str-str-index-upper", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.index(sub) <= len(s) - len(sub)"
    source := "Tharkun catalogue contract-strings-str:str-index-upper"
    status := .proven, prop := ``ContractStringsStrStrIndexUpper, thm := some ``contractStringsStrStrIndexUpper_proven },
  { id := "tharkun-dict-effects-or-length-bound", pyFile := "Objects/dictobject.c"
    pyFns := ["_PyDict_Or", "dict_update_arg", "dict_dict_merge", "builtin_len", "dict_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(d | e) <= len(d) + len(e)"
    source := "Tharkun catalogue dict-effects:or-length-bound"
    status := .proven, prop := ``DictEffectsOrLengthBound, thm := some ``dictEffectsOrLengthBound_proven },
  { id := "tharkun-dict-dict-copy-length", pyFile := "Objects/dictobject.c"
    pyFns := ["dict_copy_impl", "builtin_len", "dict_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(d.copy()) == len(d)"
    source := "Tharkun catalogue dict:dict-copy-length"
    status := .proven, prop := ``DictDictCopyLength, thm := some ``dictDictCopyLength_proven },
  { id := "tharkun-list-effects-double-reverse", pyFile := "Objects/listobject.c"
    pyFns := ["list___reversed___impl", "listreviter_next", "list_extend_fast", "reversed_new_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, list(reversed(list(reversed(xs)))) == xs"
    source := "Tharkun catalogue list-effects:double-reverse"
    status := .proven, prop := ``ListEffectsDoubleReverse, thm := some ``listEffectsDoubleReverse_proven },
  { id := "tharkun-list-effects-sorted-idempotent-int", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, sorted(sorted(xs)) == sorted(xs)"
    source := "Tharkun catalogue list-effects:sorted-idempotent-int"
    status := .proven, prop := ``ListEffectsSortedIdempotentInt, thm := some ``listEffectsSortedIdempotentInt_proven },
  { id := "tharkun-list-effects-sorted-idempotent-str", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, sorted(sorted(xs)) == sorted(xs)"
    source := "Tharkun catalogue list-effects:sorted-idempotent-str"
    status := .proven, prop := ``ListEffectsSortedIdempotentStr, thm := some ``listEffectsSortedIdempotentStr_proven },
  { id := "tharkun-list-effects-sorted-of-reversed-int", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "reversed_new_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, sorted(xs) == sorted(reversed(xs))"
    source := "Tharkun catalogue list-effects:sorted-of-reversed-int"
    status := .proven, prop := ``ListEffectsSortedOfReversedInt, thm := some ``listEffectsSortedOfReversedInt_proven },
  { id := "tharkun-list-effects-sorted-of-reversed-str", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "reversed_new_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, sorted(xs) == sorted(reversed(xs))"
    source := "Tharkun catalogue list-effects:sorted-of-reversed-str"
    status := .proven, prop := ``ListEffectsSortedOfReversedStr, thm := some ``listEffectsSortedOfReversedStr_proven },
  { id := "tharkun-list-list-repeat-length-negative", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_repeat", "list_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(xs * n) == 0"
    source := "Tharkun catalogue list:list-repeat-length-negative"
    status := .proven, prop := ``ListListRepeatLengthNegative, thm := some ``listListRepeatLengthNegative_proven },
  { id := "tharkun-list-list-repeat-length-nonneg", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_repeat", "list_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(xs * n) == len(xs) * n"
    source := "Tharkun catalogue list:list-repeat-length-nonneg"
    status := .proven, prop := ``ListListRepeatLengthNonneg, thm := some ``listListRepeatLengthNonneg_proven },
  { id := "tharkun-seq-terms-count-bound-int", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.count(x) <= len(xs)"
    source := "Tharkun catalogue seq-terms:count-bound-int"
    status := .proven, prop := ``SeqTermsCountBoundInt, thm := some ``seqTermsCountBoundInt_proven },
  { id := "tharkun-seq-terms-count-bound-str", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_count_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.count(x) <= len(xs)"
    source := "Tharkun catalogue seq-terms:count-bound-str"
    status := .proven, prop := ``SeqTermsCountBoundStr, thm := some ``seqTermsCountBoundStr_proven },
  { id := "tharkun-seq-terms-dict-copy-eq", pyFile := "Objects/dictobject.c"
    pyFns := ["dict_copy_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, d.copy() == d"
    source := "Tharkun catalogue seq-terms:dict-copy-eq"
    status := .proven, prop := ``SeqTermsDictCopyEq, thm := some ``seqTermsDictCopyEq_proven },
  { id := "tharkun-seq-terms-dict-copy-get", pyFile := "Objects/dictobject.c"
    pyFns := ["dict_copy_impl", "dict_get_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, d.copy().get(k) == d.get(k)"
    source := "Tharkun catalogue seq-terms:dict-copy-get"
    status := .proven, prop := ``SeqTermsDictCopyGet, thm := some ``seqTermsDictCopyGet_proven },
  { id := "tharkun-seq-terms-dict-len-nonneg", pyFile := "Objects/dictobject.c"
    pyFns := ["dict_length", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(d) >= 0"
    source := "Tharkun catalogue seq-terms:dict-len-nonneg"
    status := .proven, prop := ``SeqTermsDictLenNonneg, thm := some ``seqTermsDictLenNonneg_proven },
  { id := "tharkun-seq-terms-index-bound-int", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_contains", "list_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.index(x) < len(xs)"
    source := "Tharkun catalogue seq-terms:index-bound-int"
    status := .proven, prop := ``SeqTermsIndexBoundInt, thm := some ``seqTermsIndexBoundInt_proven },
  { id := "tharkun-seq-terms-index-bound-str", pyFile := "Objects/listobject.c"
    pyFns := ["builtin_len", "list_contains", "list_index_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, xs.index(x) < len(xs)"
    source := "Tharkun catalogue seq-terms:index-bound-str"
    status := .proven, prop := ``SeqTermsIndexBoundStr, thm := some ``seqTermsIndexBoundStr_proven },
  { id := "tharkun-seq-terms-sorted-length-int", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sorted(xs)) == len(xs)"
    source := "Tharkun catalogue seq-terms:sorted-length-int"
    status := .proven, prop := ``SeqTermsSortedLengthInt, thm := some ``seqTermsSortedLengthInt_proven },
  { id := "tharkun-seq-terms-sorted-length-str", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sorted(xs)) == len(xs)"
    source := "Tharkun catalogue seq-terms:sorted-length-str"
    status := .proven, prop := ``SeqTermsSortedLengthStr, thm := some ``seqTermsSortedLengthStr_proven },
  { id := "tharkun-seq-terms-tuple-sorted-length-int", pyFile := "Objects/tupleobject.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "builtin_len", "tuple_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sorted(t)) == len(t)"
    source := "Tharkun catalogue seq-terms:tuple-sorted-length-int"
    status := .proven, prop := ``SeqTermsTupleSortedLengthInt, thm := some ``seqTermsTupleSortedLengthInt_proven },
  { id := "tharkun-seq-terms-tuple-sorted-length-str", pyFile := "Objects/tupleobject.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "builtin_len", "tuple_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sorted(t)) == len(t)"
    source := "Tharkun catalogue seq-terms:tuple-sorted-length-str"
    status := .proven, prop := ``SeqTermsTupleSortedLengthStr, thm := some ``seqTermsTupleSortedLengthStr_proven },
  { id := "tharkun-seqs-sorted-length", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "list_extend_fast", "list_sort_impl", "builtin_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sorted(xs)) == len(xs)"
    source := "Tharkun catalogue seqs:sorted-length"
    status := .proven, prop := ``SeqsSortedLength, thm := some ``seqsSortedLength_proven },
  { id := "tharkun-set-set-copy-length", pyFile := "Objects/setobject.c"
    pyFns := ["builtin_len", "set_copy_impl", "set_len"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s.copy()) == len(s)"
    source := "Tharkun catalogue set:set-copy-length"
    status := .proven, prop := ``SetSetCopyLength, thm := some ``setSetCopyLength_proven },
  { id := "tharkun-str-ops-casefold-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_casefold_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.casefold().casefold() == s.casefold()"
    source := "Tharkun catalogue str-ops:casefold-idempotent"
    status := .proven, prop := ``StrOpsCasefoldIdempotent, thm := some ``strOpsCasefoldIdempotent_proven },
  { id := "tharkun-str-ops-concat-assoc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, (s + t) + u == s + (t + u)"
    source := "Tharkun catalogue str-ops:concat-assoc"
    status := .proven, prop := ``StrOpsConcatAssoc, thm := some ``strOpsConcatAssoc_proven },
  { id := "tharkun-str-ops-concat-empty-left", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, '' + s == s"
    source := "Tharkun catalogue str-ops:concat-empty-left"
    status := .proven, prop := ``StrOpsConcatEmptyLeft, thm := some ``strOpsConcatEmptyLeft_proven },
  { id := "tharkun-str-ops-concat-empty-right", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat"]
    statement := "For all inputs satisfying the exact type and operation premises, s + '' == s"
    source := "Tharkun catalogue str-ops:concat-empty-right"
    status := .proven, prop := ``StrOpsConcatEmptyRight, thm := some ``strOpsConcatEmptyRight_proven },
  { id := "tharkun-str-ops-concat-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat", "builtin_len", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s + t) == len(s) + len(t)"
    source := "Tharkun catalogue str-ops:concat-length"
    status := .proven, prop := ``StrOpsConcatLength, thm := some ``strOpsConcatLength_proven },
  { id := "tharkun-str-ops-contains-find", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Contains", "unicode_find_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (t in s) == (s.find(t) >= 0)"
    source := "Tharkun catalogue str-ops:contains-find"
    status := .proven, prop := ``StrOpsContainsFind, thm := some ``strOpsContainsFind_proven },
  { id := "tharkun-str-ops-endswith-concat", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat", "unicode_endswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (s + t).endswith(t) == True"
    source := "Tharkun catalogue str-ops:endswith-concat"
    status := .proven, prop := ``StrOpsEndswithConcat, thm := some ``strOpsEndswithConcat_proven },
  { id := "tharkun-str-ops-endswith-empty", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_endswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.endswith('') == True"
    source := "Tharkun catalogue str-ops:endswith-empty"
    status := .proven, prop := ``StrOpsEndswithEmpty, thm := some ``strOpsEndswithEmpty_proven },
  { id := "tharkun-str-ops-eq-symm", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s == t) == (t == s)"
    source := "Tharkun catalogue str-ops:eq-symm"
    status := .proven, prop := ``StrOpsEqSymm, thm := some ``strOpsEqSymm_proven },
  { id := "tharkun-str-ops-find-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_find_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, s.find(t) <= len(s) - len(t)"
    source := "Tharkun catalogue str-ops:find-bound"
    status := .proven, prop := ``StrOpsFindBound, thm := some ``strOpsFindBound_proven },
  { id := "tharkun-str-ops-find-missing", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_find_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, s.find(t) == -1"
    source := "Tharkun catalogue str-ops:find-missing"
    status := .proven, prop := ``StrOpsFindMissing, thm := some ``strOpsFindMissing_proven },
  { id := "tharkun-str-ops-ge-flip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s >= t) == (t <= s)"
    source := "Tharkun catalogue str-ops:ge-flip"
    status := .proven, prop := ``StrOpsGeFlip, thm := some ``strOpsGeFlip_proven },
  { id := "tharkun-str-ops-gt-flip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s > t) == (t < s)"
    source := "Tharkun catalogue str-ops:gt-flip"
    status := .proven, prop := ``StrOpsGtFlip, thm := some ``strOpsGtFlip_proven },
  { id := "tharkun-str-ops-join-length-2", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "list_subscript", "unicode_join", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(sep.join(xs)) == len(xs[0]) + len(sep) + len(xs[1])"
    source := "Tharkun catalogue str-ops:join-length-2"
    status := .proven, prop := ``StrOpsJoinLength2, thm := some ``strOpsJoinLength2_proven },
  { id := "tharkun-str-ops-join-rsplit-roundtrip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_join", "unicode_rsplit_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, sep.join(s.rsplit(sep)) == s"
    source := "Tharkun catalogue str-ops:join-rsplit-roundtrip"
    status := .proven, prop := ``StrOpsJoinRsplitRoundtrip, thm := some ``strOpsJoinRsplitRoundtrip_proven },
  { id := "tharkun-str-ops-join-singleton", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "list_subscript", "unicode_join", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, sep.join(xs) == xs[0]"
    source := "Tharkun catalogue str-ops:join-singleton"
    status := .proven, prop := ``StrOpsJoinSingleton, thm := some ``strOpsJoinSingleton_proven },
  { id := "tharkun-str-ops-join-split-roundtrip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_join", "unicode_split_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, sep.join(s.split(sep)) == s"
    source := "Tharkun catalogue str-ops:join-split-roundtrip"
    status := .proven, prop := ``StrOpsJoinSplitRoundtrip, thm := some ``strOpsJoinSplitRoundtrip_proven },
  { id := "tharkun-str-ops-le-flip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s <= t) == (t >= s)"
    source := "Tharkun catalogue str-ops:le-flip"
    status := .proven, prop := ``StrOpsLeFlip, thm := some ``strOpsLeFlip_proven },
  { id := "tharkun-str-ops-lstrip-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_lstrip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.lstrip().lstrip() == s.lstrip()"
    source := "Tharkun catalogue str-ops:lstrip-idempotent"
    status := .proven, prop := ``StrOpsLstripIdempotent, thm := some ``strOpsLstripIdempotent_proven },
  { id := "tharkun-str-ops-lstrip-length-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_lstrip_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s.lstrip()) <= len(s)"
    source := "Tharkun catalogue str-ops:lstrip-length-bound"
    status := .proven, prop := ``StrOpsLstripLengthBound, thm := some ``strOpsLstripLengthBound_proven },
  { id := "tharkun-str-ops-lt-flip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s < t) == (t > s)"
    source := "Tharkun catalogue str-ops:lt-flip"
    status := .proven, prop := ``StrOpsLtFlip, thm := some ``strOpsLtFlip_proven },
  { id := "tharkun-str-ops-mult-one", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_repeat"]
    statement := "For all inputs satisfying the exact type and operation premises, s * 1 == s"
    source := "Tharkun catalogue str-ops:mult-one"
    status := .proven, prop := ``StrOpsMultOne, thm := some ``strOpsMultOne_proven },
  { id := "tharkun-str-ops-mult-zero", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_repeat"]
    statement := "For all inputs satisfying the exact type and operation premises, s * 0 == \"\""
    source := "Tharkun catalogue str-ops:mult-zero"
    status := .proven, prop := ``StrOpsMultZero, thm := some ``strOpsMultZero_proven },
  { id := "tharkun-str-ops-ne-symm", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (s != t) == (t != s)"
    source := "Tharkun catalogue str-ops:ne-symm"
    status := .proven, prop := ``StrOpsNeSymm, thm := some ``strOpsNeSymm_proven },
  { id := "tharkun-str-ops-not-eq", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "For all inputs satisfying the exact type and operation premises, (not (s == t)) == (s != t)"
    source := "Tharkun catalogue str-ops:not-eq"
    status := .proven, prop := ``StrOpsNotEq, thm := some ``strOpsNotEq_proven },
  { id := "tharkun-str-ops-removeprefix-empty", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_removeprefix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.removeprefix('') == s"
    source := "Tharkun catalogue str-ops:removeprefix-empty"
    status := .proven, prop := ``StrOpsRemoveprefixEmpty, thm := some ``strOpsRemoveprefixEmpty_proven },
  { id := "tharkun-str-ops-removeprefix-self", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_removeprefix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.removeprefix(s) == ''"
    source := "Tharkun catalogue str-ops:removeprefix-self"
    status := .proven, prop := ``StrOpsRemoveprefixSelf, thm := some ``strOpsRemoveprefixSelf_proven },
  { id := "tharkun-str-ops-removesuffix-empty", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_removesuffix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.removesuffix('') == s"
    source := "Tharkun catalogue str-ops:removesuffix-empty"
    status := .proven, prop := ``StrOpsRemovesuffixEmpty, thm := some ``strOpsRemovesuffixEmpty_proven },
  { id := "tharkun-str-ops-removesuffix-self", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_removesuffix_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.removesuffix(s) == ''"
    source := "Tharkun catalogue str-ops:removesuffix-self"
    status := .proven, prop := ``StrOpsRemovesuffixSelf, thm := some ``strOpsRemovesuffixSelf_proven },
  { id := "tharkun-str-ops-repeat-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_repeat", "builtin_len", "builtin_max", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s * n) == len(s) * max(n, 0)"
    source := "Tharkun catalogue str-ops:repeat-length"
    status := .proven, prop := ``StrOpsRepeatLength, thm := some ``strOpsRepeatLength_proven },
  { id := "tharkun-str-ops-replace-self", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_replace_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.replace(t, t) == s"
    source := "Tharkun catalogue str-ops:replace-self"
    status := .proven, prop := ``StrOpsReplaceSelf, thm := some ``strOpsReplaceSelf_proven },
  { id := "tharkun-str-ops-rstrip-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_rstrip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.rstrip().rstrip() == s.rstrip()"
    source := "Tharkun catalogue str-ops:rstrip-idempotent"
    status := .proven, prop := ``StrOpsRstripIdempotent, thm := some ``strOpsRstripIdempotent_proven },
  { id := "tharkun-str-ops-rstrip-length-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_rstrip_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s.rstrip()) <= len(s)"
    source := "Tharkun catalogue str-ops:rstrip-length-bound"
    status := .proven, prop := ``StrOpsRstripLengthBound, thm := some ``strOpsRstripLengthBound_proven },
  { id := "tharkun-str-ops-split-count", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_count_impl", "unicode_split_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s.split(sep)) == s.count(sep) + 1"
    source := "Tharkun catalogue str-ops:split-count"
    status := .proven, prop := ``StrOpsSplitCount, thm := some ``strOpsSplitCount_proven },
  { id := "tharkun-str-ops-startswith-concat", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat", "unicode_startswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, (s + t).startswith(s) == True"
    source := "Tharkun catalogue str-ops:startswith-concat"
    status := .proven, prop := ``StrOpsStartswithConcat, thm := some ``strOpsStartswithConcat_proven },
  { id := "tharkun-str-ops-startswith-empty", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_startswith_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.startswith('') == True"
    source := "Tharkun catalogue str-ops:startswith-empty"
    status := .proven, prop := ``StrOpsStartswithEmpty, thm := some ``strOpsStartswithEmpty_proven },
  { id := "tharkun-str-ops-strip-chars-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.strip(c).strip(c) == s.strip(c)"
    source := "Tharkun catalogue str-ops:strip-chars-idempotent"
    status := .proven, prop := ``StrOpsStripCharsIdempotent, thm := some ``strOpsStripCharsIdempotent_proven },
  { id := "tharkun-str-ops-strip-chars-split", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_lstrip_impl", "unicode_rstrip_impl", "unicode_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.strip(c) == s.lstrip(c).rstrip(c)"
    source := "Tharkun catalogue str-ops:strip-chars-split"
    status := .proven, prop := ``StrOpsStripCharsSplit, thm := some ``strOpsStripCharsSplit_proven },
  { id := "tharkun-str-ops-strip-split", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_lstrip_impl", "unicode_rstrip_impl", "unicode_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.strip() == s.lstrip().rstrip()"
    source := "Tharkun catalogue str-ops:strip-split"
    status := .proven, prop := ``StrOpsStripSplit, thm := some ``strOpsStripSplit_proven },
  { id := "tharkun-str-str-getitem-index-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_subscript", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s[k]) == 1"
    source := "Tharkun catalogue str:str-getitem-index-length"
    status := .proven, prop := ``StrStrGetitemIndexLength, thm := some ``strStrGetitemIndexLength_proven },
  { id := "tharkun-str-str-getitem-slice-empty", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_subscript", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s[k:k]) == 0"
    source := "Tharkun catalogue str:str-getitem-slice-empty"
    status := .proven, prop := ``StrStrGetitemSliceEmpty, thm := some ``strStrGetitemSliceEmpty_proven },
  { id := "tharkun-str-str-getitem-slice-length", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_subscript", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s[a:b]) == b - a"
    source := "Tharkun catalogue str:str-getitem-slice-length"
    status := .proven, prop := ``StrStrGetitemSliceLength, thm := some ``strStrGetitemSliceLength_proven },
  { id := "tharkun-str-str-getitem-slice-length-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_subscript", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s[a:b]) <= len(s)"
    source := "Tharkun catalogue str:str-getitem-slice-length-bound"
    status := .proven, prop := ``StrStrGetitemSliceLengthBound, thm := some ``strStrGetitemSliceLengthBound_proven },
  { id := "tharkun-str-str-lower-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_lower_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.lower().lower() == s.lower()"
    source := "Tharkun catalogue str:str-lower-idempotent"
    status := .proven, prop := ``StrStrLowerIdempotent, thm := some ``strStrLowerIdempotent_proven },
  { id := "tharkun-str-str-strip-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_strip_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.strip().strip() == s.strip()"
    source := "Tharkun catalogue str:str-strip-idempotent"
    status := .proven, prop := ``StrStrStripIdempotent, thm := some ``strStrStripIdempotent_proven },
  { id := "tharkun-str-str-strip-length-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["builtin_len", "unicode_strip_impl", "unicode_length"]
    statement := "For all inputs satisfying the exact type and operation premises, len(s.strip()) <= len(s)"
    source := "Tharkun catalogue str:str-strip-length-bound"
    status := .proven, prop := ``StrStrStripLengthBound, thm := some ``strStrStripLengthBound_proven },
  { id := "tharkun-str-str-upper-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_upper_impl"]
    statement := "For all inputs satisfying the exact type and operation premises, s.upper().upper() == s.upper()"
    source := "Tharkun catalogue str:str-upper-idempotent"
    status := .proven, prop := ``StrStrUpperIdempotent, thm := some ``strStrUpperIdempotent_proven }]

end PyLean.Tharkun
