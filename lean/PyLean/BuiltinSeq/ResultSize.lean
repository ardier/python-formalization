import PyLean.BytesObj.Bytes.BasicProps2
import PyLean.UnicodeObj.MethPad
import PyLean.UnicodeObj.ObjectKinds

/-! LP64 size checks for exact sequence operations, CPython 3.15.2.
Lengths are counts, not buffer sizes. A successful allocation in the component
models assumes no independent resource exhaustion. No global input cutoff. -/
namespace PyLean.ResultSize
open PyLean StrSearch BytesObj.Bytes UnicodeObj

/-- _PyBytes_Concat, Objects/bytesobject.c:1535-1577, then _PyBytes_FromSize
(:91-121). The allocator limit in mallocFails is a model assumption only. -/
def bytesCheck (n m : Nat) : Py Unit :=
  if (n : Int) > ssizeMax - m then .error Sequences.memoryError
  else bytesSizeCheck ((n : Int) + m)

/-- PyUnicode_Concat, Objects/unicodeobject.c:11359-11405. PyUnicode_New
(:1278-1335) checks header, character width and trailing zero after the
empty shortcuts and the signed addition check. -/
def strCheck (n m : Nat) (maxchar : Nat) : Py Unit :=
  if n = 0 ∨ m = 0 then .ok ()
  else if (n : Int) > ssizeMax - m then .error (.overflowError "strings are too large to concat")
  else pyUnicodeNew ((n : Int) + m) maxchar

def strGuard (a b : Str) : Py Unit :=
  strCheck a.length b.length (max (canonicalKind a).maxChar (canonicalKind b).maxChar)

/-- The value-only concat model omits the PyUnicode_New check. -/
def strConcat (a b : Str) : Py Str := do
  strGuard a b
  return (← pyUnicodeConcat a b).1

theorem bytes_ok (a b : Seq) (h : bytesCheck a.length b.length = .ok ()) :
    bytesConcat (.bytes a) (.bytes b) = .ok (a ++ b) := by
  apply concatSpec_proven.1
  unfold bytesCheck bytesSizeCheck mallocFails bytesObjectSize at h
  split at h
  · contradiction
  split at h
  · omega
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hsmall
  simp at hsmall
  omega

theorem str_ok (a b : Str) (h : strGuard a b = .ok ()) :
    strConcat a b = .ok (a ++ b) := by
  simp only [strConcat, h, bind, Except.bind]
  unfold pyUnicodeConcat
  by_cases ha : a = []
  · subst ha; simp [pure, Except.pure]
  by_cases hb : b = []
  · subst hb; simp [ha, pure, Except.pure]
  have fits : ¬ ((a.length : Int) > ssizeMax - b.length) := by
    intro tooBig
    simp only [strGuard, strCheck, List.length_eq_zero_iff, ha, hb, or_self,
      ite_false, tooBig, ite_true] at h
    contradiction
  simp [ha, hb, fits, pure, Except.pure]

/-- Boundary probes use lengths only. No giant allocations. -/
example : bytesCheck (2^47 - 34) 1 = .error Sequences.memoryError := by decide
example : bytesCheck (2^63 - 34) 1 = .error (.overflowError "byte string is too large") := by decide
example : bytesCheck (2^63 - 1) 1 = .error Sequences.memoryError := by decide
example : strCheck (2^63 - 1) 1 127 = .error (.overflowError "strings are too large to concat") := by decide
example : strCheck (2^61) 1 65536 = .error UnicodeObj.memoryError := by decide
example : strCheck (2^61) 1 127 = .ok () := by decide
example : strCheck (2^63 - 1) 0 65536 = .ok () := by decide
end PyLean.ResultSize
