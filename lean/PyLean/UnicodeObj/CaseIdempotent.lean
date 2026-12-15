import PyLean.Registry
import PyLean.UnicodeObj.CaseClosure

/-!
Repeated case operations in Objects/unicodeobject.c:9788-10017, :10898-10904,
:12310-12316 and :13310-13316. A second non-ASCII pass tests the length of
the expanded text. Either pass can independently take the ASCII shortcut.
-/
namespace PyLean.UnicodeObj

def CaseStable (op : Str → Py Str) (perform : Str → CaseOut) : Prop :=
  ∀ s, Str.Valid s →
    (∃ t, t = (perform s).res ∧ op s = .ok t ∧ Str.Valid t ∧ t.length ≤ 3 * s.length ∧
      op t = if isAscii t ∨ t.length ≤ caseLengthLimit then .ok t
             else .error (.overflowError "string is too long")) ∨
    (¬ (isAscii s ∨ s.length ≤ caseLengthLimit)) ∧ op s = .error (.overflowError "string is too long")

theorem stableCase (op : Str → Py Str) (perform : Str → CaseOut)
    (shape : ∀ s, op s = if isAscii s then .ok (perform s).res else caseOperation perform s)
    (good : ∀ s, Str.Valid s → Good (perform s) s.length)
    (fixed : ∀ s, Str.Valid s → (perform (perform s).res).res = (perform s).res) :
    CaseStable op perform := by
  have formula (s : Str) (h : Str.Valid s) : op s =
      if isAscii s ∨ s.length ≤ caseLengthLimit then .ok (perform s).res
      else .error (.overflowError "string is too long") := by
    rw [shape]
    by_cases ha : isAscii s = true
    · simp [ha]
    by_cases hl : s.length ≤ caseLengthLimit
    · simp [ha, hl, caseOperation_good hl (good s h)]
    · simp [ha, hl, caseOperation, Nat.lt_of_not_ge hl]
  intro s h
  rw [formula s h]
  split
  · have g := good s h
    left
    refine ⟨_, rfl, rfl, g.2.1, g.1, ?_⟩
    rw [formula _ g.2.1, fixed s h]
  · exact Or.inr ⟨by assumption, rfl⟩

def UpperStable := CaseStable unicodeUpper doUpper

theorem upperStable_proven : UpperStable := by
  apply stableCase _ doUpper
  · intro s; rw [unicodeUpper]; split
    · next ha => rw [(caseAsciiFastPath_proven s ha).1]
    · rfl
  · exact fun s h => (caseOutputBound_proven s h).1
  · exact fun s h => mapStable stableUpper s h

def LowerStable := CaseStable unicodeLower doLower

theorem lowerStable_proven : LowerStable := by
  apply stableCase _ doLower
  · intro s; rw [unicodeLower]; split
    · next ha => rw [(caseAsciiFastPath_proven s ha).2.1]
    · rfl
  · exact fun s h => (caseOutputBound_proven s h).2.1
  · intro s h; simpa only [doLower, doUpperOrLower, ite_true] using mapStable stableLower s h

def FoldStable := CaseStable unicodeCasefold doCasefold

theorem foldStable_proven : FoldStable := by
  apply stableCase _ doCasefold
  · intro s; rw [unicodeCasefold]; split
    · next ha => rw [(caseAsciiFastPath_proven s ha).2.2]
    · rfl
  · exact fun s h => (caseOutputBound_proven s h).2.2.1
  · exact fun s h => mapStable stableFold s h

open PyLean.Registry in
def caseStableEntries : List Entry := [
  { id := "unicodeobj-upper-stable", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_upper_impl", "case_operation", "do_upper_or_lower"]
    statement := "Every character emitted by upper is already upper-stable. Only a second length overflow can prevent the fixed point."
    source := "CPython 3.15.2 full case table, length test at unicodeobject.c:9987-9990"
    status := .proven, prop := ``UpperStable, thm := some ``upperStable_proven },
  { id := "unicodeobj-lower-stable", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_lower_impl", "case_operation", "lower_ucs4", "handle_capital_sigma"]
    statement := "Every lower result, including both contextual sigma forms, is fixed by lower unless its new length overflows the second check."
    source := "CPython 3.15.2 full case table, sigma at unicodeobject.c:9807-9845, length test at :9987-9990"
    status := .proven, prop := ``LowerStable, thm := some ``lowerStable_proven },
  { id := "unicodeobj-casefold-stable", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_casefold_impl", "case_operation", "do_casefold"]
    statement := "Every casefold result is fixed by casefold unless its new length overflows the second check."
    source := "CPython 3.15.2 full fold table, length test at unicodeobject.c:9987-9990"
    status := .proven, prop := ``FoldStable, thm := some ``foldStable_proven }]

end PyLean.UnicodeObj
