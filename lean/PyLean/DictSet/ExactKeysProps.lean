import PyLean.DictSet.ExactKeys
namespace PyLean.DictSet.ExactKeys
open PyLean PyLean.DictSet

theorem eq_value (x y : Key) : keyEq x y = decide (x.value = y.value) := by
  unfold keyEq
  split
  · subst y; simp
  · cases x.value <;> cases y.value <;> simp

/-- Equal contents imply equal hashes for any process hash parameters,
including distinct equal keys. Equivalence is independent of collisions. -/
def ExactHonest : Prop :=
  ∀ (V : Type) (k0 k1 : UInt64) (render : Value → String),
    Honest (V := V) (protocol k0 k1 render) (fun x => hashValue k0 k1 x.value)
      (fun a b => decide (a.value = b.value))

theorem exactHonest_proven : ExactHonest := by
  intro V k0 k1 render
  constructor
  · intro k; rfl
  · intro a b s; simp only [protocol, eq_value]; rfl
  · intro a b _ _; rfl
  · intro a; simp
  · intro a b; simp [eq_comm]
  · intro a b c hab hbc
    exact decide_eq_true (Eq.trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b hab; rw [of_decide_eq_true hab]
  · intro k s; rfl

/-- The same data are hashed for a one-byte canonical string and its Latin-1
bytes. No string hash can return the reserved error indicator. -/
def HashSlots : Prop :=
  (∀ (k0 k1 : UInt64) (n : Int), hashValue k0 k1 (.integer n) = LongObj.pyHash n) ∧
  (∀ k0 k1, unicodeHash k0 k1 [] = 0) ∧
  (∀ k0 k1 s, unicodeHash k0 k1 s ≠ -1) ∧
  (∀ k0 k1 s, (UnicodeObj.canonicalKind s).width = 1 → (∀ c ∈ s, c < 256) →
    unicodeHash k0 k1 s = bufferHash k0 k1 s)

theorem hashSlots_proven : HashSlots := by
  refine ⟨fun _ _ n => LongObj.longHash_spec n, fun _ _ => rfl, ?_, ?_⟩
  · intro k0 k1 s
    simp only [unicodeHash, bufferHash]
    split
    · decide
    · split <;> omega
  · intro k0 k1 s hw hv
    simp only [unicodeHash, hw]
    apply congrArg (bufferHash k0 k1)
    clear hw
    induction s with
    | nil => rfl
    | cons x t ih =>
      have hx := hv x List.mem_cons_self
      have ht := ih (fun c h => hv c (List.mem_cons_of_mem _ h))
      simp [List.range_one, Nat.mod_eq_of_lt hx] at ht ⊢
      exact ht
end PyLean.DictSet.ExactKeys
