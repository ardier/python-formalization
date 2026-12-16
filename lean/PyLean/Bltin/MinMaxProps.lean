import PyLean.Bltin.MinMax

/-!
Properties of `min` and `max` (`Bltin.MinMax`).

The documentation (Doc/library/functions.rst, `max`): "With two or more positional arguments,
return the largest argument. ... If multiple items are maximal, the function returns the first
one encountered." `min` is the same with "smallest". This holds for any element type whose
comparison is a strict weak order and has no side effects, and for any key function without
side effects (julia-in-lean's "if the element type's `<` is a strict weak order").
-/

namespace PyLean.Bltin

open PyLean.TypeObj

/-- A strict weak order, as a Boolean relation: irreflexive, transitive, and with transitive
incomparability, stated as negative transitivity. -/
structure StrictWeak (gt : Val → Val → Bool) : Prop where
  irrefl : ∀ a, gt a a = false
  trans : ∀ a b c, gt a b = true → gt b c = true → gt a c = true
  negTrans : ∀ a b c, gt a b = false → gt b c = false → gt a c = false

/-- The key function `keyfunc`, as `min_max` receives it, computes `k` without side effects:
no key (`k` is the identity) or a callable other than `None` whose every call returns `k x`
and leaves the world as it was. -/
def KeyIs (rt : Rt) (keyfunc : Option Val) (k : Val → Val) : Prop :=
  match keyfunc with
  | none => ∀ x, k x = x
  | some f => f ≠ .none ∧ ∀ x w, rt.call f [x] [] w = .ok (k x) w

/-- The keywords of a call that passes `key=keyfunc`, or none. -/
def keyKw : Option Val → Kw
  | none => []
  | some f => [("key", f)]

/-- The loop of `min_max` without its side effects: `(maxitem, maxval)` after the items. -/
def pickFold (gt : Val → Val → Bool) (k : Val → Val) : List Val → Option (Val × Val) → Option (Val × Val)
  | [], b => b
  | x :: xs, none => pickFold gt k xs (some (x, k x))
  | x :: xs, some (m, mv) => pickFold gt k xs (if gt (k x) mv then some (x, k x) else some (m, mv))

theorem minMaxArgs_pure (rt : Rt) (keyfunc : Option Val) (op : CmpOp) (gt : Val → Val → Bool)
    (k : Val → Val) (hk : ∀ x w, keyCall rt keyfunc x w = .ok (k x) w)
    (hc : ∀ a b w, richCompareBool rt a b op w = .ok (gt a b) w) :
    ∀ (l : List Val) (b : Option (Val × Val)) (w : World),
      minMaxArgs rt keyfunc op l b w = .ok (pickFold gt k l b) w := by
  intro l
  induction l with
  | nil => intro b w; rfl
  | cons x xs ih =>
    intro b w
    cases b with
    | none =>
      simp only [minMaxArgs, minMaxStep, M.bind_app, hk]
      exact ih _ w
    | some p =>
      obtain ⟨m, mv⟩ := p
      simp only [minMaxArgs, minMaxStep, M.bind_app, hk, hc, pickFold]
      cases gt (k x) mv <;> simp [ih]

/-- The invariant of the fold: the pick is an item, no item's key is above its key, and every
item before it has a key below its key. -/
def FirstExtreme (gt : Val → Val → Bool) (k : Val → Val) (l : List Val) (r : Val) : Prop :=
  ∃ i : Nat, l[i]? = some r ∧ (∀ y ∈ l, gt (k y) (k r) = false) ∧
    ∀ (j : Nat) y, j < i → l[j]? = some y → gt (k r) (k y) = true

theorem pickFold_first (gt : Val → Val → Bool) (k : Val → Val) (h : StrictWeak gt) :
    ∀ (xs pre : List Val) (r : Val), FirstExtreme gt k pre r →
      ∃ r', pickFold gt k xs (some (r, k r)) = some (r', k r') ∧ FirstExtreme gt k (pre ++ xs) r' := by
  intro xs
  induction xs with
  | nil => intro pre r hr; exact ⟨r, rfl, by simpa using hr⟩
  | cons x xs ih =>
    intro pre r hr
    obtain ⟨i, hi, hmax, hbef⟩ := hr
    simp only [pickFold]
    by_cases hx : gt (k x) (k r) = true
    · simp only [hx, ite_true]
      have hnew : FirstExtreme gt k (pre ++ [x]) x := by
        refine ⟨pre.length, by simp, ?_, ?_⟩
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · cases hyx : gt (k y) (k x)
            · rfl
            · have := h.trans _ _ _ hyx hx
              rw [hmax y hy] at this; cases this
          · simp at hy; subst hy; exact h.irrefl _
        · intro j y hj hy
          rw [List.getElem?_append_left hj] at hy
          have hyp : y ∈ pre := List.mem_of_getElem? hy
          cases hxy : gt (k x) (k y)
          · have := h.negTrans _ _ _ hxy (hmax y hyp)
            rw [hx] at this; cases this
          · rfl
      obtain ⟨r', h1, h2⟩ := ih (pre ++ [x]) x hnew
      exact ⟨r', h1, by simpa using h2⟩
    · simp only [Bool.not_eq_true] at hx
      simp only [hx]
      have hnew : FirstExtreme gt k (pre ++ [x]) r := by
        refine ⟨i, ?_, ?_, ?_⟩
        · have : i < pre.length := (List.getElem?_eq_some_iff.1 hi).1
          rw [List.getElem?_append_left this]; exact hi
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hmax y hy
          · simp at hy; subst hy; exact hx
        · intro j y hj hy
          have hi' : i < pre.length := (List.getElem?_eq_some_iff.1 hi).1
          rw [List.getElem?_append_left (by omega)] at hy
          exact hbef j y hj hy
      obtain ⟨r', h1, h2⟩ := ih (pre ++ [x]) r hnew
      exact ⟨r', h1, by simpa using h2⟩

/-- **`min` and `max` with two or more positional arguments return the first extreme
argument.** For `op = Py_GT` (`max`) and `gt` the comparison `>` of the keys, or `op = Py_LT`
(`min`) and `gt` the comparison `<`: if that comparison is a strict weak order without side
effects and the key function (if any) has none, the result is the argument at some position
`i` such that no argument's key is beyond its key and every argument before `i` has a key
strictly before its key; the world is unchanged. -/
def MinMaxFirstExtreme : Prop :=
  ∀ (rt : Rt) (op : CmpOp) (gt : Val → Val → Bool) (k : Val → Val) (keyfunc : Option Val)
    (args : List Val) (w : World),
    StrictWeak gt → (∀ a b w', richCompareBool rt a b op w' = .ok (gt a b) w') →
    KeyIs rt keyfunc k → 2 ≤ args.length →
    ∃ r, minMax rt args (keyKw keyfunc) op w = .ok r w ∧ FirstExtreme gt k args r

theorem minMaxFirstExtreme_proven : MinMaxFirstExtreme := by
  intro rt op gt k keyfunc args w hs hc hk hlen
  match args, hlen with
  | a :: b :: rest, _ =>
  have hd : dropNoneKey keyfunc = keyfunc := by
    cases keyfunc with
    | none => rfl
    | some f => cases f <;> simp_all [KeyIs, dropNoneKey]
  have hk' : ∀ x w, keyCall rt (dropNoneKey keyfunc) x w = .ok (k x) w := by
    rw [hd]
    cases keyfunc with
    | none => intro x w; simp only [KeyIs] at hk; simp [keyCall, hk]
    | some f => intro x w; exact hk.2 x w
  have hloop := minMaxArgs_pure rt (dropNoneKey keyfunc) op gt k hk' hc (a :: b :: rest) none w
  obtain ⟨r, hr, hfirst⟩ := pickFold_first gt k hs (b :: rest) [a] a
    ⟨0, rfl, by intro y hy; simp at hy; subst hy; exact hs.irrefl _, by intro j y hj; omega⟩
  refine ⟨r, ?_, by simpa using hfirst⟩
  have hp : pickFold gt k (a :: b :: rest) none = some (r, k r) := hr
  rw [hp] at hloop
  cases keyfunc with
  | none =>
    simp only [minMax, keyKw, List.isEmpty_nil, ite_true, M.bind_app, M.pure_app] at hloop ⊢
    simp [hloop]
  | some f =>
    simp only [minMax, keyKw, parseMinMaxKw, M.bind_app, M.pure_app] at hloop ⊢
    simp [List.lookup, hloop]

/-- The failure and empty paths of `min_max`, for every runtime and world: no argument is a
`TypeError`; `default` with two or more positional arguments is a `TypeError` before anything
runs; an iterable that is empty at once gives `default` if given, else `ValueError`; an
exception from `PyObject_GetIter` propagates as it is. -/
def MinMaxEdges : Prop :=
  ∀ (rt : Rt) (op : CmpOp) (w : World),
    (minMax rt [] [] op w =
      (typeErr s!"{if op == .lt then "min" else "max"} expected at least 1 argument, got 0" : M Val) w) ∧
    (∀ a b rest d, minMax rt (a :: b :: rest) [("default", d)] op w =
      (typeErr s!"Cannot specify a default for {if op == .lt then "min" else "max"}() with multiple positional arguments" : M Val) w) ∧
    (∀ x it w₁ w₂ (d : Option Val), rt.getIter x w = .ok it w₁ → rt.iterNext it w₁ = .ok none w₂ →
      minMax rt [x] (match d with | some d => [("default", d)] | none => []) op w =
        match d with
        | some d => .ok d w₂
        | none => (valueErr s!"{if op == .lt then "min" else "max"}() iterable argument is empty" : M Val) w₂) ∧
    (∀ x e w₁, rt.getIter x w = .err e w₁ → minMax rt [x] [] op w = .err e w₁)

theorem minMaxEdges_proven : MinMaxEdges := by
  intro rt op w
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [minMax, typeErr, raiseC]
  · intro a b rest d
    simp [minMax, parseMinMaxKw, List.lookup, typeErr, raiseC]
  · intro x it w₁ w₂ d hi hn
    have hstep : ∀ kf b, minMaxIter rt kf op it iterFuel b w₁ = .ok b w₂ := by
      intro kf b
      show minMaxIter rt kf op it (99999 + 1) b w₁ = _
      rw [minMaxIter.eq_2]
      simp only [M.bind_app, hn]
      rfl
    cases d with
    | none =>
      unfold minMax
      simp [hi, hstep, valueErr, raiseC]
    | some d =>
      unfold minMax
      simp [parseMinMaxKw, List.lookup, hi, hstep]
  · intro x e w₁ hi
    unfold minMax
    simp [hi]

end PyLean.Bltin
