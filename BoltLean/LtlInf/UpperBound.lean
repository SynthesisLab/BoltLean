import BoltLean.LtlInf.Lasso

/-!
# Separability for LTL over infinite traces

For finite lists of positive and negative infinite traces such that no positive trace
equals a negative one, there is an LTL formula accepting exactly the positive traces.
Two distinct traces differ at some position `i` on some predicate, and a formula
`X^i x` or `X^i ¬x` tells them apart; the separating formula is a disjunction over
positive traces of conjunctions over negative traces of such formulas, as in
`BoltLean.Ltl.UpperBound`.

For lassos, the distinguishing position can be bounded by `max p p' + q + q'`,
where `p, p'` are the stem lengths and `q, q'` the cycle lengths.
-/

namespace LtlInf

/-- `nexts k phi` is the formula `X^k phi`. -/
def nexts: Nat → Formula n → Formula n
  | 0, phi => phi
  | k + 1, phi => Formula.Next (nexts k phi)

theorem holds_nexts (k: Nat) (phi: Formula n) (w: InfTrace n) (i: Nat):
    (nexts k phi).holds w i ↔ phi.holds w (i + k) := by
  induction k generalizing i with
  | zero => simp [nexts]
  | succ k ih =>
    simp only [nexts, Formula.holds]
    rw [ih (i + 1), show i + 1 + k = i + (k + 1) by omega]

/-- If `w` and `w'` differ at position `i`, then `X^i x` or `X^i ¬x`, for some predicate `x`,
accepts `w` and rejects `w'`. -/
theorem distinguish_at (w w': InfTrace n) (i: Nat) (h: w i ≠ w' i):
    ∃ (v: Fin n) (neg: Bool),
      (nexts i (Formula.Var v neg)).accepts w ∧ ¬ (nexts i (Formula.Var v neg)).accepts w' := by
  have ⟨v, hv⟩ : ∃ v: Fin n, (w i)[v] ≠ (w' i)[v] := by
    apply Classical.byContradiction
    intro hc
    apply h
    apply Vector.ext
    intro j hj
    apply Classical.byContradiction
    intro hj'
    exact hc ⟨⟨j, hj⟩, hj'⟩
  refine ⟨v, !(w i)[v], ?_, ?_⟩
  · simp only [Formula.accepts, holds_nexts, Nat.zero_add, Formula.holds]
    cases (w i)[v] <;> rfl
  · simp only [Formula.accepts, holds_nexts, Nat.zero_add, Formula.holds]
    revert hv
    cases (w i)[v] <;> cases (w' i)[v] <;> simp

/-- Two distinct infinite traces are distinguished by an LTL formula. -/
theorem distinguish (w w': InfTrace n) (h: w ≠ w'):
    ∃ (phi: Formula n), phi.accepts w ∧ ¬ phi.accepts w' := by
  have ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
    apply Classical.byContradiction
    intro hc
    apply h
    funext i
    apply Classical.byContradiction
    intro hi
    exact hc ⟨i, hi⟩
  have ⟨v, neg, h1, h2⟩ := distinguish_at w w' i hi
  exact ⟨_, h1, h2⟩

/-- An infinite trace distinct from all traces of `neg` is separated from `neg` by an LTL formula. -/
theorem separate_one (w: InfTrace n) (neg: List (InfTrace n)) (h: ∀ w' ∈ neg, w ≠ w'):
    ∃ (phi: Formula n), phi.accepts w ∧ ∀ w' ∈ neg, ¬ phi.accepts w' := by
  induction neg with
  | nil => exact ⟨Formula.True, trivial, by simp⟩
  | cons w' ws ih =>
    have ⟨phi1, h11, h12⟩ := distinguish w w' (h w' (List.mem_cons_self))
    have ⟨phi2, h21, h22⟩ := ih (fun x hx => h x (List.mem_cons_of_mem w' hx))
    refine ⟨Formula.And phi1 phi2, ⟨h11, h21⟩, ?_⟩
    intro x hx hacc
    simp only [Formula.accepts, Formula.holds] at hacc
    cases hx with
    | head => exact h12 hacc.left
    | tail _ hx => exact h22 x hx hacc.right

/-- Theorem: for any lists of positive and negative infinite traces such that no positive
trace equals a negative one, there exists an LTL formula that accepts all positive traces
and rejects all negative traces. -/
theorem UpperBound (pos neg: List (InfTrace n)) (h: ∀ w ∈ pos, ∀ w' ∈ neg, w ≠ w'):
    ∃ (phi: Formula n), (∀ w ∈ pos, phi.accepts w) ∧ (∀ w ∈ neg, ¬ phi.accepts w) := by
  induction pos with
  | nil => exact ⟨Formula.False, by simp, fun _ _ hacc => hacc⟩
  | cons w ws ih =>
    have ⟨phi1, h11, h12⟩ := separate_one w neg (h w (List.mem_cons_self))
    have ⟨phi2, h21, h22⟩ := ih (fun x hx => h x (List.mem_cons_of_mem w hx))
    refine ⟨Formula.Or phi1 phi2, ?_, ?_⟩
    · intro x hx
      simp only [Formula.accepts, Formula.holds]
      cases hx with
      | head => exact Or.inl h11
      | tail _ hx => exact Or.inr (h21 x hx)
    · intro x hx hacc
      simp only [Formula.accepts, Formula.holds] at hacc
      cases hacc with
      | inl hacc => exact h12 x hx hacc
      | inr hacc => exact h22 x hx hacc

namespace Lasso

/-- Two lassos denoting distinct infinite traces differ at a position below
`max p p' + q + q'`, where `p, p'` are the stem lengths and `q, q'` the cycle lengths. -/
theorem exists_diff_lt (l l': Lasso n) (h: l.toTrace ≠ l'.toTrace):
    ∃ i, i < max l.stem.length l'.stem.length + l.cycle.length + l'.cycle.length ∧
      l.toTrace i ≠ l'.toTrace i := by
  apply Classical.byContradiction
  intro hc
  apply h
  have hp := Nat.le_max_left l.stem.length l'.stem.length
  have hp' := Nat.le_max_right l.stem.length l'.stem.length
  have hq := l.cycle_length_pos
  have hq' := l'.cycle_length_pos
  funext i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hi : i < max l.stem.length l'.stem.length + l.cycle.length + l'.cycle.length
    · apply Classical.byContradiction
      intro hne
      exact hc ⟨i, hi, hne⟩
    · -- w(i) = w(i-q) = w'(i-q) = w'(i-q-q') = w(i-q-q') = w(i-q') = w'(i-q') = w'(i)
      have e1 := l.toTrace_periodic (i - l.cycle.length) (by omega)
      have e2 := ih (i - l.cycle.length) (by omega)
      have e3 := l'.toTrace_periodic (i - l.cycle.length - l'.cycle.length) (by omega)
      have e4 := ih (i - l.cycle.length - l'.cycle.length) (by omega)
      have e5 := l.toTrace_periodic (i - l.cycle.length - l'.cycle.length) (by omega)
      have e6 := ih (i - l'.cycle.length) (by omega)
      have e7 := l'.toTrace_periodic (i - l'.cycle.length) (by omega)
      rw [show i - l.cycle.length + l.cycle.length = i by omega] at e1
      rw [show i - l.cycle.length - l'.cycle.length + l'.cycle.length
        = i - l.cycle.length by omega] at e3
      rw [show i - l.cycle.length - l'.cycle.length + l.cycle.length
        = i - l'.cycle.length by omega] at e5
      rw [show i - l'.cycle.length + l'.cycle.length = i by omega] at e7
      rw [e1, e2, e3, ← e4, ← e5, e6, ← e7]

/-- Two lassos denoting distinct infinite traces are distinguished by a formula `X^i x` or
`X^i ¬x` with `i < max p p' + q + q'`. -/
theorem distinguish (l l': Lasso n) (h: l.toTrace ≠ l'.toTrace):
    ∃ (i: Nat) (v: Fin n) (neg: Bool),
      i < max l.stem.length l'.stem.length + l.cycle.length + l'.cycle.length ∧
      (nexts i (Formula.Var v neg)).accepts l.toTrace ∧
      ¬ (nexts i (Formula.Var v neg)).accepts l'.toTrace := by
  have ⟨i, hi, hne⟩ := exists_diff_lt l l' h
  have ⟨v, neg, h1, h2⟩ := distinguish_at l.toTrace l'.toTrace i hne
  exact ⟨i, v, neg, hi, h1, h2⟩

/-- Separability for lassos: for any lists of positive and negative lassos such that no
positive lasso denotes the same infinite trace as a negative one, there exists an LTL formula
that accepts all positive lassos and rejects all negative lassos. -/
theorem UpperBound (pos neg: List (Lasso n))
    (h: ∀ l ∈ pos, ∀ l' ∈ neg, l.toTrace ≠ l'.toTrace):
    ∃ (phi: Formula n), (∀ l ∈ pos, phi.accepts l.toTrace) ∧
      (∀ l ∈ neg, ¬ phi.accepts l.toTrace) := by
  have ⟨phi, h1, h2⟩ := LtlInf.UpperBound (pos.map toTrace) (neg.map toTrace) (by
    intro w hw w' hw'
    have ⟨l, hl, e⟩ := List.mem_map.mp hw
    have ⟨l', hl', e'⟩ := List.mem_map.mp hw'
    rw [← e, ← e']
    exact h l hl l' hl')
  exact ⟨phi, fun l hl => h1 _ (List.mem_map_of_mem hl),
    fun l hl => h2 _ (List.mem_map_of_mem hl)⟩

end Lasso

end LtlInf
