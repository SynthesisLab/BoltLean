import BoltLean.LtlInf.Basic

/-!
# Lasso-shaped traces

A lasso `(u, v)` with `v` non-empty denotes the infinite trace `u v^ω`.
We first prove that the truth value of a formula is periodic on any trace that is
periodic from some position on, then specialise this to lassos.
-/

namespace LtlInf

/-- The infinite trace `w` is periodic with period `q` from position `p` on. -/
def Periodic (w: InfTrace n) (p q: Nat): Prop :=
  ∀ i, p ≤ i → w (i + q) = w i

/-- A periodic trace is periodic with any multiple of its period. -/
theorem Periodic.mul {w: InfTrace n} {p q: Nat} (hw: Periodic w p q) (m: Nat):
    Periodic w p (m * q) := by
  intro i hi
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hw (i + m * q) (by omega), ih]

/-- A trace periodic from position `p` is periodic from any later position. -/
theorem Periodic.mono {w: InfTrace n} {p p' q: Nat} (hw: Periodic w p q) (hp: p ≤ p'):
    Periodic w p' q :=
  fun i hi => hw i (by omega)

/-- Suffix property: on a trace that is periodic with period `q` from position `p`,
every formula has the same truth value at positions `i` and `i + q`, for `i ≥ p`. -/
theorem holds_periodic (phi: Formula n) {w: InfTrace n} {p q: Nat} (hw: Periodic w p q):
    ∀ i, p ≤ i → (phi.holds w i ↔ phi.holds w (i + q)) := by
  induction phi with
  | True => intro i _; simp [Formula.holds]
  | False => intro i _; simp [Formula.holds]
  | Var v neg => intro i hi; simp [Formula.holds, hw i hi]
  | Next psi ih =>
    intro i hi
    simp only [Formula.holds]
    rw [ih (i + 1) (by omega), show i + 1 + q = i + q + 1 by omega]
  | Globally psi ih =>
    intro i hi
    simp only [Formula.holds]
    constructor
    · intro h j hj
      have := (ih (j - q) (by omega)).mp (h (j - q) (by omega))
      rwa [show j - q + q = j by omega] at this
    · intro h j hj
      exact (ih j (by omega)).mpr (h (j + q) (by omega))
  | Finally psi ih =>
    intro i hi
    simp only [Formula.holds]
    constructor
    · intro ⟨j, hj, h⟩
      exact ⟨j + q, by omega, (ih j (by omega)).mp h⟩
    · intro ⟨j, hj, h⟩
      refine ⟨j - q, by omega, (ih (j - q) (by omega)).mpr ?_⟩
      rwa [show j - q + q = j by omega]
  | Or psi1 psi2 ih1 ih2 =>
    intro i hi
    simp only [Formula.holds]
    rw [ih1 i hi, ih2 i hi]
  | And psi1 psi2 ih1 ih2 =>
    intro i hi
    simp only [Formula.holds]
    rw [ih1 i hi, ih2 i hi]
  | Until psi1 psi2 ih1 ih2 =>
    intro i hi
    simp only [Formula.holds]
    constructor
    · intro ⟨j, hij, h2, h1⟩
      refine ⟨j + q, by omega, (ih2 j (by omega)).mp h2, ?_⟩
      intro k hk1 hk2
      have := (ih1 (k - q) (by omega)).mp (h1 (k - q) (by omega) (by omega))
      rwa [show k - q + q = k by omega] at this
    · intro ⟨j, hij, h2, h1⟩
      refine ⟨j - q, by omega, (ih2 (j - q) (by omega)).mpr ?_, ?_⟩
      · rwa [show j - q + q = j by omega]
      · intro k hk1 hk2
        exact (ih1 k (by omega)).mpr (h1 (k + q) (by omega) (by omega))
  | Release psi1 psi2 ih1 ih2 =>
    intro i hi
    simp only [Formula.holds]
    constructor
    · intro h j hj
      rcases h (j - q) (by omega) with h2 | ⟨k, hk1, hk2, h1⟩
      · left
        have := (ih2 (j - q) (by omega)).mp h2
        rwa [show j - q + q = j by omega] at this
      · right
        exact ⟨k + q, by omega, by omega, (ih1 k (by omega)).mp h1⟩
    · intro h j hj
      rcases h (j + q) (by omega) with h2 | ⟨k, hk1, hk2, h1⟩
      · left
        exact (ih2 j (by omega)).mpr h2
      · right
        refine ⟨k - q, by omega, by omega, (ih1 (k - q) (by omega)).mpr ?_⟩
        rwa [show k - q + q = k by omega]

/-- Iterated suffix property: positions `i` and `i + m * q` agree on every formula, for `i ≥ p`. -/
theorem holds_periodic_mul (phi: Formula n) {w: InfTrace n} {p q: Nat} (hw: Periodic w p q)
    (m: Nat) (i: Nat) (hi: p ≤ i) : phi.holds w i ↔ phi.holds w (i + m * q) :=
  holds_periodic phi (hw.mul m) i hi

/-- A lasso: a stem `u` and a non-empty cycle `v`, denoting the infinite trace `u v^ω`. -/
structure Lasso (n_pred: Nat) where
  stem : List (Vector Bool n_pred)
  cycle : List (Vector Bool n_pred)
  cycle_ne : cycle ≠ []

namespace Lasso

theorem cycle_length_pos (l: Lasso n): 0 < l.cycle.length :=
  List.length_pos_iff.mpr l.cycle_ne

/-- The infinite trace `u v^ω` denoted by the lasso `(u, v)`. -/
def toTrace (l: Lasso n): InfTrace n := fun i =>
  if h : i < l.stem.length then l.stem[i]
  else l.cycle[(i - l.stem.length) % l.cycle.length]'(Nat.mod_lt _ l.cycle_length_pos)

/-- The trace of a lasso with stem length `p` and cycle length `q` is periodic with period `q`
from position `p` on. -/
theorem toTrace_periodic (l: Lasso n): Periodic l.toTrace l.stem.length l.cycle.length := by
  intro i hi
  have h1 : ¬ (i + l.cycle.length < l.stem.length) := by omega
  have h2 : ¬ (i < l.stem.length) := by omega
  have h3 : (i + l.cycle.length - l.stem.length) % l.cycle.length
      = (i - l.stem.length) % l.cycle.length := by
    rw [show i + l.cycle.length - l.stem.length = (i - l.stem.length) + l.cycle.length by omega,
      Nat.add_mod_right]
  simp [toTrace, h1, h2, h3]

/-- Suffix property for lassos: for `i ≥ |u|`, positions `i` and `i + |v|` have the same suffix,
hence the same truth value for every formula. -/
theorem holds_shift (phi: Formula n) (l: Lasso n) (i: Nat) (hi: l.stem.length ≤ i):
    phi.holds l.toTrace i ↔ phi.holds l.toTrace (i + l.cycle.length) :=
  holds_periodic phi l.toTrace_periodic i hi

end Lasso

end LtlInf
