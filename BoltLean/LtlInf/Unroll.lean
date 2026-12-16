import BoltLean.LtlInf.Lasso

/-!
# Temporal operators on lassos via unrolling

For a lasso with stem length `p` and cycle length `q`, the truth value of a temporal
operator at a represented position `i < p + q` can be computed on the finite prefix of
length `p + 2q`, i.e. on the stem followed by two copies of the cycle.
This is the lemma of the paper used for characteristic-sequence computation on lassos
(Section 7, "Characteristic-sequence Computation").

The results are first stated for any trace that is periodic with a positive period `q`
from position `p`, then specialised to lassos.
-/

namespace LtlInf

section Periodic

variable {w: InfTrace n} {p q: Nat}

/-- Main lemma (Until via unrolling): at a position `i < p + q`, `psi1 U psi2` holds iff it has
a witness `j` with `i ≤ j < p + 2q`. -/
theorem until_unroll (psi1 psi2: Formula n) (hw: Periodic w p q) (hq: 0 < q)
    (i: Nat) (hi: i < p + q):
    (Formula.Until psi1 psi2).holds w i ↔
      ∃ j, i ≤ j ∧ j < p + 2 * q ∧ psi2.holds w j ∧
        ∀ k, i ≤ k → k < j → psi1.holds w k := by
  simp only [Formula.holds]
  constructor
  · intro ⟨j, hij, h2, h1⟩
    induction j using Nat.strongRecOn with
    | _ j ih =>
      by_cases hj : j < p + 2 * q
      · exact ⟨j, hij, hj, h2, h1⟩
      · -- move the witness back by one period
        apply ih (j - q) (by omega) (by omega)
        · have := (holds_periodic psi2 hw (j - q) (by omega)).mpr
          rw [show j - q + q = j by omega] at this
          exact this h2
        · intro k hk1 hk2
          exact h1 k hk1 (by omega)
  · intro ⟨j, hij, _, h2, h1⟩
    exact ⟨j, hij, h2, h1⟩

/-- Release via unrolling: at a position `i < p + q`, `psi1 R psi2` holds iff its defining
condition holds for all `j` with `i ≤ j < p + 2q`. -/
theorem release_unroll (psi1 psi2: Formula n) (hw: Periodic w p q) (hq: 0 < q)
    (i: Nat) (hi: i < p + q):
    (Formula.Release psi1 psi2).holds w i ↔
      ∀ j, i ≤ j → j < p + 2 * q → psi2.holds w j ∨
        ∃ k, i ≤ k ∧ k < j ∧ psi1.holds w k := by
  simp only [Formula.holds]
  constructor
  · intro h j hij _
    exact h j hij
  · intro h j hij
    induction j using Nat.strongRecOn with
    | _ j ih =>
      by_cases hj : j < p + 2 * q
      · exact h j hij hj
      · rcases ih (j - q) (by omega) (by omega) with h2 | ⟨k, hk1, hk2, h1⟩
        · left
          have := (holds_periodic psi2 hw (j - q) (by omega)).mp h2
          rwa [show j - q + q = j by omega] at this
        · right
          exact ⟨k, hk1, by omega, h1⟩

/-- Finally via unrolling: at a position `i < p + q`, `F psi` holds iff it has a witness
`j` with `i ≤ j < p + 2q`. -/
theorem finally_unroll (psi: Formula n) (hw: Periodic w p q) (hq: 0 < q)
    (i: Nat) (hi: i < p + q):
    (Formula.Finally psi).holds w i ↔ ∃ j, i ≤ j ∧ j < p + 2 * q ∧ psi.holds w j := by
  simp only [Formula.holds]
  constructor
  · intro ⟨j, hij, h⟩
    induction j using Nat.strongRecOn with
    | _ j ih =>
      by_cases hj : j < p + 2 * q
      · exact ⟨j, hij, hj, h⟩
      · apply ih (j - q) (by omega) (by omega)
        have := (holds_periodic psi hw (j - q) (by omega)).mpr
        rw [show j - q + q = j by omega] at this
        exact this h
  · intro ⟨j, hij, _, h⟩
    exact ⟨j, hij, h⟩

/-- Globally via unrolling: at a position `i < p + q`, `G psi` holds iff `psi` holds at
every `j` with `i ≤ j < p + 2q`. -/
theorem globally_unroll (psi: Formula n) (hw: Periodic w p q) (hq: 0 < q)
    (i: Nat) (hi: i < p + q):
    (Formula.Globally psi).holds w i ↔ ∀ j, i ≤ j → j < p + 2 * q → psi.holds w j := by
  simp only [Formula.holds]
  constructor
  · intro h j hij _
    exact h j hij
  · intro h j hij
    induction j using Nat.strongRecOn with
    | _ j ih =>
      by_cases hj : j < p + 2 * q
      · exact h j hij hj
      · have := (holds_periodic psi hw (j - q) (by omega)).mp (ih (j - q) (by omega) (by omega))
        rwa [show j - q + q = j by omega] at this

/-- Next on the represented positions: the successor of the last position `p + q - 1`
is the first position `p` of the cycle. (The statement is used for `i < p + q`,
but holds for every `i`.) -/
theorem next_unroll (psi: Formula n) (hw: Periodic w p q) (i: Nat):
    (Formula.Next psi).holds w i ↔ psi.holds w (if i + 1 = p + q then p else i + 1) := by
  simp only [Formula.holds]
  by_cases h : i + 1 = p + q
  · rw [if_pos h, h]
    exact (holds_periodic psi hw p (Nat.le_refl p)).symm
  · rw [if_neg h]

end Periodic

namespace Lasso

/-- Main lemma (Until via unrolling) for lassos, with `p = |u|` and `q = |v|`:
for `i < p + q`, `psi1 U psi2` holds at `i` iff there is a witness `j` with `i ≤ j < p + 2q`. -/
theorem until_unroll (psi1 psi2: Formula n) (l: Lasso n) (i: Nat)
    (hi: i < l.stem.length + l.cycle.length):
    (Formula.Until psi1 psi2).holds l.toTrace i ↔
      ∃ j, i ≤ j ∧ j < l.stem.length + 2 * l.cycle.length ∧ psi2.holds l.toTrace j ∧
        ∀ k, i ≤ k → k < j → psi1.holds l.toTrace k :=
  LtlInf.until_unroll psi1 psi2 l.toTrace_periodic l.cycle_length_pos i hi

/-- Release via unrolling for lassos. -/
theorem release_unroll (psi1 psi2: Formula n) (l: Lasso n) (i: Nat)
    (hi: i < l.stem.length + l.cycle.length):
    (Formula.Release psi1 psi2).holds l.toTrace i ↔
      ∀ j, i ≤ j → j < l.stem.length + 2 * l.cycle.length → psi2.holds l.toTrace j ∨
        ∃ k, i ≤ k ∧ k < j ∧ psi1.holds l.toTrace k :=
  LtlInf.release_unroll psi1 psi2 l.toTrace_periodic l.cycle_length_pos i hi

/-- Finally via unrolling for lassos. -/
theorem finally_unroll (psi: Formula n) (l: Lasso n) (i: Nat)
    (hi: i < l.stem.length + l.cycle.length):
    (Formula.Finally psi).holds l.toTrace i ↔
      ∃ j, i ≤ j ∧ j < l.stem.length + 2 * l.cycle.length ∧ psi.holds l.toTrace j :=
  LtlInf.finally_unroll psi l.toTrace_periodic l.cycle_length_pos i hi

/-- Globally via unrolling for lassos. -/
theorem globally_unroll (psi: Formula n) (l: Lasso n) (i: Nat)
    (hi: i < l.stem.length + l.cycle.length):
    (Formula.Globally psi).holds l.toTrace i ↔
      ∀ j, i ≤ j → j < l.stem.length + 2 * l.cycle.length → psi.holds l.toTrace j :=
  LtlInf.globally_unroll psi l.toTrace_periodic l.cycle_length_pos i hi

/-- Next on lassos: the successor of the last position `p + q - 1` is `p`. -/
theorem next_unroll (psi: Formula n) (l: Lasso n) (i: Nat):
    (Formula.Next psi).holds l.toTrace i ↔
      psi.holds l.toTrace
        (if i + 1 = l.stem.length + l.cycle.length then l.stem.length else i + 1) :=
  LtlInf.next_unroll psi l.toTrace_periodic i

/-- The characteristic sequence `C = C^u C^v` of `phi` on the lasso, of length `p + q`,
unrolled to `C^u C^v C^v` of length `p + 2q`: position `k` of the unrolled sequence reads
position `k` of `C` if `k < p + q`, and position `k - q` otherwise.
For `k < p + 2q` only positions below `p + q` of the lasso are read. -/
def unrolledCS (phi: Formula n) (l: Lasso n) (k: Nat): Prop :=
  phi.holds l.toTrace
    (if k < l.stem.length + l.cycle.length then k else k - l.cycle.length)

/-- The unrolled characteristic sequence coincides with the truth value on the infinite trace. -/
theorem unrolledCS_iff (phi: Formula n) (l: Lasso n) (k: Nat):
    l.unrolledCS phi k ↔ phi.holds l.toTrace k := by
  unfold unrolledCS
  by_cases h : k < l.stem.length + l.cycle.length
  · rw [if_pos h]
  · rw [if_neg h, l.holds_shift phi (k - l.cycle.length) (by omega),
      show k - l.cycle.length + l.cycle.length = k by omega]

/-- The paper's lemma, stated on characteristic sequences: for `i < p + q`, the characteristic
sequence of `psi1 U psi2` on the lasso at `i` is obtained by the finite-trace (`LTLf`) Until
computation on the unrolled characteristic sequences `C_1^u C_1^v C_1^v` and
`C_2^u C_2^v C_2^v` of length `p + 2q`. -/
theorem until_unroll_cs (psi1 psi2: Formula n) (l: Lasso n) (i: Nat)
    (hi: i < l.stem.length + l.cycle.length):
    (Formula.Until psi1 psi2).holds l.toTrace i ↔
      ∃ j, i ≤ j ∧ j < l.stem.length + 2 * l.cycle.length ∧ l.unrolledCS psi2 j ∧
        ∀ k, i ≤ k → k < j → l.unrolledCS psi1 k := by
  simp only [unrolledCS_iff]
  exact l.until_unroll psi1 psi2 i hi

end Lasso

end LtlInf
