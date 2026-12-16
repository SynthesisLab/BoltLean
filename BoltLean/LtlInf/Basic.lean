/-!
# LTL over infinite traces

This file is the infinite-trace counterpart of `BoltLean.Ltl.Basic`.
It is kept separate from the finite-trace development on purpose:
the syntax is duplicated, and nothing here depends on the `LTLf` files.
-/

namespace LtlInf

/-- `InfTrace n_pred` is an infinite trace: at position `i`, the vector
contains the truth value of the `n_pred` predicates at time `i`.
Letters are represented as in `BoltLean.Ltl.Basic`. -/
abbrev InfTrace (n_pred: Nat): Type := Nat → Vector Bool n_pred

/-- LTL formulas in NNF.
On infinite traces the strong and the weak next coincide, so there is a single `Next`. -/
inductive Formula n_pred
  | True : Formula n_pred
  | False : Formula n_pred
  /-- neg: Whether the variable is negated -- negations are only allowed at variables. -/
  | Var : Fin n_pred -> (neg: Bool) -> Formula n_pred
  | Next : Formula n_pred -> Formula n_pred
  | Globally : Formula n_pred -> Formula n_pred
  | Finally : Formula n_pred -> Formula n_pred
  | Or : Formula n_pred -> Formula n_pred -> Formula n_pred
  | And : Formula n_pred -> Formula n_pred -> Formula n_pred
  | Until : Formula n_pred -> Formula n_pred -> Formula n_pred
  | Release : Formula n_pred -> Formula n_pred -> Formula n_pred
deriving DecidableEq

namespace Formula
  /-- Whether the formula holds on the infinite trace `w` at position `i`. -/
  def holds (phi: Formula n) (w: InfTrace n) (i: Nat): Prop :=
    match phi with
    | True => _root_.True
    | False => _root_.False
    | Var v neg => xor (w i)[v] neg
    | Next psi => holds psi w (i + 1)
    | Globally psi => ∀ j, i ≤ j → holds psi w j
    | Finally psi => ∃ j, i ≤ j ∧ holds psi w j
    | Or psi1 psi2 => (holds psi1 w i) ∨ (holds psi2 w i)
    | And psi1 psi2 => (holds psi1 w i) ∧ (holds psi2 w i)
    | Until psi1 psi2 => ∃ j, i ≤ j ∧ (holds psi2 w j) ∧
                              (∀ k, i ≤ k → k < j → holds psi1 w k)
    | Release psi1 psi2 => ∀ j, i ≤ j → (holds psi2 w j) ∨
                              (∃ k, i ≤ k ∧ k < j ∧ holds psi1 w k)

  /-- Whether the formula is satisfied by the infinite trace, i.e. holds at position `0`. -/
  def accepts (phi: Formula n) (w: InfTrace n): Prop := holds phi w 0

end Formula

end LtlInf
