# BoltLean

Lean 4 mechanized proofs for the paper "Bolt: LTLf and LTL Learning Meet Boolean Set Cover".

The development is self-contained and does not depend on Mathlib or any external library beyond the Lean 4 core.
It is built with Lean 4 version `v4.29.1` (see `lean-toolchain`).

## Structure

The repository is organized into modules corresponding to the main theoretical parts of the paper: `LTLf` on finite traces, `LTL` on infinite (lasso-shaped) traces, and Boolean Set Cover.
The infinite-trace development is kept separate from the finite-trace one and does not depend on it.

### `BoltLean/Ltl/`

**`Basic.lean`**
Defines `LTLf` formulas in negation normal form (`Formula`) and their semantics (`Formula.accepts`) on finite traces (`Trace`).
Negations are pushed to variables; the operators are `True`, `False`, `Var`, `Next`, `WeakNext`, `Globally`, `Finally`, `Or`, `And`, and `Until`.

**`UpperBound.lean`**
Proves the separability upper bound: for any non-empty finite trace `t`, the function `Trace.exact t` constructs an `LTLf` formula accepted by `t` and only by `t`.
Taking the disjunction over all positive traces then yields a separating formula for any consistent set of examples.

### `BoltLean/LtlInf/`

**`Basic.lean`**
Defines infinite traces (`InfTrace`, functions from `Nat` to letters, with letters represented as in the `LTLf` files), `LTL` formulas in negation normal form (`LtlInf.Formula`), and their semantics `Formula.holds phi w i` at position `i`.
The operators are `True`, `False`, `Var`, `Next`, `Globally`, `Finally`, `Or`, `And`, `Until`, and `Release`.
There is a single `Next`, since the strong and the weak next coincide on infinite traces.

**`Lasso.lean`**
Defines lassos (`Lasso`, a stem and a non-empty cycle) and the infinite trace `u v^ω` they denote (`Lasso.toTrace`).
Proves the suffix property `holds_periodic`: on a trace that is periodic with period `q` from position `p`, every formula has the same truth value at positions `i` and `i + q` for `i ≥ p`.
For lassos this gives `Lasso.holds_shift`, with `p` the stem length and `q` the cycle length.

**`Unroll.lean`**
Proves the lemma of Section 7 ("Characteristic-sequence Computation"): for a lasso with stem length `p` and cycle length `q` and a position `i < p + q`, the formula `psi1 U psi2` holds at `i` if and only if it has a witness `j` with `i ≤ j < p + 2q` (`Lasso.until_unroll`).
The version `Lasso.until_unroll_cs` states the same result on characteristic sequences, using the unrolled sequence `C^u C^v C^v` of length `p + 2q`.
Analogous statements are proved for `Release`, `Finally`, `Globally`, and `Next` (for which the successor of the last position `p + q - 1` is `p`).

**`UpperBound.lean`**
Proves the separability upper bound for infinite traces: for lists of positive and negative traces such that no positive trace equals a negative one, there is an `LTL` formula accepting exactly the positive ones (`LtlInf.UpperBound`, and `LtlInf.Lasso.UpperBound` for lassos).
Two distinct lassos differ at a position below `max p p' + q * q'` (`Lasso.exists_diff_lt`), so they are distinguished by a formula `X^i x` or `X^i ¬x` with `i` below that bound (`Lasso.distinguish`).
The separating formula is a disjunction over positive examples of conjunctions of such formulas.

### `BoltLean/Boolean/`

**`Basic.lean`**
Defines Boolean formulas in negation normal form (`BoolFormula`) over a set of atomic sets indexed by `Fin n_sets`.
A `Valuation` records membership of an element in each atomic set.
Also defines the domination preorder: `f1.dominates f2` holds when `f1` has no greater weight than `f2` and correctly classifies a superset of the elements that `f2` classifies correctly.

**`Domination.lean`**
Proves the key substitution lemma `domin_replace`: if `f1` dominates `f2`, then replacing any occurrence of `f2` by `f1` in a Boolean formula yields a formula that dominates the original.
This is the formal justification for pruning the candidate family to an antichain during the Boolean Set Cover search.

**`UpperBound.lean`**
Proves the Boolean Set Cover upper bound: `Valuation.exact v` constructs a Boolean formula accepted by exactly the valuation `v`, establishing that a separating formula always exists when the instance is feasible.
