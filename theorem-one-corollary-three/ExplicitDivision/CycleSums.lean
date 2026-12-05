module

public import Mathlib
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Basic

/-!
# Coefficients of products of cycle sums

The coefficient representation also supports signed and rational intermediate
sums. A permutation's multiplicities are natural numbers with zero coefficient
at length zero.
-/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

abbrev CycleSum (R : Type*) [Zero R] := ℕ →₀ R

/-- The coefficient of length d in the synchronous product of two cycle sums. -/
def productCoeff {R : Type*} [Semiring R] (A X : CycleSum R) (d : ℕ) : R :=
  ∑ a ∈ A.support, ∑ b ∈ X.support,
    if a.lcm b = d then (a.gcd b : R) * A a * X b else 0

/-- In the natural-coefficient product, a positive pair cannot be cancelled. -/
theorem productCoeff_pos_of_pair {A X : CycleSum ℕ} {a b : ℕ}
    (ha : 0 < a) (hA : 0 < A a) (hX : 0 < X b) :
    0 < productCoeff A X (a.lcm b) := by
  have ha_mem : a ∈ A.support := Finsupp.mem_support_iff.mpr (ne_of_gt hA)
  have hb_mem : b ∈ X.support := Finsupp.mem_support_iff.mpr (ne_of_gt hX)
  unfold productCoeff
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a' =>
    ∑ b' ∈ X.support, if a'.lcm b' = a.lcm b then
      a'.gcd b' * A a' * X b' else 0) (fun _ _ => Nat.zero_le _) ha_mem)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun b' =>
    if a.lcm b' = a.lcm b then a.gcd b' * A a * X b' else 0)
    (fun _ _ => Nat.zero_le _) hb_mem)
  simpa using Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) hA) hX

/-- Cancellation can remove output lengths, but cannot introduce them. -/
theorem period_of_nonzero_productCoeff {R : Type*} [Semiring R]
    {A X : CycleSum R} {d : ℕ} (h : productCoeff A X d ≠ 0) :
    ∃ a ∈ A.support, ∃ b ∈ X.support, a.lcm b = d := by
  by_contra hn
  apply h
  unfold productCoeff
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  exact if_neg (fun hd => hn ⟨a, ha, b, hb, hd⟩)

end ExplicitDivision
