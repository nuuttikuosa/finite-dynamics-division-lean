module

public import Mathlib
public import ExplicitDivision.CycleSums
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

/-! Coefficient identities for sums of cycles, including signed sums. -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

def pairCoeff (a b n : ℕ) : ℕ := if a.lcm b = n then a.gcd b else 0

noncomputable def fromCycles {I R : Type*} [AddCommMonoid R]
    (s : Finset I) (len : I → ℕ) (coef : I → R) : CycleSum R :=
  ∑ i ∈ s, Finsupp.single (len i) (coef i)

theorem fromCycles_apply {I R : Type*} [AddCommMonoid R] (s : Finset I)
    (len : I → ℕ) (coef : I → R) (n : ℕ) :
    fromCycles s len coef n = ∑ i ∈ s, if len i = n then coef i else 0 := by
  simp [fromCycles, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem fromCycles_support {I R : Type*} [AddCommMonoid R] (s : Finset I)
    (len : I → ℕ) (coef : I → R) {n : ℕ}
    (hn : n ∈ (fromCycles s len coef).support) : ∃ i ∈ s, len i = n := by
  by_contra h
  apply Finsupp.mem_support_iff.mp hn
  rw [fromCycles_apply]
  exact Finset.sum_eq_zero fun i hi => if_neg (fun he => h ⟨i, hi, he⟩)

theorem productCoeff_sum {R : Type*} [Semiring R] (A X : CycleSum R) (n : ℕ) :
    productCoeff A X n =
      A.sum (fun a u => X.sum (fun b v => (pairCoeff a b n : R) * u * v)) := by
  unfold productCoeff Finsupp.sum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a.lcm b = n <;> simp [pairCoeff, h]

theorem productCoeff_fromCycles {I J R : Type*} [Semiring R]
    (s : Finset I) (t : Finset J) (a : I → ℕ) (b : J → ℕ)
    (u : I → R) (v : J → R) (n : ℕ) :
    productCoeff (fromCycles s a u) (fromCycles t b v) n =
      ∑ i ∈ s, ∑ j ∈ t, (pairCoeff (a i) (b j) n : R) * u i * v j := by
  rw [productCoeff_sum]
  unfold fromCycles
  rw [← Finsupp.sum_finset_sum_index (fun _ => by simp [Finsupp.sum])
    (fun _ _ _ => by simp [Finsupp.sum, mul_add, add_mul, Finset.sum_add_distrib])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  rw [← Finsupp.sum_finset_sum_index (fun _ => by simp)
    (fun _ _ _ => by simp [mul_add])]
  exact Finset.sum_congr rfl fun j _ => Finsupp.sum_single_index (by simp)

noncomputable def mapCoeffs {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (X : CycleSum R) : CycleSum S :=
  Finsupp.mapRange f f.map_zero X

@[simp] theorem mapCoeffs_apply {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (X : CycleSum R) (n : ℕ) :
    mapCoeffs f X n = f (X n) := rfl

theorem productCoeff_mapCoeffs {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (A X : CycleSum R) (n : ℕ) :
    productCoeff (mapCoeffs f A) (mapCoeffs f X) n = f (productCoeff A X n) := by
  simp only [productCoeff, map_sum]
  have support_eq (Y : CycleSum R) : (mapCoeffs f Y).support = Y.support := by
    ext t
    simp only [Finsupp.mem_support_iff, mapCoeffs_apply, ← f.map_zero]
    exact not_congr ⟨fun h => hf h, fun h => congrArg f h⟩
  rw [support_eq, support_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp

theorem mapCoeffs_fromCycles {I R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (s : Finset I) (len : I → ℕ) (coef : I → R) :
    mapCoeffs f (fromCycles s len coef) = fromCycles s len (fun i => f (coef i)) := by
  ext n
  simp only [mapCoeffs_apply, fromCycles_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

noncomputable def multiplyCycles {R : Type*} [Semiring R] (A X : CycleSum R) :
    CycleSum R :=
  fromCycles (A.support ×ˢ X.support) (fun t => t.1.lcm t.2)
    (fun t => (t.1.gcd t.2 : R) * A t.1 * X t.2)

theorem multiplyCycles_apply {R : Type*} [Semiring R] (A X : CycleSum R) (n : ℕ) :
    multiplyCycles A X n = productCoeff A X n := by
  rw [multiplyCycles, fromCycles_apply, Finset.sum_product]
  rfl

theorem productCoeff_nonnegative (A X : CycleSum ℚ) (n : ℕ)
    (hA : ∀ a, 0 ≤ A a) (hX : ∀ b, 0 ≤ X b) :
    0 ≤ productCoeff A X n := by
  unfold productCoeff
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split
  · have hg : (0 : ℚ) ≤ (a.gcd b : ℚ) := by exact_mod_cast Nat.zero_le (a.gcd b)
    exact mul_nonneg (mul_nonneg hg (hA a)) (hX b)
  · exact le_rfl

end ExplicitDivision
