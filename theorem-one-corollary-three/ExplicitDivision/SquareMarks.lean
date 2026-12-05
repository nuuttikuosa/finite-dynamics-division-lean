module

public import Mathlib
public import ExplicitDivision.PermutationClasses

/-! Fixed-point counts for signed cycle sums. They allow cancellation
of each divisor projection even when projections share output periods. -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

def rationalMarks (X : CycleSum ℚ) (m : ℕ) : ℚ :=
  X.sum fun d k => if d ∣ m then (d : ℚ) * k else 0

theorem rationalMarks_fromCycles {I : Type*} (s : Finset I) (len : I → ℕ)
    (coef : I → ℚ) (m : ℕ) :
    rationalMarks (fromCycles s len coef) m =
      ∑ i ∈ s, if len i ∣ m then (len i : ℚ) * coef i else 0 := by
  unfold rationalMarks fromCycles
  rw [← Finsupp.sum_finset_sum_index (fun _ => by split <;> simp)
    (fun _ _ _ => by split <;> simp [mul_add])]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.sum_single_index (by split <;> simp)

theorem rationalMarks_multiply (A X : CycleSum ℚ) (m : ℕ) :
    rationalMarks (multiplyCycles A X) m = rationalMarks A m * rationalMarks X m := by
  rw [multiplyCycles, rationalMarks_fromCycles, Finset.sum_product]
  unfold rationalMarks Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.lcm_dvd_iff]
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [ha, hb]
  have h : (a.gcd b : ℚ) * (a.lcm b : ℚ) = (a : ℚ) * b := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  calc
    (a.lcm b : ℚ) * ((a.gcd b : ℚ) * A a * X b) =
        ((a.gcd b : ℚ) * (a.lcm b : ℚ)) * (A a * X b) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem SquareMarks_private_rationalMarks_eq_divisors (X : CycleSum ℚ) (m : ℕ) (hm : m ≠ 0) :
    rationalMarks X m = ∑ d ∈ m.divisors, (d : ℚ) * X d := by
  classical
  unfold rationalMarks Finsupp.sum
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hm⟩
  · intro d hd hn
    have hX : X d = 0 := by
      by_contra hX
      exact hn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hX,
        (Nat.mem_divisors.mp hd).1⟩)
    simp [hX]

theorem eq_of_rationalMarks_eq {X Y : CycleSum ℚ} (hX : X 0 = 0) (hY : Y 0 = 0)
    (h : ∀ m, rationalMarks X m = rationalMarks Y m) : X = Y := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [hX, hY]
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hdm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩
    specialize h m
    rw [SquareMarks_private_rationalMarks_eq_divisors X m hm, SquareMarks_private_rationalMarks_eq_divisors Y m hm,
      ← Finset.add_sum_erase _ _ hdm, ← Finset.add_sum_erase _ _ hdm] at h
    have he : (∑ d ∈ m.divisors.erase m, (d : ℚ) * X d) =
        ∑ d ∈ m.divisors.erase m, (d : ℚ) * Y d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
      rw [ih d (lt_of_le_of_ne (Nat.le_of_dvd hm' (Nat.mem_divisors.mp hd).1) hne)]
    rw [he] at h
    exact mul_left_cancel₀ (by exact_mod_cast hm) (add_right_cancel h)

theorem multiplyCycles_zero_coeff_of_zero {R : Type*} [Semiring R] {A X : CycleSum R}
    (hA : A 0 = 0) (hX : X 0 = 0) : multiplyCycles A X 0 = 0 := by
  rw [multiplyCycles_apply]
  by_contra h
  obtain ⟨a, ha, b, hb, he⟩ := period_of_nonzero_productCoeff h
  have ha' : a ≠ 0 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp ha hA
  have hb' : b ≠ 0 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hb hX
  exact Nat.lcm_ne_zero ha' hb' he

/-- Equality of products by a positive cycle sum determines the products
by its individual cycles, even if the right factors are signed. -/
theorem projection_eq_of_product_eq {I : Type*} [Fintype I] (a : I → ℕ)
    (ha : ∀ i, 0 < a i) {X Y : CycleSum ℚ} (hX : X 0 = 0) (hY : Y 0 = 0)
    (h : multiplyCycles (fromCycles Finset.univ a (fun _ => (1 : ℚ))) X =
         multiplyCycles (fromCycles Finset.univ a (fun _ => (1 : ℚ))) Y) (i : I) :
    multiplyCycles (Finsupp.single (a i) 1) X =
      multiplyCycles (Finsupp.single (a i) 1) Y := by
  have h0 : (Finsupp.single (a i) (1 : ℚ)) 0 = 0 := by
    simp [Finsupp.single_apply, (ha i).ne']
  refine eq_of_rationalMarks_eq (multiplyCycles_zero_coeff_of_zero h0 hX)
    (multiplyCycles_zero_coeff_of_zero h0 hY) ?_
  intro m
  rw [rationalMarks_multiply, rationalMarks_multiply]
  by_cases hi : a i ∣ m
  · have hpos : 0 < rationalMarks (fromCycles Finset.univ a
          (fun _ => (1 : ℚ))) m := by
      rw [rationalMarks_fromCycles]
      apply lt_of_lt_of_le (b := (a i : ℚ))
      · exact_mod_cast ha i
      · simpa only [if_pos hi, mul_one] using
          (Finset.single_le_sum (f := fun j : I => if a j ∣ m then (a j : ℚ) * 1 else 0)
            (fun j (_ : j ∈ (Finset.univ : Finset I)) => by
            split <;> positivity) (Finset.mem_univ i) :
            (if a i ∣ m then (a i : ℚ) * 1 else 0) ≤
              ∑ j : I, if a j ∣ m then (a j : ℚ) * 1 else 0)
    have hm := congrArg (fun Z => rationalMarks Z m) h
    rw [rationalMarks_multiply, rationalMarks_multiply] at hm
    rw [mul_left_cancel₀ hpos.ne' hm]
  · have hz : rationalMarks (Finsupp.single (a i) 1) m = 0 := by
      unfold rationalMarks
      rw [Finsupp.sum_single_index (by split <;> simp)]
      simp [hi]
    rw [hz, zero_mul, zero_mul]

end ExplicitDivision
