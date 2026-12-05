module

public import Mathlib
public import ExplicitDivision.Size
public import Mathlib.NumberTheory.Divisors

/-! Fixed-point counts of iterates determine a natural cycle sum. -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

def marks (X : CycleSum ℕ) (m : ℕ) : ℕ :=
  X.sum fun d k => if d ∣ m then d * k else 0

theorem marks_zero (X : CycleSum ℕ) : marks X 0 = stateCount X := by
  simp [marks, stateCount]

theorem marks_fromCycles {I : Type*} (s : Finset I) (len : I → ℕ)
    (coef : I → ℕ) (m : ℕ) :
    marks (fromCycles s len coef) m =
      ∑ i ∈ s, if len i ∣ m then len i * coef i else 0 := by
  unfold marks fromCycles
  rw [← Finsupp.sum_finset_sum_index (fun _ => by split <;> simp)
    (fun _ _ _ => by split <;> simp [mul_add])]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.sum_single_index (by split <;> simp)

theorem marks_multiply (A X : CycleSum ℕ) (m : ℕ) :
    marks (multiplyCycles A X) m = marks A m * marks X m := by
  rw [multiplyCycles, marks_fromCycles, Finset.sum_product]
  unfold marks Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.lcm_dvd_iff, Nat.cast_id]
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [ha, hb]
  calc
    a.lcm b * (a.gcd b * A a * X b) = (a.gcd b * a.lcm b) * (A a * X b) := by ac_rfl
    _ = _ := by rw [Nat.gcd_mul_lcm]; ac_rfl

theorem Marks_private_marks_eq_divisors (X : CycleSum ℕ) (m : ℕ) (hm : m ≠ 0) :
    marks X m = ∑ d ∈ m.divisors, d * X d := by
  classical
  unfold marks Finsupp.sum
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

theorem eq_of_marks_eq {X Y : CycleSum ℕ} (hX : X 0 = 0) (hY : Y 0 = 0)
    (h : ∀ m, marks X m = marks Y m) : X = Y := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [hX, hY]
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hdm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩
    specialize h m
    rw [Marks_private_marks_eq_divisors X m hm, Marks_private_marks_eq_divisors Y m hm,
      ← Finset.add_sum_erase _ _ hdm, ← Finset.add_sum_erase _ _ hdm] at h
    have he : (∑ d ∈ m.divisors.erase m, d * X d) =
        ∑ d ∈ m.divisors.erase m, d * Y d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
      rw [ih d (lt_of_le_of_ne (Nat.le_of_dvd hm' (Nat.mem_divisors.mp hd).1) hne)]
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left hm' (add_right_cancel h)

theorem multiplyCycles_zero_coeff {A X : CycleSum ℕ} (hA : A 0 = 0) (hX : X 0 = 0) :
    multiplyCycles A X 0 = 0 := by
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

end ExplicitDivision
