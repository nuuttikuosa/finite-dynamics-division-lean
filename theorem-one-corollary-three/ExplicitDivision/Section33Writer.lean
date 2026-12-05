module

public import Mathlib
public import ExplicitDivision.Section33Explicit
public import ExplicitDivision.Section33Coefficients

@[expose] public section

namespace ExplicitDivision.Section33

open FinitePermutation Section3
open scoped BigOperators

/-- Input to the executable arithmetic and writing stage. A signed term is
a length with its multiplicity in the zero-array expansion. -/
structure NumericalPlan where
  divisor : List ℕ
  signedTerms : List (ℕ × ℤ)
  periodLimit : ℕ

def NumericalPlan.coefficient (P : NumericalPlan) (d : ℕ) : ℤ :=
  (P.divisor.map fun a =>
    (P.signedTerms.map fun t => (pairCoeff a t.1 d : ℤ) * t.2).sum).sum

def collectCycles (count : ℕ → ℕ) (limit : ℕ) : List ℕ :=
  (List.range limit).flatMap (fun d => List.replicate (count d) d)

theorem collectCycles_bag (count : ℕ → ℕ) (limit d : ℕ) :
    cycleBag (collectCycles count limit) d = if d < limit then count d else 0 := by
  rw [cycleBag_apply]
  induction limit with
  | zero => simp [collectCycles]
  | succ limit ih =>
    simp only [collectCycles, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.count_append, List.count_replicate, beq_iff_eq] at ih ⊢
    rw [ih]
    by_cases h : d < limit
    · simp [h, show limit ≠ d by omega, show d < limit + 1 by omega]
    · by_cases he : d = limit
      · simp [he]
      · simp [h, Ne.symm he, show ¬ d < limit + 1 by omega]

def NumericalPlan.targetCycles (P : NumericalPlan) : List ℕ :=
  collectCycles (fun d => (P.coefficient d).toNat) P.periodLimit

def NumericalPlan.write (P : NumericalPlan) : SuccessorTable × SuccessorTable :=
  (writeCycles P.divisor, writeCycles P.targetCycles)

theorem Section33Writer_private_list_sum_finset {ι R : Type} [AddCommMonoid R] (s : Finset ι) (f : ι → R) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  change (↑(s.val.toList.map f) : Multiset R).sum = (s.val.map f).sum
  rw [← Multiset.map_coe, Multiset.coe_toList]

/-- The arithmetic plan specified by a Lemma 2 grid. This specification
extracts finite data classically; `NumericalPlan.write` itself is executable. -/
noncomputable def gridPlan {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (bound : ℕ) :
    NumericalPlan where
  divisor := (Finset.univ : Finset (Option (Fin D))).toList.map G.divisorLength
  signedTerms := (Finset.univ : Finset G.TaggedFace).toList.map fun t =>
    (G.period t, zeroMultiplier G.marker (G.freeCount t.2) (I.lower t.2) (I.upper t.2) t.1)
  periodLimit := bound

theorem gridPlan_coefficient {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (bound d : ℕ) :
    (gridPlan I bound).coefficient d = I.signedTarget d := by
  have he : ((gridPlan I bound).coefficient d : ℚ) = (I.signedTarget d : ℚ) := by
    rw [I.cast_signedTarget, PrimeGrid.Intervals.target, PrimeGrid.Intervals.Y,
      PrimeGrid.assemble, PrimeGrid.divisorOver, productCoeff_fromCycles]
    simp only [mul_one, NumericalPlan.coefficient, gridPlan, List.map_map, Function.comp_def,
      Section33Writer_private_list_sum_finset, Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_zeroMultiplier]
  exact_mod_cast he

theorem Section33Writer_private_list_count_eq_sum (xs : List ℕ) (d : ℕ) :
    xs.count d = (xs.map (fun a => if a = d then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : a = d <;> simp [h, Nat.add_comm]

theorem gridPlan_divisor_bag {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (bound : ℕ) :
    cycleBag (gridPlan I bound).divisor = G.divisor := by
  ext d
  rw [← G.divisorOver_nat, PrimeGrid.divisorOver, fromCycles_apply, cycleBag_apply, Section33Writer_private_list_count_eq_sum]
  simp [gridPlan, Function.comp_def]

theorem gridPlan_target_bag {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (bound : ℕ)
    (hf : ∃ x, I.Feasible x) (hbound : ∀ d, 0 < I.B d → d < bound) :
    cycleBag (gridPlan I bound).targetCycles = I.B := by
  ext d
  rw [NumericalPlan.targetCycles, collectCycles_bag, gridPlan_coefficient]
  change (if d < bound then (I.signedTarget d).toNat else 0) = I.B d
  by_cases hd : d < bound
  · rw [if_pos hd]
    have he : (I.signedTarget d : ℚ) = (I.B d : ℚ) :=
      (I.cast_signedTarget d).trans (I.cast_B hf d).symm
    have hh : I.signedTarget d = (I.B d : ℤ) := by exact_mod_cast he
    rw [hh]
    simp
  · rw [if_neg hd]
    by_contra hn
    exact hd (hbound d (Nat.pos_of_ne_zero (Ne.symm hn)))

theorem gridPlan_tables_iso {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (bound : ℕ)
    (hf : ∃ x, I.Feasible x) (hbound : ∀ d, 0 < I.B d → d < bound) :
    Nonempty (Iso (writeCycles_asPermutation (gridPlan I bound).divisor) G.divisorPerm) ∧
    Nonempty (Iso (writeCycles_asPermutation (gridPlan I bound).targetCycles) I.targetPerm) := by
  have hp (xs : List ℕ) (h : cycleBag xs 0 = 0) : ∀ d ∈ xs, 0 < d := by
    intro d hd
    by_contra hn
    have hz : d = 0 := by omega
    subst d
    rw [cycleBag_apply, List.count_eq_zero] at h
    exact h hd
  refine ⟨writeCycles_correct _ ?_ _ (gridPlan_divisor_bag I bound),
    writeCycles_correct _ ?_ _ (gridPlan_target_bag I bound hf hbound)⟩
  · apply hp
    rw [gridPlan_divisor_bag, G.divisor_zero_length]
  · apply hp
    rw [gridPlan_target_bag I bound hf hbound, I.target_zero_length hf]

theorem standard_period_limit (n : ℕ) (F : List (Triple n)) (d : ℕ)
    (hd : 0 < (standardIntervals F).B d) : d < scale n ^ 97 + 1 := by
  let G := standardGrid n
  let I := standardIntervals F
  have hf : ∃ x, I.Feasible x := ⟨_, standard_half_feasible F⟩
  have he : productCoeff (G.divisorOver ℚ) (I.Y 0) d ≠ 0 := by
    change I.target d ≠ 0
    rw [← I.cast_B hf]
    exact ne_of_gt (by exact_mod_cast hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := period_of_nonzero_productCoeff he
  obtain ⟨i, _, rfl⟩ := fromCycles_support _ _ _ ha
  obtain ⟨t, rfl⟩ := G.assemble_support _ hb
  exact Nat.lt_succ_of_le (output_period_le n i t)

/-- The published Section 3 grid supplies an unconditional valid arithmetic
plan, with a polynomial scan limit. The computation of the plan from an
encoded clause list is a separate refinement. -/
theorem standard_writer_iso (n : ℕ) (F : List (Triple n)) :
    let P := gridPlan (standardIntervals F) (scale n ^ 97 + 1)
    Nonempty (Iso (writeCycles_asPermutation P.divisor) (standardGrid n).divisorPerm) ∧
    Nonempty (Iso (writeCycles_asPermutation P.targetCycles) (standardIntervals F).targetPerm) :=
  gridPlan_tables_iso _ _ ⟨_, standard_half_feasible F⟩ (standard_period_limit n F)

end ExplicitDivision.Section33
