module

public import Mathlib
public import ExplicitDivision.Section3Reduction

@[expose] public section

namespace ExplicitDivision.Section33

open FinitePermutation Section3
open scoped BigOperators

/-- All cycle restrictions in Theorem 1. Distinctness includes multiplicity one. -/
structure CycleRestrictions (A B : CycleSum ℕ) : Prop where
  divisorMultiplicity : ∀ d, A d ≤ 1
  divisorSquarefree : ∀ d, 0 < A d → Squarefree d
  divisorCoprime : ∀ d e, d ≠ e → 0 < A d → 0 < A e → d.Coprime e
  targetSquarefree : ∀ d, 0 < B d → Squarefree d

theorem Section33Restrictions_private_grid_length_coprime {D : ℕ} (G : PrimeGrid D) {i j : Option (Fin D)}
    (h : i ≠ j) : (G.divisorLength i).Coprime (G.divisorLength j) := by
  rcases i with _ | i <;> rcases j with _ | j
  · contradiction
  · exact G.marker_coprime_axis j
  · exact (G.marker_coprime_axis i).symm
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (G.groupPrime i p hp).coprime_iff_not_dvd.mpr
      (G.avoids_other_axis (fun e => h (congrArg some e)) hp)

theorem Section33Restrictions_private_grid_length_dvd_ambient {D : ℕ} (G : PrimeGrid D) (i : Option (Fin D)) :
    G.divisorLength i ∣ G.ambientLength := by
  cases i with
  | none => exact dvd_mul_right _ _
  | some j =>
    exact dvd_trans (Finset.dvd_prod_of_mem G.axisLength (Finset.mem_univ j)) (dvd_mul_left _ _)

theorem Section33Restrictions_private_grid_length_gt_one {D : ℕ} (G : PrimeGrid D) (i : Option (Fin D)) :
    1 < G.divisorLength i := by
  cases i with
  | none => exact G.markerPrime.one_lt
  | some j =>
    obtain ⟨p, hp, _, _, _⟩ := Finset.one_lt_card.mp (G.groupSize j)
    exact (G.groupPrime j p hp).one_lt.trans_le
      (Nat.le_of_dvd (G.axisLength_pos _) (G.prime_dvd_axis hp))

theorem Section33Restrictions_private_grid_length_injective {D : ℕ} (G : PrimeGrid D) :
    Function.Injective G.divisorLength := by
  intro i j h
  by_contra hn
  have hc := Section33Restrictions_private_grid_length_coprime G hn
  rw [h, Nat.coprime_self] at hc
  have hgt := Section33Restrictions_private_grid_length_gt_one G j
  omega

theorem grid_restrictions {D : ℕ} (G : PrimeGrid D) (I : G.Intervals)
    (hf : ∃ x, I.Feasible x) : CycleRestrictions G.divisor I.B := by
  classical
  have hA (d : ℕ) (h : 0 < G.divisor d) : ∃ i, G.divisorLength i = d := by
    have hm : d ∈ (G.divisorOver ℕ).support := by
      rw [G.divisorOver_nat]
      exact Finsupp.mem_support_iff.mpr h.ne'
    obtain ⟨i, _, he⟩ := fromCycles_support _ _ _ hm
    exact ⟨i, he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h : 0 < G.divisor d
    · obtain ⟨i, rfl⟩ := hA d h
      rw [← G.divisorOver_nat, PrimeGrid.divisorOver, fromCycles_apply]
      simp [(Section33Restrictions_private_grid_length_injective G).eq_iff]
    · omega
  · intro d hd
    obtain ⟨i, rfl⟩ := hA d hd
    exact G.ambient_squarefree.squarefree_of_dvd (Section33Restrictions_private_grid_length_dvd_ambient G i)
  · intro d e hde hd he
    obtain ⟨i, rfl⟩ := hA d hd
    obtain ⟨j, rfl⟩ := hA e he
    exact Section33Restrictions_private_grid_length_coprime G (fun h => hde (congrArg G.divisorLength h))
  · intro d hd
    exact G.ambient_squarefree.squarefree_of_dvd (I.B_support hf d hd).1

theorem Section33Restrictions_private_squarefree_six : Squarefree (6 : ℕ) :=
  Nat.squarefree_mul_iff.mpr
    ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

theorem Section33Restrictions_private_emptyClause_restrictions :
    CycleRestrictions emptyClauseA.cycles emptyClauseB.cycles := by
  change CycleRestrictions (ofCycles (cycle 2 + cycle 3)).cycles
    (ofCycles (cycle 2 + Finsupp.single 6 3)).cycles
  rw [cycles_ofCycles _ (by simp [cycle]), cycles_ofCycles _ (by simp [cycle])]
  have hA (d : ℕ) (h : 0 < (cycle 2 + cycle 3) d) : d = 2 ∨ d = 3 := by
    by_contra hn
    push Not at hn
    simp [cycle, Ne.symm hn.1, Ne.symm hn.2] at h
  have hB (d : ℕ) (h : 0 < (cycle 2 + Finsupp.single 6 3 : CycleSum ℕ) d) :
      d = 2 ∨ d = 6 := by
    by_contra hn
    push Not at hn
    simp [cycle, Ne.symm hn.1, Ne.symm hn.2] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h : d = 2
    · simp [h, cycle]
    · simp [cycle, Finsupp.single_apply, Ne.symm h]
      split <;> decide
  · intro d hd
    rcases hA d hd with rfl | rfl
    · exact Nat.prime_two.squarefree
    · exact Nat.prime_three.squarefree
  · intro d e h hd he
    rcases hA d hd with rfl | rfl <;> rcases hA e he with rfl | rfl
    all_goals first | contradiction | decide
  · intro d hd
    rcases hB d hd with rfl | rfl
    · exact Nat.prime_two.squarefree
    · exact Section33Restrictions_private_squarefree_six

theorem Section33Restrictions_private_emptyConjunction_restrictions :
    CycleRestrictions emptyConjunctionA.cycles emptyConjunctionB.cycles := by
  change CycleRestrictions (ofCycles (cycle 2)).cycles (ofCycles (cycle 2)).cycles
  rw [cycles_ofCycles _ (by simp [cycle])]
  have hp (d : ℕ) (h : 0 < cycle 2 d) : d = 2 := by
    by_contra he
    simp [cycle, Ne.symm he] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    simp [cycle, Finsupp.single_apply]
    split <;> decide
  · intro d hd
    rw [hp d hd]
    exact Nat.prime_two.squarefree
  · intro d e h hd he
    exact (h ((hp d hd).trans (hp e he).symm)).elim
  · intro d hd
    rw [hp d hd]
    exact Nat.prime_two.squarefree

theorem reduction_cycle_restrictions {n : ℕ} (F : Formula n) :
    CycleRestrictions (reduce F).A.cycles (reduce F).B.cycles := by
  classical
  by_cases he : [] ∈ F
  · simpa only [reduce, he, dite_true, emptyClause] using Section33Restrictions_private_emptyClause_restrictions
  by_cases hn : addUnused F = []
  · simpa only [reduce, he, hn, dite_true, dite_false, emptyConjunction] using Section33Restrictions_private_emptyConjunction_restrictions
  simp only [reduce, he, hn, dite_false]
  change CycleRestrictions (standardGrid n).divisorPerm.cycles
    (standardIntervals _).targetPerm.cycles
  rw [PrimeGrid.divisorPerm_cycles, PrimeGrid.Intervals.targetPerm_cycles _ ⟨_, standard_half_feasible _⟩]
  exact grid_restrictions _ _ ⟨_, standard_half_feasible _⟩

end ExplicitDivision.Section33
