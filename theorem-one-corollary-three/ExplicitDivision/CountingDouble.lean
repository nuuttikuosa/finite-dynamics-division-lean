module

public import Mathlib
public import ExplicitDivision.CountingDivision
public import ExplicitDivision.Section3Half

/-! All outputs of the reduction have a quotient over the doubled target. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 Compiler FinitePermutation TheoremOne
open NPComplete.SAT

theorem CountingDouble_private_fixedConjunction_double :
    multiplyCycles (cycle 2) (Finsupp.single 1 2) = cycle 2+cycle 2 := by
  ext d
  rw [multiplyCycles_apply,productCoeff_sum]
  simp only [cycle,Finsupp.sum_single_index, Finsupp.add_apply,Finsupp.single_apply, Nat.cast_id,
    pairCoeff,Nat.lcm_one_right,Nat.gcd_one_right,mul_one,one_mul]
  split <;> simp [*]

theorem reduction_double_cycles {n : ℕ} (F : Formula n) :
    ∃ Q : CycleSum ℕ, Q 0 = 0 ∧
      multiplyCycles (reduce F).A.cycles Q = (reduce F).B.cycles+(reduce F).B.cycles := by
  classical
  by_cases he : [] ∈ F
  · have hA : (cycle 2 + cycle 3 : CycleSum ℕ) 0 = 0 := by simp [cycle]
    have hB : (cycle 2 + Finsupp.single 6 3 : CycleSum ℕ) 0 = 0 := by simp [cycle]
    refine ⟨cycle 2+cycle 6,by simp [cycle],?_⟩
    simpa only [reduce,he,dite_true,emptyClause,emptyClauseA,emptyClauseB,cycles_ofCycles _ hA,
      cycles_ofCycles _ hB] using emptyClause_double
  · by_cases hn : addUnused F = []
    · have h0 : cycle 2 0 = 0 := by simp [cycle]
      refine ⟨Finsupp.single 1 2,by simp,?_⟩
      simpa only [reduce,he,hn,dite_true,dite_false,emptyConjunction,emptyConjunctionA,
        emptyConjunctionB,cycles_ofCycles _ h0] using CountingDouble_private_fixedConjunction_double
    · have hv : 0 < n := no_nonempty_clause_without_variables hn
        (fun h => he ((addUnused_empty_iff F).mp h))
      let F' := (addUnused F).map (pad (fallback hv))
      let a := standardAddresses n
      refine ⟨a.halfQuotient F',a.halfQuotient_zero F',?_⟩
      have hh := a.halfQuotient_double F'
      simp only [reduce,he,hn,dite_false]
      change multiplyCycles (standardGrid n).divisorPerm.cycles (a.halfQuotient F') =
        (standardIntervals F').targetPerm.cycles+(standardIntervals F').targetPerm.cycles
      rw [PrimeGrid.divisorPerm_cycles,PrimeGrid.Intervals.targetPerm_cycles _
        ⟨_,standard_half_feasible F'⟩]
      exact hh

theorem compiledPermutation_divides_double (f : ValidThreeCNF) :
    Nonempty (QuotientClasses (compiledPermutationInstance f).divisor
      (sumPermutation (compiledPermutationInstance f).target (compiledPermutationInstance f).target)) := by
  let F := NPCompleteFormula.formula f
  let ls := (compileFormula F).cycleLists
  obtain ⟨⟨a⟩,⟨b⟩⟩ := compileFormula_iso F
  let ia := (writtenPermutationIso ls.1 (compiledInstance_isPermutation f).1).trans a
  let ib := (writtenPermutationIso ls.2 (compiledInstance_isPermutation f).2).trans b
  obtain ⟨Q,h0,hq⟩ := reduction_double_cycles F
  have ha : (compiledPermutationInstance f).divisor.cycles = (reduce F).A.cycles := cycles_iso ia
  have hb : (compiledPermutationInstance f).target.cycles = (reduce F).B.cycles := cycles_iso ib
  refine ⟨⟨classOf (ofCycles Q),?_⟩⟩
  apply classEquiv.injective
  apply Subtype.ext
  simpa [sumPermutation_cycles,cycles_ofCycles _ h0,ha,hb] using hq

end ExplicitDivision.Counting
