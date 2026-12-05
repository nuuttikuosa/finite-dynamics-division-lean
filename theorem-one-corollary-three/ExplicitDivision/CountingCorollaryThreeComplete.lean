module

public import Mathlib
public import ExplicitDivision.CountingThreeFinish
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Parsimonious Cook–Levin in the same Turing-machine model as Theorem 1,
and the unconditional counting corollary. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section3 Section33 Compiler FinitePermutation TheoremOne

def countingThreeCompiler : Program := .seq countingBodyProgram countingFinishProgram

theorem countingThreeCompiler_scanFree : ScanFree countingThreeCompiler :=
  ⟨countingBodyProgram_scanFree,countingFinishProgram_scanFree⟩

theorem countingThreeCompiler_correct_bounded (φ : CNF) :
    let s := bitInputStore (encodeCNF φ)
    let t := countingThreeCompiler.eval s
    let bits := (countingThreeCNF φ).encode
    t 0 = ExplicitDivision.TheoremOne.outputBase ∧ t 1 = bits.length ∧
      BitsFrom t ExplicitDivision.TheoremOne.outputBase bits ∧
      ProgramBoundedIn (countingCompilerBudget (encodeCNF φ).length) s countingThreeCompiler := by
  let L := (encodeCNF φ).length
  let B := countingCompilerBudget L
  let s := bitInputStore (encodeCNF φ)
  let t := countingBodyProgram.eval s
  have hh := countingBodyProgram_correct_bounded φ
  have hB : 1 ≤ B := by unfold B countingCompilerBudget; omega
  have hL : L ≤ B := by unfold B countingCompilerBudget; omega
  have ht := program_eval_storeValuesLe s countingBodyProgram hB
    (storeValuesLe_bitInputStore _ hB hL) hh.2 countingBodyProgram_scanFree
  have he := countingFinishProgram_correct_bounded φ t hh.1 ht
  simp only [countingThreeCompiler,eval_seq]
  exact ⟨he.1,he.2.1,he.2.2.1,⟨hh.2,he.2.2.2⟩⟩

noncomputable def countingOutputPoly : Polynomial ℕ :=
  Polynomial.C 64 * (Polynomial.X+1)^2

noncomputable def countingCompilerPoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 384 + countingOutputPoly + countingOutputPoly

theorem countingCompilerBudget_le (L : ℕ) :
    countingCompilerBudget L ≤ countingCompilerPoly.eval L := by
  simp [countingCompilerBudget,assembleBase,blocksBase,maxCountingPayload,countingCompilerPoly,countingOutputPoly]
  omega

theorem countingThreeCNF_computable :
    Nonempty (TM0ComputableInPolyTime encodeCNF ValidThreeCNF.encode countingThreeCNF) := by
  let d := BoundedWhileDecider.ofProgramBoundedIn encodeCNF countingThreeCompiler 0
    countingCompilerBudget countingCompilerPoly countingCompilerBudget_le
    countingThreeCompiler_scanFree (fun φ => (countingThreeCompiler_correct_bounded φ).2.2.2)
  refine ⟨TM0ComputableInPolyTime.of_forwardBitProducer d ExplicitDivision.TheoremOne.outputBase
    countingOutputPoly (fun φ => (countingThreeCompiler_correct_bounded φ).1)
    (fun φ => (countingThreeCompiler_correct_bounded φ).2.1)
    (fun φ => (countingThreeCompiler_correct_bounded φ).2.2.1) ?_ ?_ ?_⟩
  · intro φ
    simpa [countingOutputPoly,countingBase] using encodeCountingThreeCNF_length_le φ
  · intro φ
    rw [ValidThreeCNF.encode_eq]
    exact encodeThreeCNF_ends_true _
  · intro φ
    rw [countingEncoding_parts]
    simp [NPComplete.BitEncoding.encodeNat_length]
    omega

theorem parsimoniousCookLevin {α : Type} (enc : α → List Bool) (C : α → ℕ)
    (h : InSharpP enc C) : Nonempty (ParsimoniousReduction enc ValidThreeCNF.encode C countThreeSAT) :=
  countingThreeCNF_sharpPHard_of_machine countingThreeCNF_computable α enc C h

theorem threeSAT_sharpPHard : SharpPHard ValidThreeCNF.encode countThreeSAT :=
  countingThreeCNF_sharpPHard_of_machine countingThreeCNF_computable

theorem countPermutationQuotients_sharpPComplete :
    SharpPComplete PermutationInstance.encode countPermutationQuotients :=
  corollaryThree_of_source threeSAT_sharpPHard

theorem countingDivision_restricted_reduction {α : Type} (enc : α → List Bool) (C : α → ℕ)
    (h : InSharpP enc C) :
    ∃ r : ParsimoniousReduction enc PermutationInstance.encode C countPermutationQuotients,
      ∀ x, let p := r.map x
        ExplicitDivision.Section33.CycleRestrictions p.divisor.cycles p.target.cycles ∧
          Nonempty (QuotientClasses p.divisor (sumPermutation p.target p.target)) := by
  obtain ⟨r⟩ := parsimoniousCookLevin enc C h
  exact ⟨r.trans threeSAT_parsimoniousDivision,fun x => parsimonious_output_restrictions (r.map x)⟩

end ExplicitDivision.Counting


