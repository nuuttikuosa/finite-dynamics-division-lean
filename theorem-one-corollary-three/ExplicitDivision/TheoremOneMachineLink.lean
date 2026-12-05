module

public import Mathlib
public import NPComplete
public import ExplicitDivision.DivisionInNP
public import ExplicitDivision.FaceRowsToBits

/-! The final machine-level lemma is parametrized by the proof that a
bounded-while producer publishes the tables of the existing reduction. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT NPComplete.CookLevin
open Section3 Section33 Compiler

def regularTriples (f : ValidThreeCNF) (hn : 0 < f.val.numVars) : List (Triple f.val.numVars) :=
  (addUnused (NPCompleteFormula.formula f)).map (pad (fallback hn))

theorem validThreeCNF_noEmptyClause (f : ValidThreeCNF) :
    [] ∉ NPCompleteFormula.formula f := by
  intro h
  obtain ⟨⟨c,hc⟩,_,he⟩ := List.mem_map.mp h
  have hl := congrArg List.length he
  simp [NPCompleteFormula.clause,ThreeClause.literals] at hl

theorem regularFormulaPlan (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    compileFormula (NPCompleteFormula.formula f) = .grid (compileTriples (regularTriples f hn)) := by
  have h0 := validThreeCNF_noEmptyClause f
  have h1 : addUnused (NPCompleteFormula.formula f) ≠ [] :=
    fun h => (Nat.ne_of_gt hn) (no_variables_of_addUnused_nil _ h)
  simp only [compileFormula,dif_neg h0,dif_neg h1,regularTriples]

theorem compiledInstance_tables (f : ValidThreeCNF) :
    ((compiledInstance f).A, (compiledInstance f).B) =
      (compileFormula (NPCompleteFormula.formula f)).write := rfl

theorem compiledInstance_grid_tables (f : ValidThreeCNF) (P : NumericalPlan)
    (hPlan : compileFormula (NPCompleteFormula.formula f) = .grid P) :
    (compiledInstance f).A = writeCycles P.divisor ∧
      (compiledInstance f).B = writeCycles P.targetCycles := by
  have h : ((compiledInstance f).A,(compiledInstance f).B) =
      (writeCycles P.divisor,writeCycles P.targetCycles) := by
    rw [compiledInstance_tables f,hPlan]
    rfl
  exact Prod.mk.inj h

structure VerifiedTableProducer (p : Program) (B : ℕ → ℕ) (q : Polynomial ℕ) : Prop where
  scanFree : ScanFree p
  polynomialBound : ∀ L, B L ≤ q.eval L
  executionBound : ∀ f : ValidThreeCNF,
    ProgramBoundedIn (B f.encode.length) (bitInputStore f.encode) p
  publish : ∀ f : ValidThreeCNF, let t := p.eval (bitInputStore f.encode)
    t 0 = outputBase ∧ t 1 = (compiledInstance f).encode.length ∧
      BitsFrom t outputBase (compiledInstance f).encode

noncomputable def theoremOneReduction_of_verifiedTableProducer (p : Program) (B : ℕ → ℕ)
    (q : Polynomial ℕ) (h : VerifiedTableProducer p B q) :
    PolyTimeReduction ValidThreeCNF.encode Instance.encode (ThreeSAT ∘ Subtype.val) Instance.language := by
  let d := BoundedWhileDecider.ofProgramBoundedIn ValidThreeCNF.encode p 0 B q
    h.polynomialBound h.scanFree h.executionBound
  exact PolyTimeReduction.of_forwardBitProducer
    (f := compiledInstance) d outputBase outputLengthPolynomial
    (fun f => (h.publish f).1) (fun f => (h.publish f).2.1)
    (fun f => (h.publish f).2.2) compiledInstance_outputLength
    (fun f => instanceEncode_ends (compiledInstance f))
    (fun f => instanceEncode_length (compiledInstance f))
    (fun f => (compiledInstance_correct f).symm)

theorem explicitDivision_NPComplete_of_verifiedTableProducer (p : Program) (B : ℕ → ℕ)
    (q : Polynomial ℕ) (h : VerifiedTableProducer p B q) :
    NPComplete Instance.encode Instance.language :=
  NPComplete.of_threeSAT explicitDivision_inNP
    (theoremOneReduction_of_verifiedTableProducer p B q h)

end ExplicitDivision.TheoremOne
