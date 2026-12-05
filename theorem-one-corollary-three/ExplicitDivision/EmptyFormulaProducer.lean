module

public import Mathlib
public import ExplicitDivision.TheoremOneMachineLink
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! The zero-variable input is the empty conjunction. Its fixed pair of
2-cycles is generated through the same successor-table writer. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler

def emptyConjunctionInstance : Instance :=
  ⟨writeCycles [2],writeCycles [2],by decide,by decide⟩

theorem emptyVariables_clauses_nil (f : ValidThreeCNF) (h : f.val.numVars = 0) :
    f.val.clauses = [] := by
  by_contra hn
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ hn
  have hl := f.property c hc c.l1 (by simp [ThreeClause.literals])
  omega

theorem EmptyFormulaProducer_private_instance_eq_of_tablePair (p q : Instance) (h : (p.A,p.B) = (q.A,q.B)) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

theorem compiledInstance_emptyVariables (f : ValidThreeCNF) (h : f.val.numVars = 0) :
    compiledInstance f = emptyConjunctionInstance := by
  have hc : f.val.clauses = [] := emptyVariables_clauses_nil f h
  have hF : NPCompleteFormula.formula f = [] := by simp [NPCompleteFormula.formula,hc]
  have hExtended : addUnused (NPCompleteFormula.formula f) = [] := by
    rw [hF]
    have hL : List.finRange f.val.numVars = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [h]
    simp [addUnused,hL]
  have hPlan : compileFormula (NPCompleteFormula.formula f) = .fixed [2] [2] := by
    simp only [compileFormula,dif_neg (validThreeCNF_noEmptyClause f),dif_pos hExtended]
  exact EmptyFormulaProducer_private_instance_eq_of_tablePair _ _
    ((compiledInstance_tables f).trans (congrArg FormulaPlan.write hPlan))

def setupEmptyConjunction : Program :=
  .seq (.assign 45 (.const 96))
    (.seq (.assign 46 (.const 1))
      (.seq (.assign 53 (.const 98))
        (.seq (.assign 54 (.const 1))
          (.seq (.assign 47 (.const 100))
            (.seq (.assign 26 (.const 110))
              (.seq (.assign 27 (.const 128))
                (.seq (.assign 34 (.const 3))
                  (.seq (.assign 96 (.const 2))
                    (.seq (.assign 97 (.const 1))
                      (.seq (.assign 98 (.const 2)) (.assign 99 (.const 1))))))))))))

def emitEmptyConjunction : Program := .seq setupEmptyConjunction expandAndPublish

theorem emitEmptyConjunction_scanFree : ScanFree emitEmptyConjunction :=
  ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩,
    expandAndPublish_scanFree⟩

theorem emitEmptyConjunction_correct_bounded (B : ℕ) (s : Store)
    (hB : 256 ≤ B) (hS : StoreValuesLe B s) :
    let t := emitEmptyConjunction.eval s
    t 0 = outputBase ∧ t 1 = emptyConjunctionInstance.encode.length ∧
      BitsFrom t outputBase emptyConjunctionInstance.encode ∧
      ProgramBoundedIn B s emitEmptyConjunction := by
  let t := setupEmptyConjunction.eval s
  let cs : List (ℕ × ℕ) := [(2,1)]
  have htB : ProgramBoundedIn B s setupEmptyConjunction := by
    bounded_simp [setupEmptyConjunction]
    omega
  have htS := program_eval_storeValuesLe s setupEmptyConjunction (by omega) hS htB (by
    exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩)
  have h45 : t 45 = 96 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h46 : t 46 = 1 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h53 : t 53 = 98 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h54 : t 54 = 1 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h47 : t 47 = 100 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h26 : t 26 = 110 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h27 : t 27 = 128 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h34 : t 34 = 3 := by simp [t,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have hD (r : ℕ) (hr : r = 96 ∨ r = 98) : DescriptorData t r cs := by
    intro i hi
    have hlt : i < 2 := hi
    rcases hr with rfl|rfl <;> interval_cases i <;>
      simp [t,cs,setupEmptyConjunction,eval_seq,eval_assign,Expr.eval,writeReg_diff,descriptorWords]
  have hBits : emptyConjunctionInstance.encode.length ≤ 64 := by decide
  have hWords : tableWords emptyConjunctionInstance = [2,1,0,2,1,0] := by decide
  have hWidth : ∀ a ∈ tableWords emptyConjunctionInstance, a.size ≤ t 34 := by
    intro a ha
    rw [hWords] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hv : a = 2 ∨ a = 1 ∨ a = 0 := by tauto
    rw [h34]
    rcases hv with rfl|rfl|rfl <;> decide
  have hw := expandAndPublish_correct_bounded B t cs cs emptyConjunctionInstance htS
    (by omega) (by omega) (by rw [h45,h47]; decide) (by rw [h53,h47]; decide)
    (by rw [h46]; rfl) (by rw [h54]; rfl) (hD _ (Or.inl h45)) (hD _ (Or.inr h53))
    rfl rfl (by rw [h47,h26]; decide)
    hWidth
    (by omega) (by rw [h27]; decide)
    (by rw [h27]; omega)
  simp only [emitEmptyConjunction,eval_seq,programBoundedIn_seq_iff]
  exact ⟨hw.1,hw.2.1,hw.2.2.1,htB,hw.2.2.2⟩

theorem emitEmptyConjunction_onInput (f : ValidThreeCNF) (hn : f.val.numVars = 0) :
    let t := emitEmptyConjunction.eval (bitInputStore f.encode)
    t 0 = outputBase ∧ t 1 = (compiledInstance f).encode.length ∧
      BitsFrom t outputBase (compiledInstance f).encode ∧
      ProgramBoundedIn (256+f.encode.length) (bitInputStore f.encode) emitEmptyConjunction := by
  have hs : StoreValuesLe (256+f.encode.length) (bitInputStore f.encode) :=
    storeValuesLe_bitInputStore _ (by omega) (by omega)
  rw [compiledInstance_emptyVariables f hn]
  exact emitEmptyConjunction_correct_bounded _ _ (by omega) hs

end ExplicitDivision.TheoremOne
