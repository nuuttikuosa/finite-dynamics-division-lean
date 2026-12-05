module

public import Mathlib
public import ExplicitDivision.FaceRowsHandoff
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Lay out the signed terms, histogram, target descriptors, and encoder
after the completed face rows. The caller supplies the period limit and
the two polynomial size reserves in registers 54, 50, and 51. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

def layoutFaceBackend : Program :=
  .seq (.assign 60 (.add (.reg 92) (.mul (.const 4) (.reg 94))))
    (.seq (.assign 41 (.add (.reg 60) (.mul (.const 6) (.reg 94))))
      (.seq (.assign 53 (.add (.reg 41) (.mul (.const 2) (.reg 54))))
        (.seq (.assign 47 (.add (.reg 53) (.mul (.const 2) (.reg 54))))
          (.seq (.assign 26 (.add (.reg 47) (.reg 50)))
            (.seq (.assign 34 (.reg 50))
              (.assign 27 (.add (.add (.reg 26) (.reg 34))
                (.add (.const outputBase) (.reg 51)))))))))

theorem layoutFaceBackend_scanFree : ScanFree layoutFaceBackend :=
  ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

abbrev LayoutBackendKeeps (r : ℕ) : Prop :=
  r ≠ 60 ∧ r ≠ 41 ∧ r ≠ 53 ∧ r ≠ 47 ∧ r ≠ 26 ∧ r ≠ 34 ∧ r ≠ 27

def faceBackendEnd (s : Store) : ℕ :=
  s 92+4*s 94+6*s 94+2*s 54+2*s 54+s 50+s 50+(outputBase+s 51)+s 51+1

set_option maxHeartbeats 1300000 in
theorem layoutFaceBackend_correct_bounded (B M : ℕ) (s : Store) (P : NumericalPlan)
    (xs : List FaceRow) (p : Instance)
    (hS : StoreValuesLe B s) (hBase : 95 < s 92) (hCount : s 94 = xs.length)
    (hRows : FaceRowData s (s 92) xs)
    (hValues : ∀ x ∈ xs, 2*x.period ≤ B ∧ 2*x.lower ≤ B ∧ 2*x.upper ≤ B)
    (hTerms : termsOfFaceRows xs = P.signedTerms.map SignedCycleTerm.ofInteger)
    (hNonnegative : ∀ d, 0 ≤ P.coefficient d)
    (hA : p.A = writeCycles P.divisor) (hTable : p.B = writeCycles P.targetCycles)
    (hDivBase : 95 < s 61) (hDivEnd : s 61+P.divisor.length ≤ s 92+4*s 94)
    (hDescBase : 95 < s 45) (hDescEnd : s 45+2*P.divisor.length ≤ s 92+4*s 94)
    (hDiv : DivisorData s (s 61) P.divisor)
    (hDesc : DescriptorData s (s 45) (P.divisor.map fun a => (a,1)))
    (hDivCount : s 59 = P.divisor.length) (hDescCount : s 46 = P.divisor.length)
    (hFit : ∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger, TermFit B a P.periodLimit M x)
    (hContribution : P.divisor.length*(P.signedTerms.length*M) ≤ B)
    (hPeriod : s 54 = P.periodLimit) (hWords : (tableWords p).length ≤ s 50)
    (hWidth : ∀ d ∈ tableWords p, d.size ≤ s 50)
    (hOutput : p.encode.length ≤ s 51) (hBudget : faceBackendEnd s ≤ B) :
    let t := layoutFaceBackend.eval s
    FaceAssemblyInput B M t P xs p ∧ ProgramBoundedIn B s layoutFaceBackend := by
  let t := layoutFaceBackend.eval s
  let terms := s 92+4*s 94
  let hist := terms+6*s 94
  let desc := hist+2*s 54
  let words := desc+2*s 54
  let scratch := words+s 50
  let publish := scratch+s 50+(outputBase+s 51)
  have hc : publish+s 51+1 ≤ B := hBudget
  have hB : 95 ≤ B := (Nat.le_of_lt hBase).trans (hS 92)
  have hProg : ProgramBoundedIn B s layoutFaceBackend := by
    bounded_simp [layoutFaceBackend]
    dsimp [publish,scratch,words,desc,hist,terms] at hc
    omega
  have hFrame (r : ℕ) (h : LayoutBackendKeeps r) : t r = s r := by
    rcases h with ⟨h60,h41,h53,h47,h26,h34,h27⟩
    simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,h60,h41,h53,h47,h26,h34,h27]
  have e92 := hFrame 92 (by decide)
  have e94 := hFrame 94 (by decide)
  have e61 := hFrame 61 (by decide)
  have e45 := hFrame 45 (by decide)
  have e54 := hFrame 54 (by decide)
  have e60 : t 60 = terms := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,terms]
  have e41 : t 41 = hist := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,hist,terms]
  have e53 : t 53 = desc := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,desc,hist,terms]
  have e47 : t 47 = words := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,words,desc,hist,terms]
  have e26 : t 26 = scratch := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,scratch,words,desc,hist,terms]
  have e34 : t 34 = s 50 := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have e27 : t 27 = publish := by simp [t,layoutFaceBackend,eval_seq,eval_assign,Expr.eval,writeReg_diff,publish,scratch,words,desc,hist,terms]
  change FaceAssemblyInput B M t P xs p ∧ ProgramBoundedIn B s layoutFaceBackend
  refine ⟨{
    values := program_eval_storeValuesLe s layoutFaceBackend (by omega) hS hProg layoutFaceBackend_scanFree
    nonnegative := hNonnegative
    tableA := hA
    tableB := hTable
    facesBase := e92.symm ▸ hBase
    facesCount := e94.trans hCount
    faces := ?_
    faceValues := hValues
    faceTerms := hTerms
    termsBase := ?_
    histogramBase := ?_
    divisorBase := e61.symm ▸ hDivBase
    divisorEnd := e61.symm ▸ e60.symm ▸ hDivEnd
    descriptorBase := e45.symm ▸ hDescBase
    descriptorEnd := e45.symm ▸ e60.symm ▸ hDescEnd
    divisor := ?_
    descriptors := ?_
    divisorCount := (hFrame 59 (by decide)).trans hDivCount
    descriptorCount := (hFrame 46 (by decide)).trans hDescCount
    termFit := hFit
    contributionBound := hContribution
    histogramEnd := ?_
    targetEnd := ?_
    periodLimit := e54.trans hPeriod
    tableEnd := ?_
    wordWidth := e34.symm ▸ hWidth
    encodingScratch := ?_
    publishSeparation := ?_
    outputEnd := ?_ },hProg⟩
  · rw [e92]
    intro i hi
    apply (hRows i hi).frame
    intro j hj
    exact hFrame _ (by unfold LayoutBackendKeeps; omega)
  · rw [e92,e60,← hCount]
  · rw [e60,e41,← hCount]
  · rw [e61]
    intro i hi
    exact (hFrame _ (by unfold LayoutBackendKeeps; omega)).trans (hDiv i hi)
  · rw [e45]
    intro i hi
    exact (hFrame _ (by unfold LayoutBackendKeeps; omega)).trans (hDesc i hi)
  · rw [e41,e53,← hPeriod]
  · rw [e53,e47,← hPeriod]
  · rw [e47,e26]
    exact Nat.add_le_add_left hWords _
  · rw [e26,e34,e27]
    exact Nat.le_add_right _ _
  · rw [e27]
    exact (Nat.add_le_add_left hOutput _).trans (Nat.le_add_left _ _)
  · rw [e27]
    omega

end ExplicitDivision.TheoremOne
