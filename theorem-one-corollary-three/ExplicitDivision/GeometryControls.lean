module

public import Mathlib
public import ExplicitDivision.RegularFaceBackend
public import ExplicitDivision.ExactPower

/-! Arrange the live buffers at the boundaries of the copy, sign, and
face stages. The header cells and divisor buffers are never relocated. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

def initializeCopyMarks : Program :=
  .seq (.assign 40 (.reg 70))
    (.seq (.assign 76 (.add (.reg 80) (.mul (.reg 81) (.add (.reg 49) (.const 2)))))
      (.seq (.assign 74 (.reg 76)) (.assign 75 (.const 0))))

theorem initializeCopyMarks_scanFree : ScanFree initializeCopyMarks := ⟨trivial,trivial,trivial,trivial⟩

abbrev InitCopyKeeps (r : ℕ) : Prop := r ≠ 40 ∧ r ≠ 76 ∧ r ≠ 74 ∧ r ≠ 75

theorem initializeCopyMarks_correct_bounded (B : ℕ) (s : Store)
    (hB : 95 ≤ B) (hWidth : s 49+2 ≤ B) (hEnd : s 80+s 81*(s 49+2) ≤ B) :
    let a := s 80+s 81*(s 49+2)
    let t := initializeCopyMarks.eval s
    (t 40 = s 70 ∧ t 76 = a ∧ t 74 = a ∧ t 75 = 0 ∧
      ∀ r, InitCopyKeeps r → t r = s r) ∧ ProgramBoundedIn B s initializeCopyMarks := by
  let a := s 80+s 81*(s 49+2)
  have hc : ProgramBoundedIn B s initializeCopyMarks := by
    bounded_simp [initializeCopyMarks]
    omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hc⟩
  · simp [initializeCopyMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  · simp [initializeCopyMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff,a]
  · simp [initializeCopyMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff,a]
  · simp [initializeCopyMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  · intro r h
    rcases h with ⟨h0,h1,h2,h3⟩
    simp [initializeCopyMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff,h0,h1,h2,h3]

def initializeSignMarks : Program := .seq (.assign 49 (.reg 40)) (.assign 65 (.reg 42))

theorem initializeSignMarks_scanFree : ScanFree initializeSignMarks := ⟨trivial,trivial⟩

theorem initializeSignMarks_correct_bounded (B : ℕ) (s : Store) (hB : 95 ≤ B) :
    let t := initializeSignMarks.eval s
    (t 49 = s 40 ∧ t 65 = s 42 ∧ ∀ r, r ≠ 49 → r ≠ 65 → t r = s r) ∧
      ProgramBoundedIn B s initializeSignMarks := by
  have hc : ProgramBoundedIn B s initializeSignMarks :=
    ⟨⟨show 49 ≤ B by omega,show 40 ≤ B by omega⟩,
      ⟨show 65 ≤ B by omega,show 42 ≤ B by omega⟩⟩
  refine ⟨⟨?_,?_,?_⟩,hc⟩
  · simp [initializeSignMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  · simp [initializeSignMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  · intro r hr hr'
    simp [initializeSignMarks,eval_seq,eval_assign,Expr.eval,writeReg_diff,hr,hr']

def initializeFaceHeader : Program :=
  .seq (.assign 77 (.reg 75)) (.seq (.assign 42 (.reg 74))
    (.seq (.assign 49 (.mul (.const 6) (.reg 40)))
      (.seq (.assign 94 (.add (.reg 49) (.const 1)))
        (.seq (.assign 92 (.add (.reg 42) (.reg 94)))
          (.seq (.assign 95 (.add (.reg 92) (.reg 94)))
            (.assign 67 (.add (.reg 84) (.const 1))))))))

def initializeFaceCatalog : Program :=
  .seq initializeFaceHeader (.seq (exactPower 48 67 49) (.assign 48 (.mul (.const 4) (.reg 48))))

theorem initializeFaceHeader_scanFree : ScanFree initializeFaceHeader :=
  ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

theorem initializeFaceCatalog_scanFree : ScanFree initializeFaceCatalog :=
  ⟨initializeFaceHeader_scanFree,exactPower_scanFree _ _ _,trivial⟩

abbrev InitFaceKeeps (r : ℕ) : Prop :=
  r ≠ 77 ∧ r ≠ 42 ∧ r ≠ 49 ∧ r ≠ 94 ∧ r ≠ 92 ∧ r ≠ 95 ∧ r ≠ 67 ∧ r ≠ 48

set_option maxHeartbeats 1300000 in
theorem initializeFaceCatalog_correct_bounded (B : ℕ) (s : Store) (hB : 95 ≤ B)
    (hEnd : s 74+2*(6*s 40+1) ≤ B) (hRadix : s 84+1 ≤ B)
    (hCount : 4*(s 84+1)^(6*s 40) ≤ B) :
    let t := initializeFaceCatalog.eval s
    (t 77 = s 75 ∧ t 42 = s 74 ∧ t 49 = 6*s 40 ∧ t 94 = 6*s 40+1 ∧
      t 92 = s 74+(6*s 40+1) ∧ t 95 = s 74+2*(6*s 40+1) ∧
      t 48 = 4*(s 84+1)^(6*s 40) ∧ ∀ r, InitFaceKeeps r → t r = s r) ∧
    ProgramBoundedIn B s initializeFaceCatalog := by
  let u := initializeFaceHeader.eval s
  let v := (exactPower 48 67 49).eval u
  let t := writeReg v 48 (4*v 48)
  have huB : ProgramBoundedIn B s initializeFaceHeader := by
    bounded_simp [initializeFaceHeader]
    omega
  have hU (r : ℕ) (hk : InitFaceKeeps r) : u r = s r := by
    rcases hk with ⟨h0,h1,h2,h3,h4,h5,h6,_⟩
    simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff,h0,h1,h2,h3,h4,h5,h6]
  have u49 : u 49 = 6*s 40 := by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have u67 : u 67 = s 84+1 := by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have hP : (s 84+1)^(6*s 40) ≤ B := by omega
  have hp := exactPower_correct_bounded B u 48 67 49 (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [u67]; omega) (by rwa [u67,u49])
  have v48 : v 48 = (s 84+1)^(6*s 40) := by
    have H := hp.1.1
    change v 48 = (u 67)^(u 49) at H
    rwa [u67,u49] at H
  have hLast : ProgramBoundedIn B v (.assign 48 (.mul (.const 4) (.reg 48))) := by
    exact ⟨show 48 ≤ B by omega,show 4 ≤ B by omega,show 48 ≤ B by omega,by change 4*v 48 ≤ B; rwa [v48]⟩
  have hF (r : ℕ) (h : r ≠ 48) : t r = u r :=
    (writeReg_diff _ _ _ _ h).trans (hp.1.2 r h)
  simp only [initializeFaceCatalog,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  change ((t 77 = _ ∧ _) ∧ ProgramBoundedIn B s initializeFaceHeader ∧ _) 
  refine ⟨⟨?_,?_,(hF _ (by decide)).trans u49,?_,?_,?_,?_,fun r hr =>
    (hF r hr.2.2.2.2.2.2.2).trans (hU r hr)⟩,huB,hp.2,hLast⟩
  · exact (hF _ (by decide)).trans (by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff])
  · exact (hF _ (by decide)).trans (by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff])
  · exact (hF _ (by decide)).trans (by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff])
  · exact (hF _ (by decide)).trans (by simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff])
  · apply (hF _ (by decide)).trans
    simp [u,initializeFaceHeader,eval_seq,eval_assign,Expr.eval,writeReg_diff]
    omega
  · change writeReg v 48 (4*v 48) 48 = _
    rw [writeReg_same,v48]

end ExplicitDivision.TheoremOne
