module

public import Mathlib
public import ExplicitDivision.BoundedWhilePrimes

/-! The two possible predecessor steps on one duplicated digit.
Registers 58 and 59 hold the two digits. Register 60 identifies the
coordinate changed, with zero for the first digit. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def copyPredecessor : Program :=
  .ifNZ (.eq (.reg 58) (.reg 59))
    (.seq (.assign 58 (.sub (.reg 58) (.const 1))) (.assign 60 (.const 0)))
    (.seq (.assign 59 (.reg 58)) (.assign 60 (.const 1)))

theorem copyPredecessor_scanFree : ScanFree copyPredecessor :=
  ⟨⟨trivial, trivial⟩, trivial, trivial⟩

theorem copyPredecessor_correct_bounded (B : ℕ) (s : Store)
    (hB : 60 ≤ B) (hs : StoreValuesLe B s)
    (hpath : s 58 ≤ s 59 ∧ s 59 ≤ s 58+1) (hpos : 0 < s 58+s 59) :
    let t := copyPredecessor.eval s
    (if s 58 = s 59 then t 58 = s 58-1 ∧ t 59 = s 59 ∧ t 60 = 0 else
      t 58 = s 58 ∧ t 59 = s 58 ∧ t 60 = 1) ∧
    (t 58 ≤ t 59 ∧ t 59 ≤ t 58+1) ∧
    t 58+t 59+1 = s 58+s 59 ∧
    (∀ r, r ≠ 58 → r ≠ 59 → r ≠ 60 → t r = s r) ∧
    ProgramBoundedIn B s copyPredecessor := by
  have h58 : s 58 ≤ B := hs 58
  have hbound : ProgramBoundedIn B s copyPredecessor := by
    exact ⟨⟨show 58 ≤ B by omega, show 59 ≤ B by omega⟩,
      ⟨⟨show 58 ≤ B by omega, show 58 ≤ B by omega, show 1 ≤ B by omega, h58⟩,
        hB, show 0 ≤ B by omega⟩,
      ⟨⟨show 59 ≤ B by omega, show 58 ≤ B by omega⟩, hB, show 1 ≤ B by omega⟩⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hbound⟩
  · by_cases he : s 58 = s 59 <;>
      simp [copyPredecessor, eval_seq, eval_assign, Expr.eval, he, writeReg_diff]
  · by_cases he : s 58 = s 59 <;>
      simp [copyPredecessor, eval_seq, eval_assign, Expr.eval, he, writeReg_diff] <;> omega
  · by_cases he : s 58 = s 59 <;>
      simp [copyPredecessor, eval_seq, eval_assign, Expr.eval, he, writeReg_diff] <;> omega
  · intro r h₁ h₂ h₃
    by_cases he : s 58 = s 59 <;>
      simp [copyPredecessor, eval_seq, eval_assign, Expr.eval, he, writeReg_diff, h₁, h₂, h₃]

end ExplicitDivision.TheoremOne
