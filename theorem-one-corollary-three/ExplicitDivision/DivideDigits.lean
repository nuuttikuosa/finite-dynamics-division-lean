module

public import Mathlib
public import ExplicitDivision.QuotientSize

/-! Division of mixed-radix face indices. Register 6 is the positive
radix and 7 is the index. Registers 8 and 24 receive quotient and digit. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def divideDigit : Program :=
  .seq quotientSize (.assign 24 (.sub (.reg 7) (.mul (.reg 6) (.reg 8))))

theorem divideDigit_scanFree : ScanFree divideDigit :=
  ⟨quotientSize_scanFree, trivial⟩

theorem divideDigit_correct_bounded (B : ℕ) (s : Store)
    (hB : 24 ≤ B) (hs : StoreValuesLe B s) (hpos : 0 < s 6) :
    let t := divideDigit.eval s
    (t 8 = s 7 / s 6 ∧ t 24 = s 7 % s 6 ∧
      ∀ r, r ≠ 8 → r ≠ 23 → r ≠ 24 → t r = s r) ∧
    ProgramBoundedIn B s divideDigit := by
  let t := quotientSize.eval s
  have h8 : t 8 = s 7 / s 6 := quotientSize_correct s hpos
  have h6 : t 6 = s 6 := quotientSize_frame _ _ (by decide) (by decide)
  have h7 : t 7 = s 7 := quotientSize_frame _ _ (by decide) (by decide)
  have hp : t 6*t 8 ≤ s 7 := by
    rw [h6,h8,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have htB := quotientSize_bounded B s (by omega) (hs 7)
  have hout : ProgramBoundedIn B t (.assign 24 (.sub (.reg 7) (.mul (.reg 6) (.reg 8)))) :=
    ⟨hB, show 7 ≤ B by omega, ⟨show 6 ≤ B by omega, show 8 ≤ B by omega, hp.trans (hs 7)⟩,
      show t 7 ≤ B by rw [h7]; exact hs 7⟩
  have hr : t 7-t 6*t 8 = s 7 % s 6 := by
    rw [h6,h7,h8]
    have hh := Nat.mod_add_div (s 7) (s 6)
    omega
  simp only [divideDigit, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s quotientSize ∧
    ProgramBoundedIn B t (.assign 24 (.sub (.reg 7) (.mul (.reg 6) (.reg 8))))
  refine ⟨⟨?_, ?_, ?_⟩, htB, hout⟩
  · change writeReg t 24 (t 7-t 6*t 8) 8 = _
    rw [writeReg_diff _ _ _ _ (by decide : (8 : ℕ) ≠ 24)]
    exact h8
  · change writeReg t 24 (t 7-t 6*t 8) 24 = _
    rw [writeReg_same, hr]
  · intro r hr hr' hr''
    exact (writeReg_diff _ _ _ _ hr'').trans (quotientSize_frame s r hr hr')

end ExplicitDivision.TheoremOne
