module

public import Mathlib
public import ExplicitDivision.PaletteProduct

/-! A cycle of the divisor is written both as a length and as a descriptor
with multiplicity one. The two destination cursors are in 79 and 80. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev planScratchEnd : ℕ := 95

def appendDivisorCycle : Program :=
  .seq (.assignInd (.reg 79) (.reg 67))
    (.seq (.assignInd (.reg 80) (.reg 67))
      (.seq (.assignInd (.add (.reg 80) (.const 1)) (.const 1))
        (.seq (incr 79) (.assign 80 (.add (.reg 80) (.const 2))))))

theorem appendDivisorCycle_scanFree : ScanFree appendDivisorCycle :=
  ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem PlanCycleWriter_private_appendDivisorCycle_eval (s : Store)
    (ha : planScratchEnd < s 79) (hb : planScratchEnd < s 80) :
    appendDivisorCycle.eval s =
      writeReg (writeReg (writeReg (writeReg (writeReg s (s 79) (s 67)) (s 80) (s 67))
        (s 80+1) 1) 79 (s 79+1)) 80 (s 80+2) := by
  have fA (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 79 := by omega
  have fB (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 80 := by omega
  have fC (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 80+1 := by omega
  simp [appendDivisorCycle, eval_seq, eval_assignInd, eval_assign, incr_eval, Expr.eval,
    writeReg_diff, fA, fB, fC, planScratchEnd]

theorem appendDivisorCycle_correct_bounded (B : ℕ) (s : Store)
    (hs : StoreValuesLe B s) (ha : planScratchEnd < s 79)
    (hab : s 79+1 ≤ s 80) (hb : s 80+2 ≤ B) :
    let t := appendDivisorCycle.eval s
    (t 79 = s 79+1 ∧ t 80 = s 80+2 ∧ t (s 79) = s 67 ∧
      t (s 80) = s 67 ∧ t (s 80+1) = 1 ∧
      ∀ r, r ≠ 79 → r ≠ 80 → r ≠ s 79 → r ≠ s 80 → r ≠ s 80+1 → t r = s r) ∧
    ProgramBoundedIn B s appendDivisorCycle := by
  have ha' : planScratchEnd < s 80 := by omega
  have hB : 95 ≤ B := by unfold planScratchEnd at ha; omega
  have h79 : 79 ≤ B := by omega
  have h80 : 80 ≤ B := by omega
  have h67 : 67 ≤ B := by omega
  have h1 : 1 ≤ B := by omega
  have fA (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 79 := by omega
  have fB (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 80 := by omega
  have fC (r : ℕ) (h : r ≤ planScratchEnd) : r ≠ s 80+1 := by omega
  have hg (r : ℕ) (h : planScratchEnd < r) : r ≠ 79 ∧ r ≠ 80 := by
    unfold planScratchEnd at h
    omega
  have hAB : s 79 ≠ s 80 := by omega
  have hAC : s 79 ≠ s 80+1 := by omega
  have hBC : s 80 ≠ s 80+1 := by omega
  refine ⟨?_, ?_⟩
  · rw [PlanCycleWriter_private_appendDivisorCycle_eval s ha ha']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [writeReg_diff]
    · simp
    · simp [writeReg_diff, hAB, hAC, (hg _ ha).1, (hg _ ha).2]
    · simp [writeReg_diff, hBC, (hg _ ha').1, (hg _ ha').2]
    · have h : planScratchEnd < s 80+1 := by omega
      simp [writeReg_diff, (hg _ h).1, (hg _ h).2]
    · intro r hr hr' ha hb hc
      simp [writeReg_diff, hr, hr', ha, hb, hc]
  · have hA80 := fA 80 (by decide)
    have hA67 := fA 67 (by decide)
    have hA79 := fA 79 (by decide)
    have hB79 := fB 79 (by decide)
    have hB80 := fB 80 (by decide)
    have hC79 := fC 79 (by decide)
    have hC80 := fC 80 (by decide)
    bounded_simp [appendDivisorCycle, incr, hA80, hA67, hA79, hB79, hB80, hC79, hC80]
    omega

end ExplicitDivision.TheoremOne
