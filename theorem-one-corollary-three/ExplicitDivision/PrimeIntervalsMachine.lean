module

public import Mathlib
public import ExplicitDivision.ClauseIntervalSpec
public import ExplicitDivision.MarkedIntervalsMachine

/-! Compute the two kinds of interval once the relevant prime labels
have been loaded. The two-label instruction is used by both copying
and sign lines. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def emitPairInterval : Program :=
  .ifNZ (.lt (.reg 65) (.reg 66))
    (.seq (.assign 72 (.reg 65)) (.assign 73 (.reg 66)))
    (.seq (.assign 72 (.reg 66)) (.assign 73 (.reg 65)))

def emitClauseInterval : Program :=
  .seq emitPairInterval
    (.seq (.ifNZ (.lt (.reg 67) (.reg 72)) (.assign 72 (.reg 67)) .skip)
      (.assign 73 (.add (.add (.reg 65) (.reg 66)) (.reg 67))))

theorem emitPairInterval_scanFree : ScanFree emitPairInterval :=
  ⟨⟨trivial,trivial⟩,trivial,trivial⟩

theorem emitClauseInterval_scanFree : ScanFree emitClauseInterval :=
  ⟨emitPairInterval_scanFree,⟨trivial,trivial⟩,trivial⟩

theorem emitPairInterval_correct_bounded (B : ℕ) (s : Store) (hB : 73 ≤ B) :
    let t := emitPairInterval.eval s
    (t 72 = min (s 65) (s 66) ∧ t 73 = max (s 65) (s 66) ∧
      ∀ r, r ≠ 72 → r ≠ 73 → t r = s r) ∧ ProgramBoundedIn B s emitPairInterval := by
  have hb : ProgramBoundedIn B s emitPairInterval := by
    change (65 ≤ B ∧ 66 ≤ B) ∧ ((72 ≤ B ∧ 65 ≤ B) ∧ 73 ≤ B ∧ 66 ≤ B) ∧
      ((72 ≤ B ∧ 66 ≤ B) ∧ 73 ≤ B ∧ 65 ≤ B)
    omega
  by_cases h : s 65 < s 66
  · have he : emitPairInterval.eval s = writeReg (writeReg s 72 (s 65)) 73 (s 66) := by
      simp [emitPairInterval,Program.eval,Expr.eval,h,writeReg_diff]
    rw [he]
    exact ⟨⟨by simp [writeReg_diff,min_eq_left h.le],
      by simp [max_eq_right h.le],
      fun r hl hu => (writeReg_diff _ _ _ _ hu).trans (writeReg_diff _ _ _ _ hl)⟩,hb⟩
  · have he : emitPairInterval.eval s = writeReg (writeReg s 72 (s 66)) 73 (s 65) := by
      simp [emitPairInterval,Program.eval,Expr.eval,h,writeReg_diff]
    rw [he]
    have h' : s 66 ≤ s 65 := by omega
    exact ⟨⟨by simp [writeReg_diff,min_eq_right h'],
      by simp [max_eq_left h'],
      fun r hl hu => (writeReg_diff _ _ _ _ hu).trans (writeReg_diff _ _ _ _ hl)⟩,hb⟩

theorem emitClauseInterval_correct_bounded (B : ℕ) (s : Store) (hB : 73 ≤ B)
    (hval : s 65+s 66+s 67 ≤ B) :
    let t := emitClauseInterval.eval s
    (t 72 = min (s 65) (min (s 66) (s 67)) ∧ t 73 = s 65+s 66+s 67 ∧
      ∀ r, r ≠ 72 → r ≠ 73 → t r = s r) ∧ ProgramBoundedIn B s emitClauseInterval := by
  let t := emitPairInterval.eval s
  have hs := emitPairInterval_correct_bounded B s hB
  have ht72 : t 72 = min (s 65) (s 66) := hs.1.1
  have ht (r : ℕ) (h₁ : r ≠ 72) (h₂ : r ≠ 73) : t r = s r := hs.1.2.2 _ h₁ h₂
  let u := if t 67 < t 72 then writeReg t 72 (t 67) else t
  have hu72 : u 72 = min (t 72) (t 67) := by
    by_cases h : t 67 < t 72
    · simp [u,h,min_eq_right h.le]
    · simp [u,h,min_eq_left (Nat.le_of_not_gt h)]
  have hu (r : ℕ) (hr : r ≠ 72) : u r = t r := by
    by_cases h : t 67 < t 72 <;> simp [u,h,writeReg_diff,hr]
  have h65 : u 65 = s 65 := (hu _ (by decide)).trans (ht _ (by decide) (by decide))
  have h66 : u 66 = s 66 := (hu _ (by decide)).trans (ht _ (by decide) (by decide))
  have h67 : u 67 = s 67 := (hu _ (by decide)).trans (ht _ (by decide) (by decide))
  have he : (Program.ifNZ (.lt (.reg 67) (.reg 72)) (.assign 72 (.reg 67)) .skip).eval t = u := by
    by_cases h : t 67 < t 72 <;> simp [u,Program.eval,Expr.eval,h]
  simp only [emitClauseInterval,eval_seq,programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s emitPairInterval ∧ _
  refine ⟨?_,hs.2,?_,?_⟩
  · rw [he,eval_assign]
    simp only [Expr.eval,h65,h66,h67,writeReg_same]
    refine ⟨?_,trivial,?_⟩
    · rw [writeReg_diff _ _ _ _ (by decide : (72 : ℕ) ≠ 73),hu72,ht72,
        ht _ (by decide : (67 : ℕ) ≠ 72) (by decide : (67 : ℕ) ≠ 73),min_assoc]
    · intro r hr hr'
      exact (writeReg_diff _ _ _ _ hr').trans ((hu _ hr).trans (ht _ hr hr'))
  · change (67 ≤ B ∧ 72 ≤ B) ∧ (72 ≤ B ∧ 67 ≤ B) ∧ True
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,trivial⟩
  · rw [he]
    change 73 ≤ B ∧ (65 ≤ B ∧ 66 ≤ B ∧ u 65+u 66 ≤ B) ∧
      67 ≤ B ∧ u 65+u 66+u 67 ≤ B
    omega

end ExplicitDivision.TheoremOne
