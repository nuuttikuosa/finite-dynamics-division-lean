module

public import Mathlib
public import ExplicitDivision.EncodedTableReader

/-! Division of the target cardinality by the divisor cardinality. Both values
are bounded by the length of an explicit instance, so repeated subtraction
has polynomial machine-time resources. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def quotientStep : Program :=
  .ifNZ (.lt (.reg 23) (.reg 6)) .skip
    (.seq (.assign 23 (.sub (.reg 23) (.reg 6))) (incr 8))

def quotientSize : Program :=
  .seq (.assign 8 (.const 0))
    (.seq (.assign 23 (.reg 7)) (.forN (.reg 7) quotientStep))

theorem QuotientSize_private_quotientStep_eval (σ : Store) :
    quotientStep.eval σ = if σ 23 < σ 6 then σ else
      writeReg (writeReg σ 23 (σ 23 - σ 6)) 8 (σ 8 + 1) := by
  by_cases h : σ 23 < σ 6 <;>
    simp [quotientStep, Expr.eval, eval_seq, eval_assign, incr_eval, writeReg_diff, h]

theorem QuotientSize_private_quotientLoop_frame (σ : Store) (k r : ℕ) (h8 : r ≠ 8) (h23 : r ≠ 23) :
    loopEval quotientStep k σ r = σ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopEval_succ_snoc, QuotientSize_private_quotientStep_eval]
    split
    · exact ih
    · rw [writeReg_diff _ _ _ _ h8, writeReg_diff _ _ _ _ h23, ih]

theorem QuotientSize_private_quotientLoop_small (σ : Store) (k : ℕ) (h : σ 23 < σ 6) :
    loopEval quotientStep k σ = σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ, QuotientSize_private_quotientStep_eval, ite_eq_left h, ih]

theorem QuotientSize_private_quotientLoop_correct (k : ℕ) (σ : Store) (ha : 0 < σ 6)
    (hk : σ 23 ≤ k) :
    loopEval quotientStep k σ 8 = σ 8 + σ 23 / σ 6 := by
  induction k generalizing σ with
  | zero =>
    have hz : σ 23 = 0 := by omega
    simp [hz]
  | succ k ih =>
    by_cases h : σ 23 < σ 6
    · rw [QuotientSize_private_quotientLoop_small σ _ h, Nat.div_eq_of_lt h, Nat.add_zero]
    · have hga : σ 6 ≤ σ 23 := by omega
      let s := writeReg (writeReg σ 23 (σ 23 - σ 6)) 8 (σ 8 + 1)
      have hs6 : s 6 = σ 6 := by simp [s, writeReg_diff]
      have hs23 : s 23 = σ 23 - σ 6 := by simp [s, writeReg_diff]
      have hs8 : s 8 = σ 8 + 1 := by simp [s]
      have hv := ih s (by omega) (by omega)
      have hd : σ 23 / σ 6 = 1 + (σ 23 - σ 6) / σ 6 := by
        rw [Nat.div_eq_sub_div ha hga] <;> omega
      rw [loopEval_succ, QuotientSize_private_quotientStep_eval, ite_eq_right h]
      change loopEval quotientStep k s 8 = _
      rw [hv, hs8, hs6, hs23]
      omega

def QuotientSize_private_initQuotient (s : Store) : Store := writeReg (writeReg s 8 0) 23 (s 7)

theorem QuotientSize_private_quotientSize_eval (s : Store) :
    quotientSize.eval s = loopEval quotientStep (s 7) (QuotientSize_private_initQuotient s) := by
  simp [quotientSize, QuotientSize_private_initQuotient, eval_forN, eval_seq, eval_assign, Expr.eval, writeReg_diff]

theorem quotientSize_correct (s : Store) (ha : 0 < s 6) :
    quotientSize.eval s 8 = s 7 / s 6 := by
  have h6 : QuotientSize_private_initQuotient s 6 = s 6 := by simp [QuotientSize_private_initQuotient, writeReg_diff]
  have h23 : QuotientSize_private_initQuotient s 23 = s 7 := by simp [QuotientSize_private_initQuotient]
  have h8 : QuotientSize_private_initQuotient s 8 = 0 := by simp [QuotientSize_private_initQuotient, writeReg_diff]
  rw [QuotientSize_private_quotientSize_eval, QuotientSize_private_quotientLoop_correct _ _ (by omega) (by omega), h6, h23, h8, Nat.zero_add]

theorem quotientSize_frame (s : Store) (r : ℕ) (h8 : r ≠ 8) (h23 : r ≠ 23) :
    quotientSize.eval s r = s r := by
  rw [QuotientSize_private_quotientSize_eval, QuotientSize_private_quotientLoop_frame _ _ _ h8 h23,
    QuotientSize_private_initQuotient, writeReg_diff _ _ _ _ h23, writeReg_diff _ _ _ _ h8]

theorem quotientSize_bounded (B : ℕ) (σ : Store) (hb : 23 ≤ B) (hV : σ 7 ≤ B) :
    ProgramBoundedIn B σ quotientSize := by
  let s := QuotientSize_private_initQuotient σ
  have inv (k : ℕ) : loopEval quotientStep k s 8 ≤ k ∧ loopEval quotientStep k s 23 ≤ σ 7 := by
    induction k with
    | zero => simp [s, QuotientSize_private_initQuotient, writeReg_diff]
    | succ k ih =>
      rw [loopEval_succ_snoc, QuotientSize_private_quotientStep_eval]
      split
      · exact ⟨by omega, ih.2⟩
      · rw [writeReg_same, writeReg_diff _ _ _ _ (by decide : (23 : ℕ) ≠ 8), writeReg_same]
        omega
  have he : s 7 = σ 7 := by simp [s, QuotientSize_private_initQuotient, writeReg_diff]
  have hloop (k : ℕ) (hk : k < s 7) : ProgramBoundedIn B (loopEval quotientStep k s) quotientStep := by
    let τ := loopEval quotientStep k s
    have hτ : τ 8 ≤ k ∧ τ 23 ≤ σ 7 := inv k
    let u := writeReg τ 23 (τ 23 - τ 6)
    have hinc : ProgramBoundedIn B u (incr 8) :=
      incr_bounded (by omega) (by omega : τ 8 + 1 ≤ B)
        (writeReg_diff _ _ _ _ (by decide : (8 : ℕ) ≠ 23))
    unfold quotientStep
    refine ⟨⟨show 23 ≤ B from hb, show 6 ≤ B by omega⟩, trivial, ?_, ?_⟩
    · exact ⟨hb, hb, show 6 ≤ B by omega, show τ 23 ≤ B by omega⟩
    · simpa only [eval_assign, Expr.eval, u, τ, quotientStep] using hinc
  simp only [quotientSize, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨⟨show 8 ≤ B by omega, Nat.zero_le _⟩, ⟨hb, show 7 ≤ B by omega⟩, show 7 ≤ B by omega, hloop⟩

theorem quotientSize_scanFree : ScanFree quotientSize :=
  ⟨trivial, trivial, trivial, trivial, ScanFree_incr _⟩

end ExplicitDivision.TheoremOne

