module

public import Mathlib
public import ExplicitDivision.RegularTriplesFromBits

/-! Compute the exact size of a bounded catalog by repeated multiplication. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def exactPowerStep (out base : ℕ) : Program := .assign out (.mul (.reg out) (.reg base))

def exactPower (out base exp : ℕ) : Program :=
  .seq (.assign out (.const 1)) (.forN (.reg exp) (exactPowerStep out base))

theorem exactPower_scanFree (out base exp : ℕ) : ScanFree (exactPower out base exp) :=
  ⟨trivial,trivial⟩

theorem exactPower_correct_bounded (B : ℕ) (s : Store) (out base exp : ℕ)
    (hB : 1 ≤ B) (ho : out ≤ B) (hb : base ≤ B) (he : exp ≤ B)
    (hne : base ≠ out) (hnex : exp ≠ out) (hV : 1 ≤ s base)
    (hpow : s base^(s exp) ≤ B) :
    let t := (exactPower out base exp).eval s
    (t out = s base^(s exp) ∧ ∀ r, r ≠ out → t r = s r) ∧
      ProgramBoundedIn B s (exactPower out base exp) := by
  let t := writeReg s out 1
  have ht (r : ℕ) (hr : r ≠ out) : t r = s r := writeReg_diff _ _ _ _ hr
  have hinv (i : ℕ) :
      loopEval (exactPowerStep out base) i t out = s base^i ∧
      (∀ r, r ≠ out → loopEval (exactPowerStep out base) i t r = s r) := by
    induction i with
    | zero =>
      rw [loopEval_zero,pow_zero]
      exact ⟨writeReg_same _ _ _,ht⟩
    | succ i ih =>
      rw [loopEval_succ_snoc]
      let u := loopEval (exactPowerStep out base) i t
      change (exactPowerStep out base).eval u out = _ ∧ _
      have he : (exactPowerStep out base).eval u = writeReg u out (u out*u base) := by
        simp [exactPowerStep,eval_assign,Expr.eval]
      rw [he]
      refine ⟨?_,fun r hr => (writeReg_diff _ _ _ _ hr).trans (ih.2 r hr)⟩
      rw [writeReg_same,pow_succ]
      exact congrArg₂ Nat.mul ih.1 (ih.2 _ hne)
  simp only [exactPower,eval_seq,eval_assign,Expr.eval,eval_forN,programBoundedIn_seq_iff,programBoundedIn_forN_iff]
  have hExp : writeReg s out 1 exp = s exp := writeReg_diff _ _ _ _ hnex
  simp only [hExp]
  change (loopEval (exactPowerStep out base) (s exp) t out = _ ∧ _) ∧
    (out ≤ B ∧ 1 ≤ B) ∧ exp ≤ B ∧
    ∀ i < s exp, ProgramBoundedIn B (loopEval (exactPowerStep out base) i t) (exactPowerStep out base)
  refine ⟨hinv _,⟨ho,hB⟩,he,?_⟩
  intro i hi
  refine ⟨ho,ho,hb,?_⟩
  change loopEval (exactPowerStep out base) i t out * loopEval (exactPowerStep out base) i t base ≤ B
  rw [(hinv i).1,(hinv i).2 _ hne,← pow_succ]
  exact (Nat.pow_le_pow_right (by omega) (by omega : i+1 ≤ s exp)).trans hpow

end ExplicitDivision.TheoremOne
