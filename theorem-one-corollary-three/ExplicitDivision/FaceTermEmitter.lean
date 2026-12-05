module

public import Mathlib
public import ExplicitDivision.HistogramSpec
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Compute the signed coefficients of one tagged face. The period,
parity, tag, lower bound and upper bound are supplied in cells 69 to 73.
The output uses the period, sign and magnitude convention of the histogram. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

def termMagnitude : Expr :=
  .reg 43

def prepareFaceTerm : Program :=
  .ifNZ (.reg 71)
    (.seq (.assign 40 (.mul (.const 2) (.reg 69)))
      (.ifNZ (.reg 70)
        (.seq (.assign 43 (.reg 73)) (.assign 42 (.const 0)))
        (.seq (.assign 43 (.reg 72)) (.assign 42 (.lt (.const 0) termMagnitude)))))
    (.seq (.assign 40 (.reg 69))
      (.ifNZ (.reg 70)
        (.seq (.assign 43 (.mul (.const 2) (.reg 72))) (.assign 42 (.lt (.const 0) termMagnitude)))
        (.seq (.assign 43 (.mul (.const 2) (.reg 73))) (.assign 42 (.const 0)))))

theorem prepareFaceTerm_scanFree : ScanFree prepareFaceTerm :=
  ⟨⟨trivial,⟨trivial,trivial⟩,trivial,trivial⟩,
    trivial,⟨trivial,trivial⟩,trivial,trivial⟩

def faceTerm (period free lo hi : ℕ) (tag : Bool) : SignedCycleTerm :=
  SignedCycleTerm.ofInteger ((if tag then 2 else 1)*period, zeroMultiplier 2 free lo hi tag)

theorem prepareFaceTerm_correct_bounded (B : ℕ) (s : Store)
    (free : ℕ) (tag : Bool) (hpar : s 70 = 0 ↔ Even free) (htag : s 71 = tag.toNat)
    (hB : 73 ≤ B) (hperiod : 2*s 69 ≤ B) (hlo : 2*s 72 ≤ B) (hhi : 2*s 73 ≤ B) :
    let t := prepareFaceTerm.eval s
    let x := faceTerm (s 69) free (s 72) (s 73) tag
    (t 40 = x.period ∧ t 42 = x.sign ∧ t 43 = x.magnitude ∧
      ∀ r, r ≠ 40 → r ≠ 42 → r ≠ 43 → t r = s r) ∧
    ProgramBoundedIn B s prepareFaceTerm := by
  have hb : ProgramBoundedIn B s prepareFaceTerm := by
    bounded_simp [prepareFaceTerm, termMagnitude]
    omega
  have hm (r : ℕ) (h40 : r ≠ 40) (h42 : r ≠ 42) (h43 : r ≠ 43) :
      prepareFaceTerm.eval s r = s r := by
    cases tag <;> by_cases he : Even free <;>
      simp [prepareFaceTerm, termMagnitude, Expr.eval, eval_seq, eval_assign, htag, he,
        show s 70 = 0 ↔ Even free from hpar, writeReg_diff, h40, h42, h43]
  refine ⟨⟨?_, ?_, ?_, hm⟩, hb⟩
  · cases tag <;> by_cases h : s 70 = 0 <;>
      simp [prepareFaceTerm, termMagnitude, faceTerm, SignedCycleTerm.ofInteger,
        htag, h, Expr.eval, eval_seq, eval_assign, writeReg_diff]
  · have hsign (n : ℕ) : (if (-(n : ℤ)) < 0 then 1 else 0 : ℕ) =
        if 0 < n then 1 else 0 := by
      by_cases h : 0 < n
      · simp [show -(n : ℤ) < 0 by omega, h]
      · have : n = 0 := by omega
        simp [this]
    have hsign' (n : ℕ) : (if -(2*(n : ℤ)) < 0 then 1 else 0 : ℕ) =
        if 0 < 2*n then 1 else 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsign (2*n)
    cases tag <;> by_cases h : s 70 = 0 <;>
      simp [prepareFaceTerm, termMagnitude, faceTerm, SignedCycleTerm.ofInteger, zeroMultiplier,
        htag, h, ← hpar, Expr.eval, eval_seq, eval_assign, writeReg_diff, hsign, hsign']
  · cases tag <;> by_cases h : s 70 = 0 <;>
      simp [prepareFaceTerm, termMagnitude, faceTerm, SignedCycleTerm.ofInteger, zeroMultiplier,
        htag, h, ← hpar, Expr.eval, eval_seq, eval_assign, writeReg_diff, Int.natAbs_mul]

end ExplicitDivision.TheoremOne
