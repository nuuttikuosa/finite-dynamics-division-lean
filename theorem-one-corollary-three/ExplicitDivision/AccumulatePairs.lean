module

public import Mathlib
public import ExplicitDivision.CyclePairArithmetic

/-! One signed contribution to the histogram. Each period has a positive
bucket followed by a negative bucket. This keeps intermediate cancellation
out of the natural-number machine arithmetic. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev PairScratch (r : ℕ) : Prop :=
  r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 23 ∧ r ≠ 37 ∧ r ≠ 38 ∧ r ≠ 39 ∧ r ≠ 40

theorem cyclePairArithmetic_frame (s : Store) (r : ℕ) (h : PairScratch r) :
    cyclePairArithmetic.eval s r = s r := by
  obtain ⟨h6, h7, h8, h23, h37, h38, h39, h40⟩ := h
  let t := cycleGcd.eval s
  let u := writeReg (writeReg t 6 (t 39)) 7 ((writeReg t 6 (t 39)) 35)
  let v := quotientSize.eval u
  simp only [cyclePairArithmetic, eval_seq, eval_assign, Expr.eval]
  change writeReg v 40 (v 8 * v 36) r = s r
  rw [writeReg_diff _ _ _ _ h40]
  change quotientSize.eval u r = s r
  rw [quotientSize_frame _ r h8 h23]
  exact (writeReg_diff _ _ _ _ h7).trans
    ((writeReg_diff _ _ _ _ h6).trans (cycleGcd_frame s r h37 h38 h39))

def bucket (base d sign : ℕ) : ℕ := base+2*d+sign

def bucketExpr : Expr :=
  .add (.add (.reg 41) (.mul (.const 2) (.reg 40))) (.reg 42)

def addToBucket : Program :=
  .assignInd (.reg 44) (.add (.regInd (.reg 44)) (.mul (.reg 39) (.reg 43)))

def accumulatePair : Program :=
  .seq cyclePairArithmetic (.seq (.assign 44 bucketExpr) addToBucket)

theorem accumulatePair_scanFree : ScanFree accumulatePair :=
  ⟨cyclePairArithmetic_scanFree, trivial, trivial⟩

theorem accumulatePair_correct_bounded (B : ℕ) (s : Store)
    (hs : StoreValuesLe B s) (hbase : 63 < s 41) (hpos : 0 < s 35)
    (hsum : s 35+s 36 ≤ B) (hprod : s 35*s 36 ≤ B)
    (haddr : bucket (s 41) (Nat.lcm (s 35) (s 36)) (s 42) ≤ B)
    (hvalue : s (bucket (s 41) (Nat.lcm (s 35) (s 36)) (s 42))+
        Nat.gcd (s 35) (s 36)*s 43 ≤ B) :
    let b := bucket (s 41) (Nat.lcm (s 35) (s 36)) (s 42)
    let t := accumulatePair.eval s
    t b = s b + Nat.gcd (s 35) (s 36)*s 43 ∧
      (∀ r, PairScratch r → r ≠ 44 → r ≠ b → t r = s r) ∧
      ProgramBoundedIn B s accumulatePair := by
  have hB : 64 ≤ B := le_trans hbase (hs 41)
  let t := cyclePairArithmetic.eval s
  let b := bucket (s 41) (Nat.lcm (s 35) (s 36)) (s 42)
  let u := writeReg t 44 b
  obtain ⟨hg, hl, h₁⟩ := cyclePairArithmetic_correct_bounded B s (by omega) hpos hsum hprod
  have ht39 : t 39 = Nat.gcd (s 35) (s 36) := hg
  have ht40 : t 40 = Nat.lcm (s 35) (s 36) := hl
  have ht41 : t 41 = s 41 := cyclePairArithmetic_frame s 41 (by decide)
  have ht42 : t 42 = s 42 := cyclePairArithmetic_frame s 42 (by decide)
  have ht43 : t 43 = s 43 := cyclePairArithmetic_frame s 43 (by decide)
  have hb : 63 < b := by unfold b bucket; omega
  have hEq : bucketExpr.eval t = b := by simp [bucketExpr, Expr.eval, ht40, ht41, ht42, b, bucket]
  have hu44 : u 44 = b := writeReg_same _ _ _
  have hu39 : u 39 = Nat.gcd (s 35) (s 36) :=
    (writeReg_diff _ _ _ _ (by decide)).trans ht39
  have hu43 : u 43 = s 43 := (writeReg_diff _ _ _ _ (by decide)).trans ht43
  have hub : u b = s b := by
    rw [show u b = t b from writeReg_diff _ _ _ _ (by omega)]
    exact cyclePairArithmetic_frame s b
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h₂ : ProgramBoundedIn B t (.assign 44 bucketExpr) := by
    simp only [programBoundedIn_assign_iff]
    have hh : t 41+2*t 40+t 42 ≤ B := by
      rw [ht41, ht40, ht42]
      exact haddr
    exact ⟨show 44 ≤ B by omega, ⟨⟨show 41 ≤ B by omega, ⟨show 2 ≤ B by omega,
      show 40 ≤ B by omega, show 2*t 40 ≤ B by omega⟩,
      show t 41+2*t 40 ≤ B by omega⟩, show 42 ≤ B by omega, hh⟩⟩
  have h₃ : ProgramBoundedIn B u addToBucket := by
    have htotal : u (u 44)+u 39*u 43 ≤ B := by rw [hu44, hub, hu39, hu43]; exact hvalue
    exact ⟨show 44 ≤ B by omega,
      ⟨⟨show 44 ≤ B by omega, show u 44 ≤ B by rwa [hu44]⟩,
       ⟨show 39 ≤ B by omega, show 43 ≤ B by omega, show u 39*u 43 ≤ B by omega⟩, htotal⟩,
      show u 44 ≤ B by rwa [hu44]⟩
  have hU : (.assign 44 bucketExpr : Program).eval t = u := by rw [eval_assign, hEq]
  have hEval : accumulatePair.eval s =
      writeReg u b (s b + Nat.gcd (s 35) (s 36)*s 43) := by
    simp only [accumulatePair, eval_seq]
    change addToBucket.eval ((.assign 44 bucketExpr : Program).eval t) = _
    rw [hU]
    simp [addToBucket, eval_assignInd, Expr.eval, hu44, hub, hu39, hu43]
  refine ⟨by rw [hEval, writeReg_same], ?_, ⟨h₁, h₂, ?_⟩⟩
  · intro r hr hr' hr''
    rw [hEval, writeReg_diff _ _ _ _ hr'', show u r = t r from writeReg_diff _ _ _ _ hr']
    exact cyclePairArithmetic_frame s r hr
  · change ProgramBoundedIn B ((.assign 44 bucketExpr : Program).eval t) addToBucket
    rwa [hU]

end ExplicitDivision.TheoremOne
