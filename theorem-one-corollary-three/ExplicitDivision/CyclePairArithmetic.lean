module

public import Mathlib
public import ExplicitDivision.QuotientSize

/-! Exact bounded-while arithmetic for the cycle product. Input lengths are
in registers 35 and 36. Registers 39 and 40 receive gcd and lcm. Subtraction
is sufficient because the numeric lengths in the reduction are polynomially
bounded on the explicit encoding. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def gcdStep : Program :=
  .ifNZ (.reg 37)
    (.ifNZ (.reg 38)
      (.ifNZ (.lt (.reg 37) (.reg 38))
        (.assign 38 (.sub (.reg 38) (.reg 37)))
        (.assign 37 (.sub (.reg 37) (.reg 38))))
      .skip)
    .skip

def cycleGcd : Program :=
  .seq (.assign 37 (.reg 35)) (.seq (.assign 38 (.reg 36))
    (.seq (.forN (.add (.reg 37) (.reg 38)) gcdStep)
      (.assign 39 (.add (.reg 37) (.reg 38)))))

def cyclePairArithmetic : Program :=
  .seq cycleGcd (.seq (.assign 6 (.reg 39)) (.seq (.assign 7 (.reg 35))
    (.seq quotientSize (.assign 40 (.mul (.reg 8) (.reg 36))))))

theorem CyclePairArithmetic_private_gcdStep_eval (s : Store) :
    gcdStep.eval s = if s 37 = 0 ∨ s 38 = 0 then s else
      if s 37 < s 38 then writeReg s 38 (s 38 - s 37) else writeReg s 37 (s 37 - s 38) := by
  by_cases ha : s 37 = 0 <;> by_cases hb : s 38 = 0 <;> by_cases h : s 37 < s 38 <;>
    simp [gcdStep, Expr.eval, eval_assign, ha, hb, h]

theorem CyclePairArithmetic_private_gcdLoop_frame (s : Store) (k r : ℕ) (h₁ : r ≠ 37) (h₂ : r ≠ 38) :
    loopEval gcdStep k s r = s r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopEval_succ_snoc, CyclePairArithmetic_private_gcdStep_eval]
    split
    · exact ih
    · split
      · rw [writeReg_diff _ _ _ _ h₂, ih]
      · rw [writeReg_diff _ _ _ _ h₁, ih]

theorem CyclePairArithmetic_private_gcdLoop_stopped (s : Store) (k : ℕ) (hz : s 37 = 0 ∨ s 38 = 0) :
    loopEval gcdStep k s = s := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ, CyclePairArithmetic_private_gcdStep_eval, ite_eq_left hz, ih]

theorem CyclePairArithmetic_private_gcdLoop_correct (k : ℕ) (s : Store) (hn : s 37+s 38 ≤ k) :
    loopEval gcdStep k s 37 + loopEval gcdStep k s 38 = Nat.gcd (s 37) (s 38) := by
  induction k generalizing s with
  | zero =>
    have h₁ : s 37 = 0 := by omega
    simp [h₁]
  | succ k ih =>
    by_cases hz : s 37 = 0 ∨ s 38 = 0
    · rw [CyclePairArithmetic_private_gcdLoop_stopped s _ hz]
      rcases hz with h | h <;> simp [h]
    · rw [loopEval_succ, CyclePairArithmetic_private_gcdStep_eval, ite_eq_right hz]
      by_cases hl : s 37 < s 38
      · let t := writeReg s 38 (s 38-s 37)
        rw [ite_eq_left hl]
        have h₁ : t 37 = s 37 := writeReg_diff _ _ _ _ (by decide)
        have h₂ : t 38 = s 38 - s 37 := writeReg_same _ _ _
        change loopEval gcdStep k t 37 + loopEval gcdStep k t 38 = _
        rw [ih t (by omega), h₁, h₂, Nat.gcd_sub_self_right hl.le]
      · let t := writeReg s 37 (s 37-s 38)
        rw [ite_eq_right hl]
        have h₁ : t 37 = s 37 - s 38 := writeReg_same _ _ _
        have h₂ : t 38 = s 38 := writeReg_diff _ _ _ _ (by decide)
        change loopEval gcdStep k t 37 + loopEval gcdStep k t 38 = _
        rw [ih t (by omega), h₁, h₂, Nat.gcd_sub_self_left (by omega : s 38 ≤ s 37)]

theorem CyclePairArithmetic_private_gcdLoop_sum_le (s : Store) (k : ℕ) :
    loopEval gcdStep k s 37 + loopEval gcdStep k s 38 ≤ s 37+s 38 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopEval_succ_snoc, CyclePairArithmetic_private_gcdStep_eval]
    split
    · exact ih
    · split
      · rw [writeReg_same, writeReg_diff _ _ _ _ (by decide : (37 : ℕ) ≠ 38)]; omega
      · rw [writeReg_same, writeReg_diff _ _ _ _ (by decide : (38 : ℕ) ≠ 37)]; omega

def CyclePairArithmetic_private_gcdStart (s : Store) := writeReg (writeReg s 37 (s 35)) 38 (s 36)

theorem CyclePairArithmetic_private_cycleGcd_eval (s : Store) :
    let t := loopEval gcdStep (s 35+s 36) (CyclePairArithmetic_private_gcdStart s)
    cycleGcd.eval s = writeReg t 39 (t 37+t 38) := by
  simp [cycleGcd, CyclePairArithmetic_private_gcdStart, eval_seq, eval_forN, eval_assign, Expr.eval, writeReg_diff]

theorem cycleGcd_correct (s : Store) : cycleGcd.eval s 39 = Nat.gcd (s 35) (s 36) := by
  rw [CyclePairArithmetic_private_cycleGcd_eval, writeReg_same]
  have h₁ : CyclePairArithmetic_private_gcdStart s 37 = s 35 := by simp [CyclePairArithmetic_private_gcdStart, writeReg_diff]
  have h₂ : CyclePairArithmetic_private_gcdStart s 38 = s 36 := writeReg_same _ _ _
  rw [CyclePairArithmetic_private_gcdLoop_correct _ _ (by omega), h₁, h₂]

theorem cycleGcd_frame (s : Store) (r : ℕ) (h₁ : r ≠ 37) (h₂ : r ≠ 38) (h₃ : r ≠ 39) :
    cycleGcd.eval s r = s r := by
  rw [CyclePairArithmetic_private_cycleGcd_eval, writeReg_diff _ _ _ _ h₃, CyclePairArithmetic_private_gcdLoop_frame _ _ _ h₁ h₂,
    CyclePairArithmetic_private_gcdStart, writeReg_diff _ _ _ _ h₂, writeReg_diff _ _ _ _ h₁]

theorem CyclePairArithmetic_private_gcdStep_bounded (B : ℕ) (s : Store) (hB : 40 ≤ B) (h : s 37+s 38 ≤ B) :
    ProgramBoundedIn B s gcdStep := by
  have b₁ : 37 ≤ B := by omega
  have b₂ : 38 ≤ B := by omega
  exact ⟨b₁, ⟨b₂, ⟨⟨b₁, b₂⟩,
    ⟨b₂, b₂, b₁, show s 38 ≤ B by omega⟩,
    ⟨b₁, b₁, b₂, show s 37 ≤ B by omega⟩⟩, trivial⟩, trivial⟩

theorem cycleGcd_bounded (B : ℕ) (s : Store) (hB : 40 ≤ B) (h : s 35+s 36 ≤ B) :
    ProgramBoundedIn B s cycleGcd := by
  let t := CyclePairArithmetic_private_gcdStart s
  have ht : t 37 = s 35 ∧ t 38 = s 36 := by simp [t, CyclePairArithmetic_private_gcdStart, writeReg_diff]
  have hsum (k : ℕ) : loopEval gcdStep k t 37 + loopEval gcdStep k t 38 ≤ B := by
    exact (CyclePairArithmetic_private_gcdLoop_sum_le _ _).trans (by rw [ht.1, ht.2]; exact h)
  let u := loopEval gcdStep (t 37+t 38) t
  have hpost : ProgramBoundedIn B u (.assign 39 (.add (.reg 37) (.reg 38))) :=
    ⟨show 39 ≤ B by omega, show 37 ≤ B by omega, show 38 ≤ B by omega, hsum _⟩
  simp only [cycleGcd, programBoundedIn_seq_iff, eval_assign, Expr.eval, eval_forN]
  exact ⟨⟨show 37 ≤ B by omega, show 35 ≤ B by omega⟩,
    ⟨show 38 ≤ B by omega, show 36 ≤ B by omega⟩,
    ⟨⟨show 37 ≤ B by omega, show 38 ≤ B by omega, show t 37+t 38 ≤ B by omega⟩,
      fun k _ => CyclePairArithmetic_private_gcdStep_bounded _ _ hB (hsum k)⟩, hpost⟩

def CyclePairArithmetic_private_pairStart (s : Store) : Store :=
  let t := cycleGcd.eval s
  writeReg (writeReg t 6 (t 39)) 7 (t 35)

theorem CyclePairArithmetic_private_pairStart_values (s : Store) :
    CyclePairArithmetic_private_pairStart s 6 = Nat.gcd (s 35) (s 36) ∧ CyclePairArithmetic_private_pairStart s 7 = s 35 ∧ CyclePairArithmetic_private_pairStart s 36 = s 36 := by
  simp [CyclePairArithmetic_private_pairStart, writeReg_diff, cycleGcd_correct,
    cycleGcd_frame _ 35 (by decide) (by decide) (by decide),
    cycleGcd_frame _ 36 (by decide) (by decide) (by decide)]

theorem cyclePairArithmetic_correct_bounded (B : ℕ) (s : Store)
    (hB : 40 ≤ B) (hpos : 0 < s 35) (hs : s 35+s 36 ≤ B)
    (hp : s 35*s 36 ≤ B) :
    cyclePairArithmetic.eval s 39 = Nat.gcd (s 35) (s 36) ∧
      cyclePairArithmetic.eval s 40 = Nat.lcm (s 35) (s 36) ∧
      ProgramBoundedIn B s cyclePairArithmetic := by
  let t := CyclePairArithmetic_private_pairStart s
  let u := quotientSize.eval t
  have h : t 6 = Nat.gcd (s 35) (s 36) ∧ t 7 = s 35 ∧ t 36 = s 36 :=
    CyclePairArithmetic_private_pairStart_values s
  have hg : 0 < Nat.gcd (s 35) (s 36) := Nat.gcd_pos_of_pos_left _ hpos
  have hv : u 8 = s 35 / Nat.gcd (s 35) (s 36) := by
    unfold u
    rw [quotientSize_correct t (by rw [h.1]; exact hg), h.1, h.2.1]
  have hu : u 36 = s 36 :=
    (quotientSize_frame t 36 (by decide) (by decide)).trans h.2.2
  have he : cyclePairArithmetic.eval s = writeReg u 40 (u 8*u 36) := by
    simp [cyclePairArithmetic, CyclePairArithmetic_private_pairStart, eval_seq, eval_assign, Expr.eval, writeReg_diff, u, t]
  have hl : u 8*u 36 = Nat.lcm (s 35) (s 36) := by
    rw [hv, hu]
    apply Nat.eq_of_mul_eq_mul_left hg
    conv_rhs => rw [Nat.gcd_mul_lcm]
    rw [← Nat.mul_assoc, Nat.mul_comm (Nat.gcd (s 35) (s 36)), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  refine ⟨?_, ?_, ?_⟩
  · rw [he, writeReg_diff _ _ _ _ (by decide : (39 : ℕ) ≠ 40)]
    exact (quotientSize_frame t 39 (by decide) (by decide)).trans (by
      simp [t, CyclePairArithmetic_private_pairStart, writeReg_diff, cycleGcd_correct])
  · rw [he, writeReg_same, hl]
  · have hb : ProgramBoundedIn B u (.assign 40 (.mul (.reg 8) (.reg 36))) :=
      ⟨hB, show 8 ≤ B by omega, show 36 ≤ B by omega, show u 8*u 36 ≤ B by
        rw [hv, hu]; exact (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans hp⟩
    have hq : ProgramBoundedIn B t quotientSize := quotientSize_bounded B t (by omega)
      (by rw [h.2.1]; omega)
    simp only [cyclePairArithmetic, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨cycleGcd_bounded B s hB hs, ⟨show 6 ≤ B by omega, show 39 ≤ B by omega⟩,
      ⟨show 7 ≤ B by omega, show 35 ≤ B by omega⟩,
      by simpa [t, CyclePairArithmetic_private_pairStart, writeReg_diff] using hq,
      by simpa [u, t, CyclePairArithmetic_private_pairStart, writeReg_diff] using hb⟩

theorem cyclePairArithmetic_scanFree : ScanFree cyclePairArithmetic := by
  simp [cyclePairArithmetic, cycleGcd, gcdStep, ScanFree, quotientSize_scanFree]

end ExplicitDivision.TheoremOne

