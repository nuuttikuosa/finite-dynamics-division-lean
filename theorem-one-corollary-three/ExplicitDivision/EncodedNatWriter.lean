module

public import Mathlib
public import ExplicitDivision.QuotientSize

/-! Produce a binary digit word for the successor-table encoder. Scratch cells
6–8, 23 and 25 are used by division and counting. Register 24 is the number,
26 is the digit arena base, and 25 publishes the digit count. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

def bitAddress : Expr := .add (.reg 26) (.reg 25)

def remainderTwo : Expr := .sub (.reg 7) (.mul (.const 2) (.reg 8))

def collectBit : Program :=
  .seq quotientSize (.seq (.assignInd bitAddress remainderTwo)
    (.seq (.assign 7 (.reg 8)) (incr 25)))

def collectBitStep : Program := .ifNZ (.reg 7) collectBit .skip

def collectNatBits : Program :=
  .seq (.assign 6 (.const 2)) (.seq (.assign 7 (.reg 24))
    (.seq (.assign 25 (.const 0)) (.forN (.reg 24) collectBitStep)))

theorem EncodedNatWriter_private_natBits_cons (n : ℕ) (hn : 0 < n) :
    n.bits = n.bodd :: (n/2).bits := by
  have hh : n.div2 = 0 → n.bodd = true := by
    intro h
    have := Nat.bodd_add_div2 n
    rw [h] at this
    cases hpar : n.bodd <;> simp [hpar] at this ⊢
    omega
  have ht := Nat.bits_append_bit n.div2 n.bodd hh
  rwa [Nat.bit_bodd_div2, Nat.div2_val] at ht

theorem EncodedNatWriter_private_remainderTwo_eq (n : ℕ) : n - 2 * (n/2) = n % 2 := by
  have h := Nat.mod_add_div n 2
  omega

theorem EncodedNatWriter_private_collectBit_eval (s : Store) (h6 : s 6 = 2) (hbase : 26 < s 26) :
    let t := quotientSize.eval s
    collectBit.eval s = writeReg
      (writeReg (writeReg t (s 26 + s 25) (s 7 % 2)) 7 (s 7 / 2)) 25 (s 25+1) := by
  let t := quotientSize.eval s
  have h8 : t 8 = s 7 / 2 := by
    unfold t
    rw [quotientSize_correct s (by omega), h6]
  have h7 : t 7 = s 7 := quotientSize_frame _ _ (by decide) (by decide)
  have h25 : t 25 = s 25 := quotientSize_frame _ _ (by decide) (by decide)
  have h26 : t 26 = s 26 := quotientSize_frame _ _ (by decide) (by decide)
  have ha : 8 ≠ s 26+s 25 ∧ 25 ≠ s 26+s 25 := by omega
  have he : collectBit.eval s =
      writeReg (writeReg (writeReg t (t 26+t 25) (t 7-2*t 8))
        7 ((writeReg t (t 26+t 25) (t 7-2*t 8)) 8)) 25
        ((writeReg (writeReg t (t 26+t 25) (t 7-2*t 8))
          7 ((writeReg t (t 26+t 25) (t 7-2*t 8)) 8)) 25+1) := by
    simp only [collectBit, eval_seq, eval_assignInd, eval_assign, Expr.eval, bitAddress,
      remainderTwo, incr_eval, t]
  dsimp only
  rw [he, h26, h25, h7, h8, EncodedNatWriter_private_remainderTwo_eq,
    writeReg_diff _ _ _ _ ha.1, writeReg_diff _ _ _ _ (by decide : (25 : ℕ) ≠ 7),
    writeReg_diff _ _ _ _ ha.2, h25, h8]

theorem EncodedNatWriter_private_collectBit_bounded (B : ℕ) (s : Store) (h6 : s 6 = 2)
    (hbase : 26 < s 26) (hnum : s 7 ≤ B) (haddr : s 26 + s 25 + 1 ≤ B) :
    ProgramBoundedIn B s collectBit := by
  let t := quotientSize.eval s
  have h8 : t 8 = s 7 / 2 := by
    unfold t
    rw [quotientSize_correct s (by omega), h6]
  have h7 : t 7 = s 7 := quotientSize_frame _ _ (by decide) (by decide)
  have h25 : t 25 = s 25 := quotientSize_frame _ _ (by decide) (by decide)
  have h26 : t 26 = s 26 := quotientSize_frame _ _ (by decide) (by decide)
  have hreg : t 26 + t 25 ≤ B := by rw [h26, h25]; omega
  have hmod := Nat.mod_add_div (s 7) 2
  have h2 : 2 * t 8 ≤ B := by rw [h8]; omega
  have ha : ExprBoundedIn B t bitAddress :=
    ⟨show 26 ≤ B by omega, show 25 ≤ B by omega, hreg⟩
  have hv : ExprBoundedIn B t remainderTwo :=
    ⟨show 7 ≤ B by omega,
      ⟨show 2 ≤ B by omega, show 8 ≤ B by omega, h2⟩, h7.trans_le hnum⟩
  let u := writeReg t (bitAddress.eval t) (remainderTwo.eval t)
  let v := writeReg u 7 (u 8)
  have hv25 : v 25 = s 25 := by
    have hb : bitAddress.eval t = s 26 + s 25 := by
      simp only [bitAddress, Expr.eval, h26, h25]
    have he : 25 ≠ bitAddress.eval t := by omega
    unfold v u
    rw [writeReg_diff _ _ _ _ (by decide : (25 : ℕ) ≠ 7), writeReg_diff _ _ _ _ he, h25]
  have hw : ProgramBoundedIn B v (incr 25) :=
    incr_bounded (by omega) (by omega) hv25
  simp only [collectBit, programBoundedIn_seq_iff, eval_assignInd, eval_assign, Expr.eval_reg]
  exact ⟨quotientSize_bounded B s (by omega) hnum, ⟨ha, hv, hreg⟩,
    ⟨show 7 ≤ B by omega, show 8 ≤ B by omega⟩, hw⟩

abbrev CollectFrame (r : ℕ) : Prop := r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 23 ∧ r ≠ 25

structure DigitsCollected (s t : Store) : Prop where
  digits : BitsFrom t (s 26+s 25) (s 7).bits
  width : t 25 = s 25 + (s 7).bits.length
  frame : ∀ r, CollectFrame r → r < s 26+s 25 ∨ s 26+s 25+(s 7).bits.length ≤ r → t r = s r

theorem EncodedNatWriter_private_collectLoop (s : Store) (B k : ℕ)
    (h6 : s 6 = 2) (hbase : 26 < s 26)
    (hk : (s 7).bits.length ≤ k) (hnum : s 7 ≤ B)
    (haddr : s 26+s 25+(s 7).bits.length+1 ≤ B) :
    DigitsCollected s (loopEval collectBitStep k s) ∧
      (∀ j < k, ProgramBoundedIn B (loopEval collectBitStep j s) collectBitStep) := by
  have htest (σ : Store) (h₁ : σ 6 = 2) (h₂ : 26 < σ 26) (h₃ : σ 7 ≤ B)
      (h₄ : σ 26+σ 25+1 ≤ B) : ProgramBoundedIn B σ collectBitStep :=
    ⟨show 7 ≤ B by omega, EncodedNatWriter_private_collectBit_bounded B σ h₁ h₂ h₃ h₄, trivial⟩
  have zeroRun (σ : Store) (h₀ : σ 7 = 0) (h₁ : σ 6 = 2) (h₂ : 26 < σ 26)
      (h₃ : σ 26+σ 25+1 ≤ B) (m : ℕ) :
      DigitsCollected σ (loopEval collectBitStep m σ) ∧
        ∀ j < m, ProgramBoundedIn B (loopEval collectBitStep j σ) collectBitStep := by
    have hen (j : ℕ) : loopEval collectBitStep j σ = σ := by
      induction j with
      | zero => simp
      | succ j ih => rw [loopEval_succ_snoc, ih]; simp [collectBitStep, Expr.eval, h₀]
    refine ⟨⟨?_, ?_, ?_⟩, fun j _ => ?_⟩
    · rw [hen, h₀, Nat.zero_bits]; exact bitsFrom_nil _ _
    · simp [hen, h₀]
    · intro r _ _; rw [hen]
    · rw [hen]; exact htest σ h₁ h₂ (by omega) h₃
  induction k generalizing s with
  | zero =>
    have hh : (s 7).size = 0 := by
      rw [← Nat.size_eq_bits_len]; omega
    have hzero : (s 7) < 2 ^ 0 := Nat.size_le.mp (by omega)
    exact zeroRun s (by omega) h6 hbase (by omega) 0
  | succ k ih =>
    by_cases hz : s 7 = 0
    · exact zeroRun s hz h6 hbase (by omega) (k+1)
    ·
      let t := collectBitStep.eval s
      let q := quotientSize.eval s
      let d := s 26+s 25
      have hbits : (s 7).bits = (s 7).bodd :: (s 7/2).bits := EncodedNatWriter_private_natBits_cons _ (by omega)
      have hd : 26 < d := by unfold d; omega
      have he : t = writeReg (writeReg (writeReg q d (s 7 % 2)) 7 (s 7/2)) 25 (s 25+1) := by
        unfold t
        have h : collectBitStep.eval s = collectBit.eval s := by simp [collectBitStep, Expr.eval, hz]
        exact h.trans (EncodedNatWriter_private_collectBit_eval s h6 hbase)
      have hf (r : ℕ) (hr : CollectFrame r) (ha : r ≠ d) : t r = s r := by
        rw [he, writeReg_diff _ _ _ _ hr.2.2.2, writeReg_diff _ _ _ _ hr.1,
          writeReg_diff _ _ _ _ ha]
        exact quotientSize_frame s r hr.2.1 hr.2.2.1
      have hq : t 7 = s 7/2 := by rw [he, writeReg_diff _ _ _ _ (by decide : (7 : ℕ) ≠ 25), writeReg_same]
      have h25 : t 25 = s 25+1 := by rw [he, writeReg_same]
      have h26 : t 26 = s 26 := hf 26 (by decide) (by omega)
      have h6' : t 6 = 2 := (hf 6 (by decide) (by omega)).trans h6
      have hadr : t 26+t 25 = d+1 := by rw [h26,h25]; unfold d; omega
      have hb : (s 7).bits.length = (t 7).bits.length+1 := by rw [hbits, List.length_cons, hq]
      have htail := ih t h6' (by omega) (by omega)
        (by rw [hq]; exact (Nat.div_le_self _ _).trans hnum) (by unfold d at *; omega)
      let u := loopEval collectBitStep k t
      have hu : DigitsCollected t u := htail.1
      have hu' : DigitsCollected s u := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [Nat.add_zero, hbits, List.getElem_cons_zero]
            change u d = _
            rw [hu.frame _ (by unfold CollectFrame; omega) (Or.inl (by omega)), he,
              writeReg_diff _ _ _ _ (by omega : d ≠ 25),
              writeReg_diff _ _ _ _ (by omega : d ≠ 7), writeReg_same, Nat.mod_two_of_bodd]
            cases (s 7).bodd <;> rfl
          | succ i =>
            have hi' : i < (t 7).bits.length := by omega
            have hh := hu.digits i hi'
            rw [hadr] at hh
            have he' : s 26+s 25+(i+1) = d+1+i := by unfold d; omega
            rw [he']
            simp only [hbits, List.getElem_cons_succ]
            simpa only [hq] using hh
        · rw [hu.width, h25, hb]; omega
        · intro r hr hr'
          have hrd : r ≠ d := by unfold d; omega
          apply (hu.frame r hr ?_).trans (hf r hr hrd)
          rcases hr' with hl | hh
          · left; unfold d at *; omega
          · right; unfold d at *; omega
      refine ⟨?_, ?_⟩
      · simpa only [loopEval_succ, u, t] using hu'
      · intro j hj
        cases j with
        | zero => simpa only [loopEval_zero] using htest s h6 hbase hnum (by omega)
        | succ j =>
          rw [loopEval_succ]
          exact htail.2 j (Nat.lt_of_succ_lt_succ hj)


structure WordReady (s τ : Store) : Prop where
  digits : BitsFrom τ (s 26) (s 24).bits
  width : τ 25 = (s 24).size
  frame : ∀ r, r ≠ 6 → CollectFrame r →
    r < s 26 ∨ s 26+(s 24).size ≤ r → τ r = s r

theorem EncodedNatWriter_private_size_le_value (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega

theorem collectNatBits_correct_bounded (B : ℕ) (s : Store)
    (hbase : 26 < s 26) (hn : s 24 ≤ B) (hstore : s 26 + (s 24).size + 1 ≤ B) :
    WordReady s (collectNatBits.eval s) ∧ ProgramBoundedIn B s collectNatBits := by
  let t := writeReg (writeReg (writeReg s 6 2) 7 (s 24)) 25 0
  have ht6 : t 6 = 2 := by simp [t, writeReg_diff]
  have ht7 : t 7 = s 24 := by simp [t, writeReg_diff]
  have ht25 : t 25 = 0 := by simp [t]
  have ht26 : t 26 = s 26 := by simp [t, writeReg_diff]
  have ht24 : t 24 = s 24 := by simp [t, writeReg_diff]
  have h := EncodedNatWriter_private_collectLoop t B (s 24) ht6 (by omega)
    (by rw [ht7, Nat.size_eq_bits_len]; exact EncodedNatWriter_private_size_le_value _) (by omega)
    (by rw [ht26, ht25, Nat.add_zero, ht7, Nat.size_eq_bits_len]; exact hstore)
  have he : collectNatBits.eval s = loopEval collectBitStep (s 24) t := by
    simp only [collectNatBits, eval_seq, eval_forN, eval_assign, Expr.eval]
    change loopEval collectBitStep (t 24) t = _
    rw [ht24]
  refine ⟨?_, ?_⟩
  · rw [he]
    refine ⟨by simpa only [ht26, ht25, ht7, Nat.add_zero] using h.1.digits,
      by simpa only [ht25, ht7, Nat.zero_add, Nat.size_eq_bits_len] using h.1.width, ?_⟩
    intro r hr hr' houtside
    have hh := h.1.frame r hr'
      (by simpa only [ht26, ht25, ht7, Nat.add_zero, Nat.size_eq_bits_len] using houtside)
    exact hh.trans (by
      simp only [t, writeReg_diff _ _ _ _ hr'.2.2.2, writeReg_diff _ _ _ _ hr'.1,
        writeReg_diff _ _ _ _ hr])
  · simp only [collectNatBits, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨⟨show 6 ≤ B by omega, show 2 ≤ B by omega⟩,
      ⟨show 7 ≤ B by omega, show 24 ≤ B by omega⟩,
      ⟨show 25 ≤ B by omega, Nat.zero_le _⟩,
      show 24 ≤ B by omega, fun j hj => h.2 j (by change j < t 24 at hj; rwa [ht24] at hj)⟩

theorem collectNatBits_scanFree : ScanFree collectNatBits :=
  ⟨trivial, trivial, trivial, ⟨quotientSize_scanFree, trivial, trivial, ScanFree_incr _⟩, trivial⟩

end ExplicitDivision.TheoremOne


