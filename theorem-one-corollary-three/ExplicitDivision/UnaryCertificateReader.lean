module

public import Mathlib
public import ExplicitDivision.QuotientSize

/-! A unary certificate is scanned once. Every true bit commits the pending
integer to the next arena cell. The pending count is retained so the verifier
can reject a certificate ending in an unterminated integer. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)
open Section33

def unaryResult (count : ℕ) : Bits → ℕ × List ℕ
  | [] => (count, [])
  | false :: bits => unaryResult (count + 1) bits
  | true :: bits =>
    let r := unaryResult 0 bits
    (r.1, count :: r.2)

theorem readUnaryFrom_result (n : ℕ) (bits : Bits) :
    SuccessorTable.readUnaryFrom n bits =
      if (unaryResult n bits).1 = 0 then some (unaryResult n bits).2 else none := by
  induction bits generalizing n with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · simpa only [SuccessorTable.readUnaryFrom, unaryResult] using ih (n + 1)
    · simp only [SuccessorTable.readUnaryFrom, unaryResult, ih 0]
      split <;> rfl

theorem unaryResult_length_le (count : ℕ) (bits : Bits) :
    (unaryResult count bits).2.length ≤ bits.length := by
  induction bits generalizing count with
  | nil => simp [unaryResult]
  | cons b bits ih =>
    cases b
    · exact (ih (count + 1)).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih 0)

def commitUnary : Program :=
  .seq (.assignInd (.reg 22) (.reg 17)) (.seq (incr 22) (.assign 17 (.const 0)))

def unaryBitStep : Program :=
  .seq (.ifNZ (.regInd (.reg 19)) commitUnary (incr 17)) (incr 19)

def scanUnary : Program := .forN (.reg 20) unaryBitStep

abbrev UnaryFrame (r : ℕ) : Prop := r ≠ 17 ∧ r ≠ 19 ∧ r ≠ 22

structure UnaryLoaded (σ τ : Store) (bits : Bits) : Prop where
  inputCursor : τ 19 = σ 19 + bits.length
  pending : τ 17 = (unaryResult (σ 17) bits).1
  destCursor : τ 22 = σ 22 + (unaryResult (σ 17) bits).2.length
  rows : ∀ i (hi : i < (unaryResult (σ 17) bits).2.length),
    τ (σ 22 + i) = (unaryResult (σ 17) bits).2[i]
  frame : ∀ r < σ 22, UnaryFrame r → τ r = σ r

theorem UnaryCertificateReader_private_unaryBitStep_false (σ : Store) (h : σ (σ 19) = 0) :
    unaryBitStep.eval σ = writeReg (writeReg σ 17 (σ 17 + 1)) 19 (σ 19 + 1) := by
  simp [unaryBitStep, Expr.eval, eval_seq, incr_eval, writeReg_diff, h]

theorem UnaryCertificateReader_private_unaryBitStep_true (σ : Store) (h : σ (σ 19) = 1) (hd : 22 < σ 22) :
    unaryBitStep.eval σ =
      writeReg (writeReg (writeReg (writeReg σ (σ 22) (σ 17)) 22 (σ 22 + 1)) 17 0)
        19 (σ 19 + 1) := by
  have he : 22 ≠ σ 22 := by omega
  have hc : 19 ≠ σ 22 := by omega
  simp [unaryBitStep, commitUnary, Expr.eval, eval_seq, eval_assignInd, eval_assign, h, incr_eval,
    writeReg_diff _ _ _ _ he, writeReg_diff _ _ _ _ hc, writeReg_diff]

theorem UnaryCertificateReader_private_unaryBitStep_bounded (B : ℕ) (σ : Store)
    (hd : 22 < σ 22) (hcursor : σ 19 + 1 ≤ B) (hdest : σ 22 + 1 ≤ B)
    (hcount : σ 17 + 1 ≤ B) (hbit : σ (σ 19) ≤ 1) :
    ProgramBoundedIn B σ unaryBitStep := by
  let t := writeReg σ (σ 22) (σ 17)
  have ht : t 22 = σ 22 := writeReg_diff _ _ _ _ (by omega)
  have write : ProgramBoundedIn B σ (.assignInd (.reg 22) (.reg 17)) :=
    ⟨show 22 ≤ B by omega, show 17 ≤ B by omega, show σ 22 ≤ B by omega⟩
  have grow : ProgramBoundedIn B t (incr 22) := incr_bounded (by omega) hdest ht
  have reset : ProgramBoundedIn B ((incr 22).eval t) (.assign 17 (.const 0)) :=
    ⟨show 17 ≤ B by omega, Nat.zero_le _⟩
  have commit : ProgramBoundedIn B σ commitUnary := by
    simp only [commitUnary, programBoundedIn_seq_iff, eval_assignInd, Expr.eval]
    exact ⟨write, grow, reset⟩
  have increment : ProgramBoundedIn B σ (incr 17) := incr_bounded (by omega) hcount rfl
  have he : (Program.ifNZ (.regInd (.reg 19)) commitUnary (incr 17)).eval σ 19 = σ 19 := by
    have hc : 19 ≠ σ 22 := by omega
    by_cases h : σ (σ 19) = 0
    · simp [Expr.eval, h, incr_eval, writeReg_diff]
    · simp [Expr.eval, h, commitUnary, eval_seq, eval_assign, eval_assignInd,
        incr_eval, writeReg_diff _ _ _ _ hc, writeReg_diff]
  exact ⟨⟨⟨show 19 ≤ B by omega, show σ 19 ≤ B by omega⟩, commit, increment⟩,
    incr_bounded (by omega) hcursor he⟩

theorem UnaryCertificateReader_private_unaryLoop_correct_bounded (B : ℕ) (bits : Bits) (σ : Store)
    (hbase : 22 < σ 19) (hbits : BitsFrom σ (σ 19) bits)
    (hsep : σ 19 + bits.length ≤ σ 22)
    (hdest : σ 22 + bits.length ≤ B) (hcount : σ 17 + bits.length ≤ B) :
    UnaryLoaded σ (loopEval unaryBitStep bits.length σ) bits ∧
      (∀ k < bits.length, ProgramBoundedIn B (loopEval unaryBitStep k σ) unaryBitStep) := by
  induction bits generalizing σ with
  | nil =>
    simp only [List.length_nil, loopEval_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
    exact ⟨by simp, rfl, by simp [unaryResult], fun _ h => by simp [unaryResult] at h, fun _ _ _ => rfl⟩
  | cons bit bits ih =>
    let s := unaryBitStep.eval σ
    have h := bitsFrom_cons σ (σ 19) bit bits hbits
    simp only [List.length_cons] at hsep hdest hcount
    have hbnd := UnaryCertificateReader_private_unaryBitStep_bounded B σ (by omega) (by omega) (by omega) (by omega)
      (by rw [h.1]; split <;> omega)
    have hcursor : s 19 = σ 19 + 1 := by
      cases bit
      · simp [s, UnaryCertificateReader_private_unaryBitStep_false _ (by simpa using h.1)]
      · simp [s, UnaryCertificateReader_private_unaryBitStep_true _ (by simpa using h.1) (by omega)]
    have ha : s 17 = if bit then 0 else σ 17 + 1 := by
      cases bit
      · simp [s, UnaryCertificateReader_private_unaryBitStep_false _ (by simpa using h.1), writeReg_diff]
      · simp [s, UnaryCertificateReader_private_unaryBitStep_true _ (by simpa using h.1) (by omega), writeReg_diff]
    have hd : s 22 = σ 22 + (if bit then 1 else 0) := by
      cases bit
      · simp [s, UnaryCertificateReader_private_unaryBitStep_false _ (by simpa using h.1), writeReg_diff]
      · simp [s, UnaryCertificateReader_private_unaryBitStep_true _ (by simpa using h.1) (by omega), writeReg_diff]
    have hf (r : ℕ) (hr : r < σ 22) (hreg : UnaryFrame r) : s r = σ r := by
      change unaryBitStep.eval σ r = σ r
      cases bit
      · rw [UnaryCertificateReader_private_unaryBitStep_false _ (by simpa using h.1),
          writeReg_diff _ _ _ _ hreg.2.1, writeReg_diff _ _ _ _ hreg.1]
      · rw [UnaryCertificateReader_private_unaryBitStep_true _ (by simpa using h.1) (by omega),
          writeReg_diff _ _ _ _ hreg.2.1, writeReg_diff _ _ _ _ hreg.1,
          writeReg_diff _ _ _ _ hreg.2.2, writeReg_diff _ _ _ _ (by omega : r ≠ σ 22)]
    have ht : BitsFrom s (s 19) bits := by
      rw [hcursor]
      apply bitsFrom_of_eq_on (hb := h.2)
      intro i hi
      exact hf _ (by omega) ⟨by omega, by omega, by omega⟩
    have hrest := ih s (by omega) ht (by omega)
      (by rw [hd]; split <;> omega) (by rw [ha]; split <;> omega)
    let t := loopEval unaryBitStep bits.length s
    have hpost : UnaryLoaded s t bits := hrest.1
    have hT : UnaryLoaded σ t (bit :: bits) := by
      have hframe (r : ℕ) (hr : r < σ 22) (hreg : UnaryFrame r) : t r = σ r :=
        (hpost.frame r (by omega) hreg).trans (hf r hr hreg)
      have hcur : t 19 = σ 19 + (bit :: bits).length := by
        rw [hpost.inputCursor, hcursor, List.length_cons]
        omega
      cases bit with
      | false =>
        have hcnt : s 17 = σ 17 + 1 := ha
        have hdst : s 22 = σ 22 := by simpa using hd
        exact ⟨hcur, by simpa only [unaryResult, hcnt] using hpost.pending,
          by simpa only [unaryResult, hcnt, hdst] using hpost.destCursor,
          by simpa only [unaryResult, hcnt, hdst] using hpost.rows, hframe⟩
      | true =>
        have hcnt : s 17 = 0 := ha
        have hdst : s 22 = σ 22 + 1 := hd
        refine ⟨hcur, ?_, ?_, ?_, hframe⟩
        · rw [hpost.pending, hcnt]; rfl
        · rw [hpost.destCursor, hcnt, hdst, unaryResult, List.length_cons]; omega
        · intro i hi
          cases i with
          | zero =>
            simp only [unaryResult, List.getElem_cons_zero, Nat.add_zero]
            rw [hpost.frame _ (by omega) ⟨by omega, by omega, by omega⟩]
            change unaryBitStep.eval σ (σ 22) = _
            rw [UnaryCertificateReader_private_unaryBitStep_true _ (by simpa using h.1) (by omega),
              writeReg_diff _ _ _ _ (by omega : σ 22 ≠ 19),
              writeReg_diff _ _ _ _ (by omega : σ 22 ≠ 17),
              writeReg_diff _ _ _ _ (by omega : σ 22 ≠ 22), writeReg_same]
          | succ i =>
            have hi' : i < (unaryResult (s 17) bits).2.length := by
              simpa only [unaryResult, List.length_cons, Nat.add_lt_add_iff_right, hcnt] using hi
            have he := hpost.rows i hi'
            simp only [unaryResult, List.getElem_cons_succ]
            simpa only [hdst, hcnt, Nat.add_assoc, Nat.add_comm 1 i] using he
    refine ⟨?_, ?_⟩
    · simpa only [List.length_cons, loopEval_succ, t, s] using hT
    · intro k hk
      cases k with
      | zero => simpa only [loopEval_zero] using hbnd
      | succ k =>
        rw [loopEval_succ]
        exact hrest.2 k (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)

theorem scanUnary_correct_bounded (B : ℕ) (bits : Bits) (σ : Store)
    (hlen : σ 20 = bits.length) (hbase : 22 < σ 19) (hbits : BitsFrom σ (σ 19) bits)
    (hsep : σ 19 + bits.length ≤ σ 22)
    (hdest : σ 22 + bits.length ≤ B) (hcount : σ 17 + bits.length ≤ B) :
    UnaryLoaded σ (scanUnary.eval σ) bits ∧ ProgramBoundedIn B σ scanUnary := by
  obtain ⟨h, hb⟩ := UnaryCertificateReader_private_unaryLoop_correct_bounded B bits σ hbase hbits hsep hdest hcount
  refine ⟨?_, show 20 ≤ B from by omega, ?_⟩
  · simpa only [scanUnary, eval_forN, Expr.eval_reg, hlen] using h
  · intro k hk
    exact hb k (by simpa only [Expr.eval_reg, hlen] using hk)

theorem scanUnary_scanFree : ScanFree scanUnary :=
  ⟨⟨⟨trivial, ScanFree_incr _, trivial⟩, ScanFree_incr _⟩, ScanFree_incr _⟩

end ExplicitDivision.TheoremOne

