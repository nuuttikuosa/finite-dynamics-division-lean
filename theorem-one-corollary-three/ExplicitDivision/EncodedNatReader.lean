module

public import Mathlib
public import ExplicitDivision.TheoremOneEncoding
public import NPComplete.RAMToTM.Generic.BitDecode
public import NPComplete.RAMToTM.Generic.Api.CountedLoop

/-! Read the self-delimiting binary integers used by the successor-table encoding.
Registers 17–21 hold the accumulator, place value, cursor, width and unary
terminator flag. Register 0 supplies the input length to the unary reader. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

def digitValue : Bits → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * digitValue rest

theorem digitValue_natBits (n : ℕ) : digitValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [digitValue]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, digitValue, ih]
    cases b <;> simp [Nat.bit] <;> omega

theorem EncodedNatReader_private_digitValue_lt (bits : Bits) : digitValue bits < (2 : ℕ) ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    rw [digitValue, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

def digitStep : Program :=
  .seq (.assign 17 (.add (.reg 17) (.mul (.reg 18) (.regInd (.reg 19)))))
    (.seq (.assign 18 (.mul (.const 2) (.reg 18))) (incr 19))

def readDigits : Program :=
  .seq (.assign 17 (.const 0))
    (.seq (.assign 18 (.const 1)) (.forN (.reg 20) digitStep))

def readEncodedNat : Program := .seq (readUnaryProgAt 19 20 21 0) readDigits

theorem EncodedNatReader_private_digitStep_eval (σ : Store) :
    digitStep.eval σ =
      writeReg (writeReg (writeReg σ 17 (σ 17 + σ 18 * σ (σ 19))) 18 (2 * σ 18)) 19
        (σ 19 + 1) := by
  simp [digitStep, eval_seq, eval_assign, Expr.eval, incr_eval, writeReg_diff]

theorem EncodedNatReader_private_digitStep_frame (σ : Store) (r : ℕ)
    (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19) :
    digitStep.eval σ r = σ r := by
  rw [EncodedNatReader_private_digitStep_eval, writeReg_diff _ _ _ _ h19, writeReg_diff _ _ _ _ h18,
    writeReg_diff _ _ _ _ h17]

theorem EncodedNatReader_private_digitLoop_frame (σ : Store) (k r : ℕ)
    (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19) :
    loopEval digitStep k σ r = σ r := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ_snoc, EncodedNatReader_private_digitStep_frame _ _ h17 h18 h19, ih]

theorem EncodedNatReader_private_digitLoop_correct (bits : Bits) (σ : Store) (hbase : 21 < σ 19)
    (hbits : BitsFrom σ (σ 19) bits) :
    let τ := loopEval digitStep bits.length σ
    τ 17 = σ 17 + σ 18 * digitValue bits ∧ τ 18 = σ 18 * 2 ^ bits.length ∧
      τ 19 = σ 19 + bits.length := by
  induction bits generalizing σ with
  | nil => simp [digitValue]
  | cons b bs ih =>
    let s := digitStep.eval σ
    have h := bitsFrom_cons σ (σ 19) b bs hbits
    have hc : s 19 = σ 19 + 1 := by simp [s, EncodedNatReader_private_digitStep_eval]
    have hp : s 18 = 2 * σ 18 := by simp [s, EncodedNatReader_private_digitStep_eval, writeReg_diff]
    have ha : s 17 = σ 17 + σ 18 * (if b then 1 else 0) := by
      simp [s, EncodedNatReader_private_digitStep_eval, writeReg_diff, h.1]
    have hbits' : BitsFrom s (s 19) bs := by
      rw [hc]
      apply bitsFrom_of_eq_on (hb := h.2)
      intro i hi
      apply EncodedNatReader_private_digitStep_frame <;> omega
    have hr := ih s (by omega) hbits'
    dsimp only [List.length_cons]
    rw [loopEval_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [show loopEval digitStep bs.length s 17 = _ from hr.1, ha, hp, digitValue]
      ring
    · rw [show loopEval digitStep bs.length s 18 = _ from hr.2.1, hp, pow_succ]
      ring
    · rw [show loopEval digitStep bs.length s 19 = _ from hr.2.2, hc]
      omega

def EncodedNatReader_private_initDigits (σ : Store) : Store := writeReg (writeReg σ 17 0) 18 1

theorem EncodedNatReader_private_readDigits_eval (σ : Store) :
    readDigits.eval σ = loopEval digitStep (σ 20) (EncodedNatReader_private_initDigits σ) := by
  simp [readDigits, EncodedNatReader_private_initDigits, eval_seq, eval_forN, eval_assign, Expr.eval, writeReg_diff]

theorem readDigits_frame (σ : Store) (r : ℕ) (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19) :
    readDigits.eval σ r = σ r := by
  rw [EncodedNatReader_private_readDigits_eval, EncodedNatReader_private_digitLoop_frame _ _ _ h17 h18 h19,
    EncodedNatReader_private_initDigits, writeReg_diff _ _ _ _ h18, writeReg_diff _ _ _ _ h17]

theorem readDigits_correct (σ : Store) (bits : Bits) (hbase : 21 < σ 19)
    (hsize : σ 20 = bits.length) (hbits : BitsFrom σ (σ 19) bits) :
    readDigits.eval σ 17 = digitValue bits ∧ readDigits.eval σ 19 = σ 19 + bits.length := by
  have hc : EncodedNatReader_private_initDigits σ 19 = σ 19 := by simp [EncodedNatReader_private_initDigits, writeReg_diff]
  have hb : BitsFrom (EncodedNatReader_private_initDigits σ) (EncodedNatReader_private_initDigits σ 19) bits := by
    rw [hc]
    apply bitsFrom_of_eq_on (hb := hbits)
    intro k hk
    unfold EncodedNatReader_private_initDigits
    rw [writeReg_diff _ _ _ _ (by omega : σ 19 + k ≠ 18),
      writeReg_diff _ _ _ _ (by omega : σ 19 + k ≠ 17)]
  have he := EncodedNatReader_private_digitLoop_correct bits (EncodedNatReader_private_initDigits σ) (by omega) hb
  rw [EncodedNatReader_private_readDigits_eval, hsize]
  simpa [EncodedNatReader_private_initDigits, writeReg_diff] using And.intro he.1 he.2.2

theorem EncodedNatReader_private_digitStep_bounded (B : ℕ) (σ : Store) (hB : 22 ≤ B)
    (hcursor : σ 19 + 1 ≤ B) (hdouble : 2 * σ 18 ≤ B)
    (hsum : σ 17 + σ 18 * σ (σ 19) ≤ B) : ProgramBoundedIn B σ digitStep := by
  have hmul : σ 18 * σ (σ 19) ≤ B := by omega
  have hp : ProgramBoundedIn B σ
      (.assign 17 (.add (.reg 17) (.mul (.reg 18) (.regInd (.reg 19))))) := by
    exact ⟨show 17 ≤ B by omega, show 17 ≤ B by omega,
      ⟨show 18 ≤ B by omega, ⟨show 19 ≤ B by omega, show σ 19 ≤ B by omega⟩, hmul⟩, hsum⟩
  let s := writeReg σ 17 (σ 17 + σ 18 * σ (σ 19))
  have hs : s 18 = σ 18 := writeReg_diff _ _ _ _ (by decide)
  have hc : s 19 = σ 19 := writeReg_diff _ _ _ _ (by decide)
  have hq : ProgramBoundedIn B s (.assign 18 (.mul (.const 2) (.reg 18))) := by
    exact ⟨show 18 ≤ B by omega, show 2 ≤ B by omega, show 18 ≤ B by omega,
      by simpa only [Expr.eval, hs] using hdouble⟩
  have hr : ProgramBoundedIn B (writeReg s 18 (2 * s 18)) (incr 19) :=
    incr_bounded (by omega) hcursor
      ((writeReg_diff _ _ _ _ (by decide : (19 : ℕ) ≠ 18)).trans hc)
  simp only [digitStep, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨hp, hq, hr⟩

theorem readDigits_bounded (B : ℕ) (σ : Store) (bits : Bits) (hbase : 21 < σ 19)
    (hsize : σ 20 = bits.length) (hbits : BitsFrom σ (σ 19) bits)
    (hcursor : σ 19 + bits.length ≤ B) (hpow : 2 ^ bits.length ≤ B) :
    ProgramBoundedIn B σ readDigits := by
  let s := EncodedNatReader_private_initDigits σ
  have hc : s 19 = σ 19 := by simp [s, EncodedNatReader_private_initDigits, writeReg_diff]
  have hs : s 20 = bits.length := by simpa [s, EncodedNatReader_private_initDigits, writeReg_diff] using hsize
  have ha : s 17 = 0 := by simp [s, EncodedNatReader_private_initDigits, writeReg_diff]
  have hw : s 18 = 1 := by simp [s, EncodedNatReader_private_initDigits]
  have hloop (i : ℕ) (hi : i < bits.length) :
      ProgramBoundedIn B (loopEval digitStep i s) digitStep := by
    have hp : (bits.take i).length = i := by simp [List.length_take, min_eq_left hi.le]
    have hb : BitsFrom s (s 19) (bits.take i) := by
      intro j hj
      have hj' : j < bits.length := by omega
      rw [hc]
      unfold s EncodedNatReader_private_initDigits
      rw [writeReg_diff _ _ _ _ (by omega : σ 19 + j ≠ 18),
        writeReg_diff _ _ _ _ (by omega : σ 19 + j ≠ 17)]
      simpa only [List.getElem_take] using hbits j hj'
    have hprefix := EncodedNatReader_private_digitLoop_correct (bits.take i) s (by omega) hb
    let τ := loopEval digitStep i s
    have hv : τ 17 = digitValue (bits.take i) ∧ τ 18 = 2^i ∧ τ 19 = σ 19 + i := by
      simpa [hp, ha, hw, hc, τ] using hprefix
    have hd : τ (τ 19) = (if bits[i] then 1 else 0) := by
      rw [hv.2.2]
      have hframe := EncodedNatReader_private_digitLoop_frame s i (σ 19 + i) (by omega) (by omega) (by omega)
      change τ (σ 19 + i) = s (σ 19 + i) at hframe
      rw [hframe]
      simpa only [s, EncodedNatReader_private_initDigits, writeReg_diff _ _ _ _ (by omega : σ 19 + i ≠ 18),
        writeReg_diff _ _ _ _ (by omega : σ 19 + i ≠ 17)] using hbits i hi
    have hiPow : 2 * 2 ^ i ≤ B := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)).trans hpow
    have hval := EncodedNatReader_private_digitValue_lt (bits.take i)
    rw [hp] at hval
    apply EncodedNatReader_private_digitStep_bounded B τ (by omega) (by omega)
    · rw [hv.2.1]
      exact hiPow
    · rw [hv.1, hv.2.1, hd]
      split <;> simp <;> omega
  simp only [readDigits, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨⟨show 17 ≤ B by omega, Nat.zero_le _⟩,
    ⟨show 18 ≤ B by omega, show 1 ≤ B by omega⟩, show 20 ≤ B by omega,
    fun k hk => hloop k (by change k < s 20 at hk; simpa only [hs] using hk)⟩

theorem EncodedNatReader_private_encodeNat_split (n : ℕ) :
    Section33.encodeNat n = NPComplete.BitEncoding.encodeNat n.size ++ n.bits := by
  have hn (k : ℕ) : NPComplete.BitEncoding.encodeNat k = List.replicate k false ++ [true] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [NPComplete.BitEncoding.encodeNat_succ, ih, List.replicate_succ, List.cons_append]
  simp [Section33.encodeNat, hn, List.append_assoc]

theorem readEncodedNat_correct (σ : Store) (n : ℕ) (rest : Bits) (hbase : 21 < σ 19)
    (hlen : n.size + 1 ≤ σ 0)
    (hbits : BitsFrom σ (σ 19) (Section33.encodeNat n ++ rest)) :
    let τ := readEncodedNat.eval σ
    τ 17 = n ∧ τ 19 = σ 19 + (Section33.encodeNat n).length ∧
      BitsFrom τ (τ 19) rest := by
  let s := (readUnaryProgAt 19 20 21 0).eval σ
  rw [EncodedNatReader_private_encodeNat_split, List.append_assoc] at hbits
  have h := readUnaryProgAt_correct (b := σ 19) (c := 19) (k := 20) (d := 21) (lr := 0)
    (by omega) (by omega) hbase (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl hlen hbits
  have hc : s 19 = σ 19 + n.size + 1 := h.1
  have hw : s 20 = n.size := h.2.1
  have hrest := (readUnaryProgAt_frame_rest (c := 19) (k := 20) (d := 21) (lr := 0)
    (by omega : 19 < σ 19) (by omega : 20 < σ 19) hbase hbits).2
  rw [← hc] at hrest
  have hs := bitsFrom_append s (s 19) n.bits rest hrest
  have hw' : s 20 = n.bits.length := hw.trans (Nat.size_eq_bits_len n).symm
  have he := readDigits_correct s n.bits (by omega) hw' hs.1
  have hout : readDigits.eval s 19 = σ 19 + (Section33.encodeNat n).length := by
    rw [he.2, hc, Nat.size_eq_bits_len, Section33.encodeNat_length]
    omega
  have heval : readEncodedNat.eval σ = readDigits.eval s := by
    simp only [readEncodedNat, eval_seq, s]
  dsimp only
  rw [heval]
  refine ⟨he.1.trans (digitValue_natBits n), hout, ?_⟩
  rw [he.2]
  apply bitsFrom_of_eq_on (hb := hs.2)
  intro k hk
  apply readDigits_frame <;> omega

theorem readEncodedNat_frame (σ : Store) (r : ℕ) (hr : r < 17 ∨ 22 ≤ r) :
    readEncodedNat.eval σ r = σ r := by
  rw [readEncodedNat, eval_seq, readDigits_frame _ _ (by omega) (by omega) (by omega)]
  exact readUnaryProgAt_frame 19 20 21 0 r σ (by omega) (by omega) (by omega)

theorem readEncodedNat_bounded (B : ℕ) (σ : Store) (n : ℕ) (rest : Bits)
    (hbase : 21 < σ 19) (hlen : n.size + 1 ≤ σ 0)
    (hbits : BitsFrom σ (σ 19) (Section33.encodeNat n ++ rest))
    (hcursor : σ 19 + (Section33.encodeNat n).length + 1 ≤ B) (hpow : 2 ^ n.size ≤ B) :
    ProgramBoundedIn B σ readEncodedNat := by
  let s := (readUnaryProgAt 19 20 21 0).eval σ
  rw [EncodedNatReader_private_encodeNat_split, List.append_assoc] at hbits
  have h := readUnaryProgAt_correct (b := σ 19) (c := 19) (k := 20) (d := 21) (lr := 0)
    (by omega) (by omega) hbase (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl hlen hbits
  have hc : s 19 = σ 19 + n.size + 1 := h.1
  have hw : s 20 = n.size := h.2.1
  have hrest := (readUnaryProgAt_frame_rest (c := 19) (k := 20) (d := 21) (lr := 0)
    (by omega : 19 < σ 19) (by omega : 20 < σ 19) hbase hbits).2
  rw [← hc] at hrest
  have hs := (bitsFrom_append s (s 19) n.bits rest hrest).1
  have he := Nat.size_eq_bits_len n
  rw [Section33.encodeNat_length] at hcursor
  refine ⟨readUnaryProgAt_bounded (lr := 0) (by omega) (by omega) hbase
    (by decide) (by decide) (by decide) rfl hbits (by omega) (by omega), ?_⟩
  exact readDigits_bounded B s n.bits (by omega) (by omega) hs (by omega) (by rwa [he])

theorem readEncodedNat_scanFree : ScanFree readEncodedNat :=
  ⟨scanFree_readUnaryProgAt _ _ _ _, trivial, trivial, trivial, trivial, trivial⟩

end ExplicitDivision.TheoremOne

