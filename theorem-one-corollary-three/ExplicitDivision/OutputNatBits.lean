module

public import Mathlib
public import ExplicitDivision.EncodedNatWriter

/-! Emit the exact self-delimiting binary encoding of a successor numeral.
Register 27 is the output cursor. The digit arena is below that cursor. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

def outputCellExpr : Expr := .add (.reg 27) (.reg 28)

def widthWithMarker : Expr := .add (.reg 25) (.const 1)

def sourceDigitExpr : Expr :=
  .regInd (.add (.reg 26) (.sub (.reg 28) widthWithMarker))

def emitBitStep : Program :=
  .ifNZ (.lt (.reg 28) (.reg 25)) (.assignInd outputCellExpr (.const 0))
    (.ifNZ (.eq (.reg 28) (.reg 25)) (.assignInd outputCellExpr (.const 1))
      (.assignInd outputCellExpr sourceDigitExpr))

def setWordLength : Program :=
  .assign 29 (.add (.mul (.const 2) (.reg 25)) (.const 1))

def emitWord : Program :=
  .seq setWordLength (.seq (forCnt 28 29 emitBitStep)
    (.assign 27 (.add (.reg 27) (.reg 29))))

def writeEncodedNat : Program := .seq collectNatBits emitWord

theorem OutputNatBits_private_emitBitStep_eval (s : Store) :
    emitBitStep.eval s = writeReg s (s 27+s 28)
      (if s 28 < s 25 then 0 else if s 28 = s 25 then 1
        else s (s 26+(s 28-(s 25+1)))) := by
  by_cases h : s 28 < s 25 <;> by_cases he : s 28 = s 25 <;>
    simp [emitBitStep, outputCellExpr, sourceDigitExpr, widthWithMarker, Expr.eval,
      eval_assignInd, h, he]

theorem OutputNatBits_private_encodedBit (n j : ℕ) (h : j < (Section33.encodeNat n).length) :
    (Section33.encodeNat n)[j] =
      if j < n.size then false else if j = n.size then true else
        n.bits.getD (j-(n.size+1)) false := by
  unfold Section33.encodeNat
  by_cases hl : j < n.size
  · rw [ite_eq_left hl, List.getElem_append_left (by simpa using hl)]
    simp
  · rw [ite_eq_right hl, List.getElem_append_right (by simpa using Nat.le_of_not_gt hl)]
    have hw : (List.replicate n.size false).length = n.size := by simp
    simp only [hw]
    by_cases he : j = n.size
    · simp [he]
    · have hp : n.size+1 ≤ j := by omega
      have hh : j-n.size = (j-(n.size+1))+1 := by omega
      simp only [ite_eq_right he, hh, List.getElem_cons_succ]
      have ht : j-(n.size+1) < n.bits.length := by
        rw [Nat.size_eq_bits_len]
        rw [Section33.encodeNat_length] at h
        omega
      rw [List.getD_eq_getElem _ false ht]

theorem OutputNatBits_private_emitBitStep_bounded (B : ℕ) (s : Store)
    (hB : 29 ≤ B) (hWidth : s 25+1 ≤ B) (hs : s 26 ≤ s 27)
    (h : s 27 + s 28 ≤ B) : ProgramBoundedIn B s emitBitStep := by
  have ha : ExprBoundedIn B s outputCellExpr :=
    ⟨show 27 ≤ B by omega, show 28 ≤ B by omega, h⟩
  have hb : ExprBoundedIn B s widthWithMarker :=
    ⟨show 25 ≤ B by omega, show 1 ≤ B by omega, hWidth⟩
  have hsub : ExprBoundedIn B s (.sub (.reg 28) widthWithMarker) :=
    ⟨show 28 ≤ B by omega, hb, show s 28 ≤ B by omega⟩
  have hx : s 26 + (s 28 - (s 25+1)) ≤ B := by omega
  have hd : ExprBoundedIn B s sourceDigitExpr :=
    ⟨⟨show 26 ≤ B by omega, hsub, hx⟩, hx⟩
  have hreg : ExprBoundedIn B s (.reg 28) ∧ ExprBoundedIn B s (.reg 25) :=
    ⟨show 28 ≤ B by omega, show 25 ≤ B by omega⟩
  exact ⟨hreg, ⟨ha, Nat.zero_le _, h⟩, hreg, ⟨ha, show 1 ≤ B by omega, h⟩, ⟨ha, hd, h⟩⟩

theorem OutputNatBits_private_emitBitStep_scanFree : ScanFree emitBitStep :=
  ⟨trivial, trivial, trivial⟩

theorem emitBytes (B : ℕ) (s : Store) (n : ℕ)
    (hwidth : s 25 = n.size) (hbase : 29 < s 26)
    (hsep : s 26 + n.size ≤ s 27) (hbound : s 27+(Section33.encodeNat n).length+1 ≤ B)
    (hdigits : BitsFrom s (s 26) n.bits) (hvalues : StoreValuesLe B s) :
    let τ := emitWord.eval s
    BitsFrom τ (s 27) (Section33.encodeNat n) ∧
      τ 27 = s 27 + (Section33.encodeNat n).length ∧ ProgramBoundedIn B s emitWord ∧
        ∀ r < s 27, r = 26 ∨ 30 ≤ r → τ r = s r := by
  let src := s 26
  let dst := s 27
  let size := (Section33.encodeNat n).length
  let inp := writeReg s 29 size
  have hl : size = 2*n.size+1 := Section33.encodeNat_length n
  have hB : 29 ≤ B := by omega
  have hset : setWordLength.eval s = inp := by
    simp only [setWordLength, eval_assign, Expr.eval, hwidth, ← hl, inp]
  let Q (τ : Store) : Prop :=
    τ 25 = n.size ∧ τ 26 = src ∧ τ 27 = dst ∧ τ 29 = size ∧ BitsFrom τ src n.bits ∧
      ∀ r < dst, r = 26 ∨ 30 ≤ r → τ r = s r
  let P (i : ℕ) (τ : Store) : Prop :=
    ∀ j (h : j < size), j < i →
      τ (dst+j) = if (Section33.encodeNat n)[j] then 1 else 0
  have hQ : Q inp := by
    refine ⟨by simp [inp, writeReg_diff, hwidth], by simp [inp, src, writeReg_diff],
      by simp [inp, dst, writeReg_diff], by simp [inp], ?_, ?_⟩
    · exact bitsFrom_of_eq_on (fun i _ => writeReg_diff _ _ _ _ (by omega)) hdigits
    · intro r hr hr'
      exact writeReg_diff _ _ _ _ (by omega)
  have hstep : CntStep 28 29 emitBitStep size B Q P := by
    refine ⟨by decide, by omega, by omega, hB, OutputNatBits_private_emitBitStep_scanFree, ?_, ?_,
      fun τ h => h.2.2.2.1, ?_, ?_⟩
    · intro τ v h
      refine ⟨(writeReg_diff _ _ _ _ (by decide : (25 : ℕ) ≠ 28)).trans h.1,
        (writeReg_diff _ _ _ _ (by decide : (26 : ℕ) ≠ 28)).trans h.2.1,
        (writeReg_diff _ _ _ _ (by decide : (27 : ℕ) ≠ 28)).trans h.2.2.1,
        (writeReg_diff _ _ _ _ (by decide : (29 : ℕ) ≠ 28)).trans h.2.2.2.1,
        bitsFrom_of_eq_on (fun _ _ => writeReg_diff _ _ _ _ (by omega)) h.2.2.2.2.1, ?_⟩
      intro r hr hr'
      exact (writeReg_diff _ _ _ _ (by omega : r ≠ 28)).trans (h.2.2.2.2.2 r hr hr')
    · intro j τ v hp i hi hij
      rw [writeReg_diff _ _ _ _ (by omega : dst+i ≠ 28)]
      exact hp i hi hij
    · intro j hj τ hjτ hq hp _
      let bit := if j < n.size then 0 else if j = n.size then 1 else τ (src+(j-(n.size+1)))
      have hw : emitBitStep.eval τ = writeReg τ (dst+j) bit := by
        rw [OutputNatBits_private_emitBitStep_eval, hq.1, hq.2.1, hq.2.2.1, hjτ]
      have hf (r : ℕ) (hr : r ≠ dst+j) : emitBitStep.eval τ r = τ r := by
        rw [hw, writeReg_diff _ _ _ _ hr]
      refine ⟨⟨(hf 25 (by omega)).trans hq.1, (hf 26 (by omega)).trans hq.2.1,
        (hf 27 (by omega)).trans hq.2.2.1, (hf 29 (by omega)).trans hq.2.2.2.1, ?_, ?_⟩,
        (hf 28 (by omega)).trans hjτ, ?_⟩
      · apply bitsFrom_of_eq_on (hb := hq.2.2.2.2.1)
        intro i hi
        have hwidth := Nat.size_eq_bits_len n
        apply hf
        omega
      · intro r hr hr'
        exact (hf r (by omega)).trans (hq.2.2.2.2.2 r hr hr')
      · intro i hi hij
        by_cases he : i = j
        · subst i
          rw [hw, writeReg_same, OutputNatBits_private_encodedBit n j hj]
          by_cases hlt : j < n.size
          · simp [bit, hlt]
          · by_cases heq : j = n.size
            · simp [bit, heq, hlt]
            · have hidx : j-(n.size+1) < n.bits.length := by
                rw [Nat.size_eq_bits_len]; omega
              have hh := hq.2.2.2.2.1 _ hidx
              simp only [bit, ite_eq_right hlt, ite_eq_right heq,
                List.getD_eq_getElem _ false hidx, hh]
        · rw [hf _ (by omega)]
          exact hp i hi (by omega)
    · intro j hj τ hjτ hq _ _
      apply OutputNatBits_private_emitBitStep_bounded B τ hB
      · rw [hq.1]; omega
      · rw [hq.2.1, hq.2.2.1]; omega
      · rw [hq.2.2.1, hjτ]; omega
  have hinit : StoreValuesLe B inp := storeValuesLe_writeReg hvalues 29 (by omega)
  have hout := forCnt_eval hstep inp hQ (by intro j _ hh; omega) hinit
  let τ := (forCnt 28 29 emitBitStep).eval inp
  have hlp : ProgramBoundedIn B inp (forCnt 28 29 emitBitStep) :=
    forCnt_bounded hstep inp hQ (by intro j _ hh; omega) hinit
  have ho : Q τ := hout.1
  let u := writeReg τ 27 (dst+size)
  have he : emitWord.eval s = u := by
    rw [emitWord, eval_seq, hset, eval_seq, eval_assign, Expr.eval]
    change writeReg τ 27 (τ 27+τ 29) = _
    rw [ho.2.2.1, ho.2.2.2.1]
  have hsizeprep : ProgramBoundedIn B s setWordLength := by
    have hm : ExprBoundedIn B s (.mul (.const 2) (.reg 25)) :=
      ⟨show 2 ≤ B by omega, show 25 ≤ B by omega, show 2*s 25 ≤ B by omega⟩
    exact ⟨hB, hm, show 1 ≤ B by omega, show 2*s 25+1 ≤ B by omega⟩
  have hu : ProgramBoundedIn B τ (.assign 27 (.add (.reg 27) (.reg 29))) :=
    ⟨show 27 ≤ B by omega, show 27 ≤ B by omega, hB,
      show τ 27+τ 29 ≤ B by rw [ho.2.2.1, ho.2.2.2.1]; omega⟩
  dsimp only
  rw [he]
  refine ⟨?_, writeReg_same _ _ _, ?_, ?_⟩
  · intro j hj
    unfold u
    rw [writeReg_diff _ _ _ _ (by omega : dst+j ≠ 27)]
    exact hout.2.1 j hj hj
  · simp only [emitWord, programBoundedIn_seq_iff, hset]
    exact ⟨hsizeprep, hlp, hu⟩
  · intro r hr hr'
    unfold u
    rw [writeReg_diff _ _ _ _ (by omega : r ≠ 27)]
    exact ho.2.2.2.2.2 r hr hr'

theorem writeEncodedNat_correct_bounded (B : ℕ) (s : Store) (hV : StoreValuesLe B s)
    (hs : 29 < s 26) (hsep : s 26 + (s 24).size ≤ s 27)
    (hbound : s 27+(Section33.encodeNat (s 24)).length+1 ≤ B) :
    let τ := writeEncodedNat.eval s
    BitsFrom τ (s 27) (Section33.encodeNat (s 24)) ∧
      τ 27 = s 27+(Section33.encodeNat (s 24)).length ∧
      ProgramBoundedIn B s writeEncodedNat ∧
        ∀ r < s 27, r = 26 ∨ 30 ≤ r →
          r < s 26 ∨ s 26 + (s 24).size ≤ r → τ r = s r := by
  let t := collectNatBits.eval s
  have hp := collectNatBits_correct_bounded B s (by omega) (hV 24) (by omega)
  have hb : 1 ≤ B := by omega
  have hvalues : StoreValuesLe B t :=
    program_eval_storeValuesLe s collectNatBits hb hV hp.2 collectNatBits_scanFree
  have h26 : t 26 = s 26 := hp.1.frame _ (by decide) (by decide) (Or.inl (by omega))
  have h27 : t 27 = s 27 := hp.1.frame _ (by decide) (by decide) (Or.inl (by omega))
  have hd := emitBytes B t (s 24) hp.1.width (by omega) (by omega) (by omega)
    (by simpa only [h26] using hp.1.digits) hvalues
  have he : writeEncodedNat.eval s = emitWord.eval t := by simp only [writeEncodedNat, eval_seq, t]
  dsimp only
  rw [he]
  refine ⟨by simpa only [h27] using hd.1, by simpa only [h27] using hd.2.1,
    ⟨hp.2, hd.2.2.1⟩, ?_⟩
  intro r hr hr' hdigit
  exact (hd.2.2.2 r (by omega) hr').trans
    (hp.1.frame r (by omega) ⟨by omega, by omega, by omega, by omega⟩ hdigit)

theorem writeEncodedNat_scanFree : ScanFree writeEncodedNat :=
  ⟨collectNatBits_scanFree, trivial, ScanFree_forCnt OutputNatBits_private_emitBitStep_scanFree, trivial⟩

end ExplicitDivision.TheoremOne

