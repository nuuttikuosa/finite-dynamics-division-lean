module

public import Mathlib
public import ExplicitDivision.EncodedNatReader
public import ExplicitDivision.DivisionVerifierSpec

/-! Load lists of encoded numbers into a consecutive arena. Registers 19 and
22 are the input and destination cursors. The whole unread input is kept below
the arena, so writing a row cannot corrupt a later numeral. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)
open Section33

def encodedRows (xs : List ℕ) : Bits := xs.flatMap Section33.encodeNat

def storeWord : Program :=
  .seq readEncodedNat (.seq (.assignInd (.reg 22) (.reg 17)) (incr 22))

def loadRows (countReg : ℕ) : Program := .forN (.reg countReg) storeWord

structure RowsLoaded (σ τ : Store) (xs : List ℕ) (rest : Bits) : Prop where
  inputCursor : τ 19 = σ 19 + (encodedRows xs).length
  destCursor : τ 22 = σ 22 + xs.length
  rows : ∀ i (hi : i < xs.length), τ (σ 22 + i) = xs[i]
  bits : BitsFrom τ (τ 19) rest
  frame : ∀ r < σ 22, r < 17 ∨ 22 < r → τ r = σ r

theorem EncodedRowsReader_private_storeWord_eval (σ : Store) (hsep : 22 < σ 22) :
    let s := readEncodedNat.eval σ
    storeWord.eval σ =
      writeReg (writeReg s (σ 22) (s 17)) 22 (σ 22 + 1) := by
  have h22 := readEncodedNat_frame σ 22 (by decide)
  have hc : 22 ≠ σ 22 := by omega
  simp only [storeWord, eval_seq, eval_assignInd, Expr.eval, incr_eval, h22, writeReg_diff _ _ _ _ hc]

theorem EncodedRowsReader_private_storeWord_frame (σ : Store) (hsep : 22 < σ 22)
    (r : ℕ) (hr : r < 17 ∨ 22 < r) (ha : r ≠ σ 22) :
    storeWord.eval σ r = σ r := by
  rw [EncodedRowsReader_private_storeWord_eval σ hsep, writeReg_diff _ _ _ _ (by omega : r ≠ 22),
    writeReg_diff _ _ _ _ ha]
  exact readEncodedNat_frame σ r (by omega)

theorem EncodedRowsReader_private_storeWord_correct (σ : Store) (n : ℕ) (rest : Bits)
    (hbase : 22 < σ 19) (hlen : n.size + 1 ≤ σ 0)
    (hr : BitsFrom σ (σ 19) (Section33.encodeNat n ++ rest))
    (hsep : σ 19 + (Section33.encodeNat n ++ rest).length ≤ σ 22) :
    RowsLoaded σ (storeWord.eval σ) [n] rest := by
  have h := readEncodedNat_correct σ n rest (by omega) hlen hr
  have hlarge : 22 < σ 22 := by omega
  have he := EncodedRowsReader_private_storeWord_eval σ hlarge
  let s := readEncodedNat.eval σ
  have hc : storeWord.eval σ 19 = s 19 := by
    rw [he, writeReg_diff _ _ _ _ (by decide : (19 : ℕ) ≠ 22),
      writeReg_diff _ _ _ _ (by omega : 19 ≠ σ 22)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hs : s 19 = σ 19 + (Section33.encodeNat n).length := h.2.1
    rw [hc, hs]
    simp [encodedRows]
  · rw [he, writeReg_same]
    rfl
  · intro i hi
    have hz : i = 0 := by simp at hi; omega
    subst i
    simp only [he, Nat.add_zero, writeReg_diff _ _ _ _ (by omega : σ 22 ≠ 22),
      writeReg_same, List.getElem_cons_zero]
    exact h.1
  · rw [hc]
    apply bitsFrom_of_eq_on (hb := h.2.2)
    intro k hk
    have haddr : s 19 + k < σ 22 := by
      have hh : s 19 = σ 19 + (Section33.encodeNat n).length := h.2.1
      simp only [List.length_append] at hsep
      omega
    rw [he, writeReg_diff _ _ _ _ (by have hh := h.2.1; change s 19 = _ at hh; omega
      : s 19 + k ≠ 22), writeReg_diff _ _ _ _ (by omega : s 19 + k ≠ σ 22)]
  · intro r hr hr'
    exact EncodedRowsReader_private_storeWord_frame σ hlarge r hr' (by omega)

theorem EncodedRowsReader_private_storeWord_bounded (B : ℕ) (σ : Store) (n : ℕ) (rest : Bits)
    (hbase : 22 < σ 19) (hlen : n.size + 1 ≤ σ 0)
    (hr : BitsFrom σ (σ 19) (Section33.encodeNat n ++ rest))
    (hsep : σ 19 + (Section33.encodeNat n ++ rest).length ≤ σ 22)
    (hdest : σ 22 + 1 ≤ B) (hpow : 2 ^ n.size ≤ B) :
    ProgramBoundedIn B σ storeWord := by
  let s := readEncodedNat.eval σ
  let t := writeReg s (s 22) (s 17)
  have h22 : s 22 = σ 22 := readEncodedNat_frame σ 22 (by decide)
  have hlarge : 22 < σ 22 := by omega
  have ht : t 22 = σ 22 :=
    (writeReg_diff _ _ _ _ (by omega : 22 ≠ s 22)).trans h22
  have hp : ProgramBoundedIn B σ readEncodedNat := by
    apply readEncodedNat_bounded B σ n rest (by omega) hlen hr _ hpow
    simp only [List.length_append] at hsep
    omega
  have hwrite : ProgramBoundedIn B s (.assignInd (.reg 22) (.reg 17)) :=
    ⟨show 22 ≤ B by omega, show 17 ≤ B by omega, show s 22 ≤ B by omega⟩
  have hinc : ProgramBoundedIn B t (incr 22) := incr_bounded (by omega) hdest ht
  simp only [storeWord, programBoundedIn_seq_iff, eval_assignInd, Expr.eval]
  exact ⟨hp, hwrite, hinc⟩

theorem EncodedRowsReader_private_rowsLoop_correct_bounded (B : ℕ) (σ : Store) (xs : List ℕ) (rest : Bits)
    (hbase : 22 < σ 19)
    (hbits : BitsFrom σ (σ 19) (encodedRows xs ++ rest))
    (hsep : σ 19 + (encodedRows xs ++ rest).length ≤ σ 22)
    (hdest : σ 22 + xs.length ≤ B)
    (hnum : ∀ n ∈ xs, n.size + 1 ≤ σ 0 ∧ 2 ^ n.size ≤ B) :
    RowsLoaded σ (loopEval storeWord xs.length σ) xs rest ∧
      (∀ k < xs.length, ProgramBoundedIn B (loopEval storeWord k σ) storeWord) := by
  induction xs generalizing σ with
  | nil =>
    simp only [List.length_nil, loopEval_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
    exact ⟨by simp [encodedRows], by simp, fun _ h => False.elim (Nat.not_lt_zero _ h),
      by simpa [encodedRows] using hbits, fun _ _ _ => rfl⟩
  | cons n xs ih =>
    let s := storeWord.eval σ
    have henc : encodedRows (n :: xs) ++ rest =
        Section33.encodeNat n ++ (encodedRows xs ++ rest) := by
      simp [encodedRows, List.append_assoc]
    have hn := hnum n (by simp)
    rw [henc] at hbits hsep
    have hb := EncodedRowsReader_private_storeWord_correct σ n (encodedRows xs ++ rest) hbase hn.1 hbits hsep
    have hc : s 19 = σ 19 + (Section33.encodeNat n).length := by simpa [encodedRows] using hb.inputCursor
    have hs : s 22 = σ 22 + 1 := hb.destCursor
    have h0 : s 0 = σ 0 := hb.frame 0 (by omega) (by decide)
    simp only [List.length_append] at hsep
    have hrest := ih s (by omega) hb.bits (by simp only [List.length_append]; omega)
      (by simp only [List.length_cons] at hdest; omega)
      (fun a ha => by rw [h0]; exact hnum a (List.mem_cons_of_mem _ ha))
    let t := loopEval storeWord xs.length s
    have hrt : RowsLoaded s t xs rest := hrest.1
    have hcorrect : RowsLoaded σ t (n :: xs) rest := by
      refine ⟨?_, ?_, ?_, hrt.bits, ?_⟩
      · rw [hrt.inputCursor, hc]
        simp [encodedRows, List.length_append, Nat.add_assoc]
      · rw [hrt.destCursor, hs]
        simp [List.length_cons, Nat.add_assoc, Nat.add_comm]
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hrt.frame _ (by omega) (by omega)]
          simpa using hb.rows 0 (by simp)
        | succ i =>
          have hi' : i < xs.length := by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
          rw [List.getElem_cons_succ]
          have he : σ 22 + (i + 1) = s 22 + i := by omega
          rw [he]
          exact hrt.rows i hi'
      · intro r hr hr'
        exact (hrt.frame r (by omega) hr').trans (hb.frame r hr hr')
    refine ⟨?_, ?_⟩
    · simpa only [List.length_cons, loopEval_succ, t, s] using hcorrect
    · intro k hk
      cases k with
      | zero =>
        rw [loopEval_zero]
        exact EncodedRowsReader_private_storeWord_bounded B σ n (encodedRows xs ++ rest) hbase hn.1 hbits
          (by simp only [List.length_append]; omega)
          (by simp only [List.length_cons] at hdest; omega) hn.2
      | succ k =>
        rw [loopEval_succ]
        exact hrest.2 k (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)

theorem loadRows_correct_bounded (B : ℕ) (σ : Store) (xs : List ℕ) (rest : Bits)
    (count : ℕ) (hcount : σ count = xs.length) (hreg : count ≤ B)
    (hbase : 22 < σ 19)
    (hbits : BitsFrom σ (σ 19) (encodedRows xs ++ rest))
    (hsep : σ 19 + (encodedRows xs ++ rest).length ≤ σ 22)
    (hdest : σ 22 + xs.length ≤ B)
    (hnum : ∀ n ∈ xs, n.size + 1 ≤ σ 0 ∧ 2 ^ n.size ≤ B) :
    RowsLoaded σ ((loadRows count).eval σ) xs rest ∧
      ProgramBoundedIn B σ (loadRows count) := by
  obtain ⟨h, hb⟩ := EncodedRowsReader_private_rowsLoop_correct_bounded B σ xs rest hbase hbits hsep hdest hnum
  constructor
  · simpa only [loadRows, eval_forN, Expr.eval_reg, hcount] using h
  · exact ⟨hreg, fun _ hk => hb _ (by simpa only [Expr.eval_reg, hcount] using hk)⟩

theorem loadRows_scanFree (count : ℕ) : ScanFree (loadRows count) :=
  ⟨readEncodedNat_scanFree, trivial, ScanFree_incr _⟩

end ExplicitDivision.TheoremOne

