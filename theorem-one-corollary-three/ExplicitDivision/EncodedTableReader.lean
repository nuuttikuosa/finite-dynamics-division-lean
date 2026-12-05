module

public import Mathlib
public import ExplicitDivision.EncodedRowsReader
public import NPComplete.CookLevin.Verifier.PairPrelude

/-! Decode the actual table-pair encoding, after NPComplete's bounded-while
depairing stage. The certificate is left in its own input region. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open NPComplete.BitEncoding (Bits)
open Section33

def readTable (count base : ℕ) : Program :=
  .seq readEncodedNat <| .seq (.assign count (.reg 17)) <|
    .seq (.assign base (.reg 22)) (loadRows count)

structure TableLoaded (σ τ : Store) (T : SuccessorTable) (rest : Bits) (count base : ℕ) : Prop where
  table : TableAt τ base count T
  storageBase : τ base = σ 22
  inputCursor : τ 19 = σ 19 + T.encode.length
  destCursor : τ 22 = σ 22 + T.size
  bits : BitsFrom τ (τ 19) rest
  frame : ∀ r < σ 22, r < 17 ∨ 22 < r → r ≠ count → r ≠ base → τ r = σ r

theorem EncodedTableReader_private_two_pow_size (n : ℕ) : (2 : ℕ) ^ n.size ≤ 2 * (n + 1) := by
  cases h : n.size with
  | zero => simp; omega
  | succ k =>
    have hn : (2 : ℕ) ^ k ≤ n := by
      by_contra ht
      have hh := Nat.size_le.mpr (Nat.lt_of_not_ge ht)
      omega
    rw [pow_succ']
    omega

theorem EncodedTableReader_private_row_value_le (T : SuccessorTable) {n : ℕ} (h : n ∈ T.rows) : n ≤ T.size := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact (T.inRange ⟨i, hi⟩).le

theorem readTable_correct_bounded (B : ℕ) (σ : Store) (T : SuccessorTable) (rest : Bits)
    (count base : ℕ) (hcount : 0 < count ∧ count < 17) (hbaseReg : 0 < base ∧ base < 17)
    (hcb : count ≠ base) (hbase : 22 < σ 19)
    (hbits : BitsFrom σ (σ 19) (T.encode ++ rest))
    (hsep : σ 19 + (T.encode ++ rest).length ≤ σ 22)
    (hdest : σ 22 + T.size + 1 ≤ B) (hlen : T.encode.length ≤ σ 0)
    (hval : 2 * (T.size + 1) ≤ B) :
    TableLoaded σ ((readTable count base).eval σ) T rest count base ∧
      ProgramBoundedIn B σ (readTable count base) := by
  let s := readEncodedNat.eval σ
  let u := writeReg s count (s 17)
  let v := writeReg u base (u 22)
  let tail := encodedRows T.rows ++ rest
  have henc : T.encode ++ rest = Section33.encodeNat T.size ++ tail := by
    simp [SuccessorTable.encode, tail, encodedRows, List.append_assoc]
  have hbits' := henc ▸ hbits
  have hsep' := hsep
  rw [henc, List.length_append] at hsep'
  have hlen' : T.size.size + 1 ≤ σ 0 := by
    simp only [SuccessorTable.encode, List.length_append, Section33.encodeNat_length] at hlen
    omega
  have hn := readEncodedNat_correct σ T.size tail (by omega) hlen' hbits'
  have hword := readEncodedNat_bounded B σ T.size tail (by omega) hlen' hbits'
    (by omega)
    ((EncodedTableReader_private_two_pow_size _).trans hval)
  have hs : s 19 = σ 19 + (Section33.encodeNat T.size).length := hn.2.1
  have hdest₀ : v 22 = σ 22 := by
    unfold v u
    rw [writeReg_diff _ _ _ _ (by omega : 22 ≠ base),
      writeReg_diff _ _ _ _ (by omega : 22 ≠ count),
      show s 22 = σ 22 from readEncodedNat_frame σ 22 (by decide)]
  have hcur : v 19 = s 19 := by
    unfold v u
    rw [writeReg_diff _ _ _ _ (by omega : 19 ≠ base),
      writeReg_diff _ _ _ _ (by omega : 19 ≠ count)]
  have hsize : v count = T.size := by
    unfold v u
    rw [writeReg_diff _ _ _ _ hcb, writeReg_same]
    exact hn.1
  have haddr : v base = σ 22 := by
    unfold v u
    rw [writeReg_same, writeReg_diff _ _ _ _ (by omega : 22 ≠ count),
      show s 22 = σ 22 from readEncodedNat_frame σ 22 (by decide)]
  have hframe (r : ℕ) (hr : r < 17 ∨ 22 < r) (hc : r ≠ count) (hb : r ≠ base) :
      v r = σ r := by
    unfold v u
    rw [writeReg_diff _ _ _ _ hb, writeReg_diff _ _ _ _ hc]
    exact readEncodedNat_frame σ r (by omega)
  have hv : BitsFrom v (v 19) tail := by
    rw [hcur]
    apply bitsFrom_of_eq_on (hb := hn.2.2)
    intro k hk
    unfold v u
    rw [writeReg_diff _ _ _ _ (by omega : s 19 + k ≠ base),
      writeReg_diff _ _ _ _ (by omega : s 19 + k ≠ count)]
  have hread := loadRows_correct_bounded B v T.rows rest count hsize (by omega)
    (by omega) hv (by
      change v 19 + tail.length ≤ v 22
      omega) (by change v 22 + T.size ≤ B; rw [hdest₀]; omega) (by
      intro n hn'
      have hrow := EncodedTableReader_private_row_value_le T hn'
      have hlen₀ : n.size + 1 ≤ σ 0 := by
        have hsiz := Nat.size_le_size hrow
        omega
      exact ⟨by rw [hframe 0 (by decide) (by omega) (by omega)]; exact hlen₀,
        (EncodedTableReader_private_two_pow_size _).trans (by omega)⟩)
  let τ := (loadRows count).eval v
  have hout : RowsLoaded v τ T.rows rest := hread.1
  have he : (readTable count base).eval σ = τ := by
    simp only [readTable, eval_seq, eval_assign, Expr.eval, τ, v, u, s]
  rw [he]
  have hcnt : τ count = T.size := (hout.frame count (by omega) (by omega)).trans hsize
  have haddr' : τ base = σ 22 := (hout.frame base (by omega) (by omega)).trans haddr
  refine ⟨⟨⟨hcnt, ?_⟩, haddr', ?_, ?_, hout.bits, ?_⟩, ?_⟩
  · intro i
    unfold cell
    rw [haddr', ← hdest₀]
    exact hout.rows i.val i.isLt
  · rw [hout.inputCursor, hcur, hs]
    simp [SuccessorTable.encode, encodedRows, List.length_append, Nat.add_assoc]
  · rw [hout.destCursor, hdest₀]
  · intro r hr hr' hc hb
    exact (hout.frame r (by omega) hr').trans (hframe r hr' hc hb)
  · simp only [readTable, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨hword, ⟨show count ≤ B by omega, show 17 ≤ B by omega⟩,
      ⟨show base ≤ B by omega, show 22 ≤ B by omega⟩, hread.2⟩

theorem readTable_scanFree (count base : ℕ) : ScanFree (readTable count base) :=
  ⟨readEncodedNat_scanFree, trivial, trivial, loadRows_scanFree _⟩


def verifierInput (pw : Instance × Bits) : Bits := pairBits pw.1.encode pw.2

def initTableDecode : Program :=
  .seq (.assign 19 (.reg 1)) (.assign 22 (.add (.mul (.const 5) (.reg 0)) (.const 102)))

def decodeTables : Program :=
  .seq pairPreludeProg (.seq initTableDecode (.seq (readTable 6 9) (readTable 7 10)))

def tableDecodeBound (L : ℕ) : ℕ := 7 * L + 110

structure LoadedPair (p : Instance) (w : Bits) (s : Store) : Prop where
  length : s 0 = (verifierInput (p,w)).length
  instanceLength : s 3 = p.encode.length
  tableA : TableAt s 9 6 p.A
  tableB : TableAt s 10 7 p.B
  firstBase : s 9 = pairPreludeBound (s 0) + 1
  secondBase : s 10 = s 9 + p.A.size
  nextBase : s 22 = s 10 + p.B.size
  certBase : 23 < s 5
  certEnd : s 5 + w.length < s 9
  certBits : BitsFrom s (s 5) w

theorem decodeTables_correct_bounded (p : Instance) (w : Bits) :
    let bits := verifierInput (p,w)
    let σ := bitInputStore bits
    let τ := decodeTables.eval σ
    LoadedPair p w τ ∧ ProgramBoundedIn (tableDecodeBound bits.length) σ decodeTables := by
  let bits := verifierInput (p,w)
  let L := bits.length
  let B := tableDecodeBound L
  let C := pairPreludeBound L + 1
  let σ := bitInputStore bits
  let s := pairPreludeProg.eval σ
  let t := initTableDecode.eval s
  let a := (readTable 6 9).eval t
  let b := (readTable 7 10).eval a
  have h : PairPreludeSpec p.encode w σ s := (pairPreludeProg_runs p.encode w).1
  have hp := (pairPreludeProg_runs p.encode w).2
  have h0 : s 0 = L := h.input_length
  have hbase : 22 < s 1 := by have := h.bases; omega
  have hcert : 23 < s 5 := by have := h.bases; omega
  have hprefix : s 1 + p.encode.length < C := by
    have hh : s 1 + p.encode.length ≤ pairPreludeBound L := h.x_end_le
    unfold C
    omega
  have hwend : s 5 + w.length < C := by
    have hh : s 5 + max p.encode.length w.length ≤ pairPreludeBound L := h.w_read_end_le
    have hge := le_max_right p.encode.length w.length
    unfold C
    omega
  have hL : p.encode.length ≤ L := by
    change p.encode.length ≤ (pairBits p.encode w).length
    rw [pairBits_length]; omega
  have hin : p.encode.length = p.A.encode.length + p.B.encode.length := by simp [Instance.encode]
  have hsizeA := table_size_le_bits p.A
  have hsizeB := table_size_le_bits p.B
  have hlin : C + p.A.size + p.B.size + 1 ≤ B := by
    unfold C B tableDecodeBound pairPreludeBound
    omega
  have hinit : t = writeReg (writeReg s 19 (s 1)) 22 C := by
    simp [t, initTableDecode, eval_seq, eval_assign, Expr.eval, C, pairPreludeBound, h0,
      writeReg_diff, Nat.add_assoc]
  have htFrame (r : ℕ) (h19 : r ≠ 19) (h22 : r ≠ 22) : t r = s r := by
    rw [hinit, writeReg_diff _ _ _ _ h22, writeReg_diff _ _ _ _ h19]
  have ht0 : t 0 = L := (htFrame _ (by decide) (by decide)).trans h0
  have ht5 : t 5 = s 5 := htFrame 5 (by decide) (by decide)
  have ht19 : t 19 = s 1 := by simp [hinit, writeReg_diff]
  have ht22 : t 22 = C := by simp [hinit]
  have htBits : BitsFrom t (t 19) (p.A.encode ++ p.B.encode) := by
    rw [ht19]
    intro i hi
    have hi' : i < p.encode.length := hi
    rw [htFrame _ (by omega) (by omega)]
    exact h.x_bits i hi'
  have ha := readTable_correct_bounded B t p.A p.B.encode 6 9
    (by decide) (by decide) (by decide) (by omega) htBits (by
      have hh := hprefix.le
      rw [ht19, ht22]
      exact hh)
    (by omega) (by omega) (by unfold B tableDecodeBound; omega)
  have ha' : TableLoaded t a p.A p.B.encode 6 9 := ha.1
  have ha19 : a 19 = s 1 + p.A.encode.length := ha'.inputCursor.trans (by rw [ht19])
  have ha22 : a 22 = C + p.A.size := ha'.destCursor.trans (by rw [ht22])
  have ha0 : a 0 = L := (ha'.frame 0 (by omega) (by decide) (by decide) (by decide)).trans ht0
  have hb := readTable_correct_bounded B a p.B [] 7 10
    (by decide) (by decide) (by decide) (by omega) (by simpa using ha'.bits)
    (by simp only [List.append_nil]; omega)
    (by omega) (by omega) (by unfold B tableDecodeBound; omega)
  have hb' : TableLoaded a b p.B [] 7 10 := hb.1
  have hb0 : b 0 = L := (hb'.frame 0 (by omega) (by decide) (by decide) (by decide)).trans ha0
  have hb9 : b 9 = C :=
    (hb'.frame 9 (by omega) (by decide) (by decide) (by decide)).trans
      (ha'.storageBase.trans ht22)
  have ha9 : a 9 = C := ha'.storageBase.trans ht22
  have hb10 : b 10 = C + p.A.size := hb'.storageBase.trans ha22
  have hb22 : b 22 = C + p.A.size + p.B.size := hb'.destCursor.trans (by rw [ha22])
  have hqA : TableAt b 9 6 p.A := by
    refine ⟨(hb'.frame 6 (by omega) (by decide) (by decide) (by decide)).trans ha'.table.size_eq, ?_⟩
    intro i
    have hi : i.val < p.A.size := i.isLt
    have hj : 22 < C + i.val := by unfold C pairPreludeBound; omega
    unfold cell
    rw [hb9, hb'.frame _ (by omega) (by omega) (by omega) (by omega), ← ha9]
    exact ha'.table.row i
  have h5 (r : ℕ) (hr : r = 5 ∨ 22 < r) (hr' : r < C) : b r = s r := by
    rw [hb'.frame _ (by omega) (by omega) (by omega) (by omega),
      ha'.frame _ (by omega) (by omega) (by omega) (by omega),
      htFrame r (by omega) (by omega)]
  have hb5 : b 5 = s 5 := h5 5 (Or.inl rfl) (by unfold C pairPreludeBound; omega)
  have hb3 : b 3 = p.encode.length := by
    rw [hb'.frame 3 (by omega) (by decide) (by decide) (by decide),
      ha'.frame 3 (by omega) (by decide) (by decide) (by decide),
      htFrame 3 (by decide) (by decide)]
    exact h.x_length
  have hresult : LoadedPair p w b := by
    refine ⟨hb0, hb3, hqA, hb'.table, ?_, ?_, ?_, by omega, by omega, ?_⟩
    · rw [hb9, hb0]
    · omega
    · omega
    · rw [hb5]
      intro i hi
      have hv := h.w_bits i (hi.trans_le (le_max_right _ _))
      rw [h5 _ (Or.inr (by omega)) (by omega)]
      simpa only [List.getD_eq_getElem _ false hi] using hv
  have hinitBound : ProgramBoundedIn B s initTableDecode := by
    have hh : (writeReg s 19 (s 1)) 0 = L := by simp [writeReg_diff, h0]
    have hb' : 5 * L + 102 ≤ B := by unfold B tableDecodeBound; omega
    let u := writeReg s 19 (s 1)
    have hmul : ExprBoundedIn B u (.mul (.const 5) (.reg 0)) :=
      ⟨show 5 ≤ B by omega, Nat.zero_le _, show 5 * u 0 ≤ B by change u 0 = L at hh; omega⟩
    have haddr : ExprBoundedIn B u (.add (.mul (.const 5) (.reg 0)) (.const 102)) :=
      ⟨hmul, show 102 ≤ B by omega, show 5 * u 0 + 102 ≤ B by change u 0 = L at hh; omega⟩
    unfold initTableDecode
    simp only [programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨⟨show 19 ≤ B by omega, show 1 ≤ B by omega⟩, show 22 ≤ B by omega, haddr⟩
  have hpb : ProgramBoundedIn (pairPreludeBound L) σ pairPreludeProg := hp
  have hrun : decodeTables.eval σ = b := by simp only [decodeTables, eval_seq, s, t, a, b]
  dsimp only
  constructor
  · rw [hrun]
    exact hresult
  · exact ⟨programBoundedIn_mono _ (show pairPreludeBound L ≤ B by
      unfold B tableDecodeBound pairPreludeBound; omega) hpb,
      hinitBound, ha.2, hb.2⟩

theorem decodeTables_scanFree : ScanFree decodeTables :=
  ⟨ScanFree_pairPreludeProg, ⟨trivial, trivial⟩, readTable_scanFree _ _, readTable_scanFree _ _⟩

end ExplicitDivision.TheoremOne


