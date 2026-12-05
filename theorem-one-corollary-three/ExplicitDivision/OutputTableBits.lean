module

public import Mathlib
public import ExplicitDivision.OutputNatBits

/-! Write a packed list of natural-number entries as successor-table bits.
The list can contain both table headers followed by their rows. Register 30
is its source cursor, 31 is the entry count, and 27 is the output cursor. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

def writeRow : Program :=
  .seq (.assign 24 (.regInd (.reg 30))) (.seq writeEncodedNat (incr 30))

def writeRows : Program := .forN (.reg 31) writeRow

structure RowsWritten (s τ : Store) (xs : List ℕ) : Prop where
  bits : BitsFrom τ (s 27) (encodedRows xs)
  dest : τ 27 = s 27 + (encodedRows xs).length
  source : τ 30 = s 30 + xs.length
  scratch : τ 26 = s 26
  frame : ∀ r < s 27, 31 ≤ r → r < s 26 ∨ s 26 + s 34 ≤ r → τ r = s r

theorem OutputTableBits_private_writeRow_scanFree : ScanFree writeRow :=
  ⟨trivial, writeEncodedNat_scanFree, ScanFree_incr _⟩

theorem OutputTableBits_private_writeRow_correct_bounded (B : ℕ) (s : Store) (n : ℕ)
    (hV : StoreValuesLe B s) (hsrc : 34 < s 30) (hsep : s 30 + 1 ≤ s 26)
    (hwidth : n.size ≤ s 34) (hs : s 26 + s 34 ≤ s 27)
    (hbound : s 27 + (Section33.encodeNat n).length+1 ≤ B)
    (hread : s (s 30) = n) :
    RowsWritten s (writeRow.eval s) [n] ∧ ProgramBoundedIn B s writeRow := by
  let t := writeReg s 24 n
  let u := writeEncodedNat.eval t
  let v := writeReg u 30 (s 30+1)
  have ht (r : ℕ) (hr : r ≠ 24) : t r = s r := writeReg_diff _ _ _ _ hr
  have ht24 : t 24 = n := writeReg_same _ _ _
  have ht26 : t 26 = s 26 := ht 26 (by decide)
  have ht27 : t 27 = s 27 := ht 27 (by decide)
  have ht30 : t 30 = s 30 := ht 30 (by decide)
  have hnb : n ≤ B := hread ▸ hV (s 30)
  have h := writeEncodedNat_correct_bounded B t (storeValuesLe_writeReg hV 24 hnb)
    (by omega) (by rw [ht26, ht24, ht27]; omega) (by rw [ht27, ht24]; exact hbound)
  have hu27 : u 27 = s 27 + (Section33.encodeNat n).length := by simpa only [ht24, ht27] using h.2.1
  have hu30 : u 30 = s 30 :=
    (h.2.2.2 30 (by omega) (by decide) (Or.inl (by omega))).trans ht30
  have hu26 : u 26 = s 26 :=
    (h.2.2.2 26 (by omega) (by decide) (Or.inl (by omega))).trans ht26
  have hv (r : ℕ) (hr : r ≠ 30) : v r = u r := writeReg_diff _ _ _ _ hr
  have he : writeRow.eval s = v := by
    simp only [writeRow, eval_seq, eval_assign, Expr.eval, hread, v, t, u, incr_eval]
    change writeReg u 30 (u 30 + 1) = v
    rw [hu30]
  have hin : ProgramBoundedIn B s (.assign 24 (.regInd (.reg 30))) :=
    ⟨show 24 ≤ B by omega, show 30 ≤ B by omega, show s 30 ≤ B by omega⟩
  have hout : ProgramBoundedIn B u (incr 30) := incr_bounded (by omega) (by omega) hu30
  refine ⟨?_, ?_⟩
  · rw [he]
    change RowsWritten s v [n]
    refine ⟨?_, (hv 27 (by decide)).trans (by simpa [encodedRows] using hu27),
      writeReg_same _ _ _, (hv 26 (by decide)).trans hu26, ?_⟩
    · have hbits : BitsFrom u (s 27) (Section33.encodeNat n) := by
        simpa only [ht24, ht27] using h.1
      have hh := bitsFrom_of_eq_on (fun i _ => hv (s 27+i) (by omega)) hbits
      simpa [encodedRows] using hh
    · intro r hr hr' hclean
      have h' : r < t 26 ∨ t 26 + (t 24).size ≤ r := by rw [ht26, ht24]; omega
      exact (hv r (by omega)).trans
        ((h.2.2.2 r (by omega) (Or.inr (by omega)) h').trans (ht r (by omega)))
  · simp only [writeRow, programBoundedIn_seq_iff, eval_assign, Expr.eval, hread]
    exact ⟨hin, h.2.2.1, hout⟩

theorem OutputTableBits_private_writeRows_loop (B : ℕ) (s : Store) (xs : List ℕ)
    (hV : StoreValuesLe B s) (hsrc : 34 < s 30) (hsep : s 30+xs.length ≤ s 26)
    (hwidth : ∀ n ∈ xs, n.size ≤ s 34) (hs : s 26+s 34 ≤ s 27)
    (hbound : s 27+(encodedRows xs).length+1 ≤ B)
    (hread : ∀ i (hi : i < xs.length), s (s 30+i) = xs[i]) :
    RowsWritten s (loopEval writeRow xs.length s) xs ∧
      (∀ j < xs.length, ProgramBoundedIn B (loopEval writeRow j s) writeRow) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.length_nil, loopEval_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
    exact ⟨bitsFrom_nil _ _, by simp [encodedRows], by simp, rfl, fun _ _ _ _ => rfl⟩
  | cons n xs ih =>
    let t := writeRow.eval s
    have hl : (encodedRows (n::xs)).length = (Section33.encodeNat n).length+(encodedRows xs).length := by
      simp [encodedRows]
    rw [hl] at hbound
    simp only [List.length_cons] at hsep
    have hn : n.size ≤ s 34 := hwidth n (by simp)
    obtain ⟨hw, hb⟩ := OutputTableBits_private_writeRow_correct_bounded B s n hV hsrc (by omega)
      hn hs (by omega) (by simpa using hread 0 (by simp))
    have ht : RowsWritten s t [n] := hw
    have ht27 : t 27 = s 27+(Section33.encodeNat n).length := by simpa [encodedRows] using ht.dest
    have ht30 : t 30 = s 30+1 := ht.source
    have ht26 : t 26 = s 26 := ht.scratch
    have ht34 : t 34 = s 34 := ht.frame _ (by omega) (by decide) (Or.inl (by omega))
    have hV' : StoreValuesLe B t :=
      program_eval_storeValuesLe s writeRow (by omega) hV hb OutputTableBits_private_writeRow_scanFree
    have hread' (i : ℕ) (hi : i < xs.length) : t (t 30+i) = xs[i] := by
      have ha : t 30+i < s 26 := by omega
      rw [ht.frame _ (by omega) (by omega) (Or.inl ha), ht30]
      have h := hread (i+1) (by simp; exact hi)
      rw [List.getElem_cons_succ] at h
      simpa only [Nat.add_assoc, Nat.add_comm i 1] using h
    obtain ⟨hx, hbx⟩ := ih t hV' (by omega) (by omega)
      (fun a ha => ht34.symm ▸ hwidth a (List.mem_cons_of_mem _ ha)) (by omega) (by omega) hread'
    let u := loopEval writeRow xs.length t
    have hu : RowsWritten t u xs := hx
    have hprefix : BitsFrom u (s 27) (Section33.encodeNat n) := by
      have he : BitsFrom t (s 27) (Section33.encodeNat n) := by simpa [encodedRows] using ht.bits
      apply bitsFrom_of_eq_on (hb := he)
      intro i hi
      apply hu.frame <;> omega
    have htail : BitsFrom u (s 27+(Section33.encodeNat n).length) (encodedRows xs) := by
      rw [← ht27]
      exact hu.bits
    have hout : RowsWritten s u (n::xs) := by
      refine ⟨?_, ?_, ?_, hu.scratch.trans ht26, ?_⟩
      · simpa only [encodedRows, List.flatMap_cons] using hprefix.append htail
      · rw [hu.dest, ht27, hl]; omega
      · rw [hu.source, ht30, List.length_cons]; omega
      · intro r hr hr' hsafe
        exact (hu.frame r (by omega) hr' (by simpa only [ht26, ht34] using hsafe)).trans
          (ht.frame r hr hr' hsafe)
    refine ⟨?_, ?_⟩
    · simpa only [List.length_cons, loopEval_succ, u, t] using hout
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using hb
      | succ j =>
        rw [loopEval_succ]
        exact hbx j (Nat.lt_of_succ_lt_succ hj)

theorem writeRows_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hV : StoreValuesLe B s) (hsrc : 34 < s 30) (hsep : s 30+xs.length ≤ s 26)
    (hlen : s 31 = xs.length) (hwidth : ∀ n ∈ xs, n.size ≤ s 34) (hs : s 26+s 34 ≤ s 27)
    (hbound : s 27+(encodedRows xs).length+1 ≤ B)
    (hread : ∀ i (hi : i < xs.length), s (s 30+i) = xs[i]) :
    RowsWritten s (writeRows.eval s) xs ∧ ProgramBoundedIn B s writeRows := by
  obtain ⟨h, hb⟩ := OutputTableBits_private_writeRows_loop B s xs hV hsrc hsep hwidth hs hbound hread
  refine ⟨?_, show 31 ≤ B by omega, ?_⟩
  · simpa only [writeRows, eval_forN, Expr.eval_reg, hlen] using h
  · intro j hj
    exact hb j (by simpa only [Expr.eval_reg, hlen] using hj)

theorem writeRows_scanFree : ScanFree writeRows := OutputTableBits_private_writeRow_scanFree

open Section33

def tableWords (p : Instance) : List ℕ :=
  (p.A.size :: p.A.rows) ++ (p.B.size :: p.B.rows)

theorem tableWords_encoding (p : Instance) :
    encodedRows (tableWords p) = p.encode := by
  simp only [encodedRows, tableWords, List.flatMap_append, List.flatMap_cons,
    Instance.encode, SuccessorTable.encode]

theorem writePairBits_correct_bounded (B : ℕ) (s : Store) (p : Instance)
    (hV : StoreValuesLe B s) (hsrc : 34 < s 30) (hsep : s 30+(tableWords p).length ≤ s 26)
    (hlen : s 31 = (tableWords p).length) (hwidth : ∀ n ∈ tableWords p, n.size ≤ s 34)
    (hs : s 26+s 34 ≤ s 27) (hbound : s 27+p.encode.length+1 ≤ B)
    (hread : ∀ i (hi : i < (tableWords p).length), s (s 30+i) = (tableWords p)[i]) :
    BitsFrom (writeRows.eval s) (s 27) p.encode ∧
      (writeRows.eval s) 27 = s 27+p.encode.length ∧ ProgramBoundedIn B s writeRows := by
  have h := writeRows_correct_bounded B s (tableWords p) hV hsrc hsep hlen hwidth hs
    (by rw [tableWords_encoding]; exact hbound) hread
  simpa only [tableWords_encoding] using And.intro h.1.bits (And.intro h.1.dest h.2)

end ExplicitDivision.TheoremOne

