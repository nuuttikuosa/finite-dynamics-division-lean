module

public import Mathlib
public import ExplicitDivision.OutputTableBits

/-! Copy a finished bit payload to the fixed base of NPComplete's producer
ABI and publish its address and length. This phase runs after the producer
has finished reading the input and computing the output tables. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

abbrev outputBase : ℕ := 64

def copyOutputCell : Program :=
  .assignInd (.add (.const outputBase) (.reg 43)) (.regInd (.add (.reg 41) (.reg 43)))

def publishOutput : Program :=
  .seq (forCnt 43 42 copyOutputCell)
    (.seq (.assign 0 (.const outputBase)) (.assign 1 (.reg 42)))

theorem publishOutput_scanFree : ScanFree publishOutput :=
  ⟨ScanFree_forCnt trivial, trivial, trivial⟩

theorem publishOutput_correct_bounded (B : ℕ) (s : Store) (bits : Bits)
    (hlen : s 42 = bits.length) (hbytes : BitsFrom s (s 41) bits)
    (hsep : outputBase + bits.length ≤ s 41) (hbound : s 41 + bits.length ≤ B)
    (hstore : StoreValuesLe B s) :
    let τ := publishOutput.eval s
    τ 0 = outputBase ∧ τ 1 = bits.length ∧ BitsFrom τ outputBase bits ∧
      ProgramBoundedIn B s publishOutput := by
  let src := s 41
  let n := bits.length
  have Bbase : outputBase ≤ B := by omega
  let Q (τ : Store) : Prop := τ 41 = src ∧ τ 42 = n ∧ BitsFrom τ src bits
  let P (k : ℕ) (τ : Store) : Prop :=
    ∀ i (hi : i < n), i < k → τ (outputBase+i) = if bits[i] then 1 else 0
  have hstep : CntStep 43 42 copyOutputCell n B Q P := by
    refine ⟨by decide, by unfold outputBase at Bbase; omega,
      by unfold outputBase at hsep; omega, by unfold outputBase at Bbase; omega,
      trivial, ?_, ?_, fun _ h => h.2.1, ?_, ?_⟩
    · intro τ v h
      have hh : 64 ≤ src := by change outputBase + n ≤ src at hsep; unfold outputBase at hsep; omega
      exact ⟨(writeReg_diff _ _ _ _ (by decide : (41 : ℕ) ≠ 43)).trans h.1,
        (writeReg_diff _ _ _ _ (by decide : (42 : ℕ) ≠ 43)).trans h.2.1,
        bitsFrom_of_eq_on (fun _ _ => writeReg_diff _ _ _ _ (by omega)) h.2.2⟩
    · intro j τ v h i hi hij
      rw [writeReg_diff _ _ _ _ (by unfold outputBase; omega : outputBase+i ≠ 43)]
      exact h i hi hij
    · intro j hj τ hjτ hq hp _
      have hnext : copyOutputCell.eval τ = writeReg τ (outputBase+j) (τ (src+j)) := by
        simp only [copyOutputCell, eval_assignInd, Expr.eval, hq.1, hjτ]
      have hwrite (r : ℕ) (hr : r ≠ outputBase+j) : copyOutputCell.eval τ r = τ r := by
        rw [hnext, writeReg_diff _ _ _ _ hr]
      refine ⟨⟨(hwrite 41 (by unfold outputBase; omega)).trans hq.1,
        (hwrite 42 (by unfold outputBase; omega)).trans hq.2.1, ?_⟩,
        (hwrite 43 (by unfold outputBase; omega)).trans hjτ, ?_⟩
      · apply bitsFrom_of_eq_on (hb := hq.2.2)
        intro i hi
        exact hwrite _ (by omega)
      · intro i hi hij
        by_cases he : i = j
        · subst i
          rw [hnext, writeReg_same]
          exact hq.2.2 _ hj
        · rw [hwrite _ (by omega)]
          exact hp _ hi (by omega)
    · intro j hj τ hjτ hq _ _
      have hdst : outputBase+j ≤ B := by omega
      have hsrc : src+j ≤ B := by omega
      have hi : 43 ≤ B := by unfold outputBase at Bbase; omega
      exact ⟨⟨Bbase, hi, show outputBase+τ 43 ≤ B by omega⟩,
        ⟨⟨show 41 ≤ B by omega, hi, show τ 41+τ 43 ≤ B by rw [hq.1,hjτ]; exact hsrc⟩,
          show τ 41+τ 43 ≤ B by rw [hq.1,hjτ]; exact hsrc⟩,
        show outputBase+τ 43 ≤ B by omega⟩
  have hQ : Q s := ⟨rfl, hlen, hbytes⟩
  have h := forCnt_eval hstep s hQ (by intro i hi h; omega) hstore
  have hloop := forCnt_bounded hstep s hQ (by intro i hi h; omega) hstore
  let t := (forCnt 43 42 copyOutputCell).eval s
  have ht : t 42 = n := h.1.2.1
  let u := writeReg (writeReg t 0 outputBase) 1 n
  have he : publishOutput.eval s = u := by
    simp only [publishOutput, eval_seq, eval_assign, Expr.eval, t, u, writeReg_diff _ _ _ _ (by decide : (42 : ℕ) ≠ 0)]
    rw [show (forCnt 43 42 copyOutputCell).eval s 42 = n from ht]
  dsimp only
  rw [he]
  refine ⟨(writeReg_diff _ _ _ _ (by decide : (0 : ℕ) ≠ 1)).trans (writeReg_same _ _ _),
    writeReg_same _ _ _, ?_, ?_⟩
  · intro j hj
    unfold u
    rw [writeReg_diff _ _ _ _ (by unfold outputBase; omega : outputBase+j ≠ 1),
      writeReg_diff _ _ _ _ (by unfold outputBase; omega : outputBase+j ≠ 0)]
    exact h.2.1 j hj hj
  · exact ⟨hloop, ⟨Nat.zero_le _, Bbase⟩,
      ⟨show 1 ≤ B by unfold outputBase at Bbase; omega,
        show 42 ≤ B by unfold outputBase at Bbase; omega⟩⟩


/-- Serialize the two already prepared tables and publish the resulting bit tape. -/
def finishReductionOutput : Program :=
  .seq (.assign 41 (.reg 27)) (.seq writeRows
    (.seq (.assign 42 (.sub (.reg 27) (.reg 41))) publishOutput))

theorem finishReductionOutput_scanFree : ScanFree finishReductionOutput :=
  ⟨trivial, writeRows_scanFree, trivial, publishOutput_scanFree⟩

theorem finishReductionOutput_correct_bounded (B : ℕ) (s : Store) (p : Instance)
    (hV : StoreValuesLe B s) (hsrc : 46 < s 30)
    (hsep : s 30+(tableWords p).length ≤ s 26) (hlen : s 31 = (tableWords p).length)
    (hwidth : ∀ n ∈ tableWords p, n.size ≤ s 34) (hs : s 26+s 34 ≤ s 27)
    (hpublish : outputBase+p.encode.length ≤ s 27)
    (hbound : s 27+p.encode.length+1 ≤ B)
    (hread : ∀ i (hi : i < (tableWords p).length), s (s 30+i) = (tableWords p)[i]) :
    let τ := finishReductionOutput.eval s
    τ 0 = outputBase ∧ τ 1 = p.encode.length ∧ BitsFrom τ outputBase p.encode ∧
      ProgramBoundedIn B s finishReductionOutput := by
  let t := writeReg s 41 (s 27)
  have ht (r : ℕ) (hr : r ≠ 41) : t r = s r := writeReg_diff _ _ _ _ hr
  have htV : StoreValuesLe B t := storeValuesLe_writeReg hV 41 (hV 27)
  have hs₀ : 1 ≤ B := by omega
  have hrows := writeRows_correct_bounded B t (tableWords p) htV
    (by rw [ht 30 (by decide)]; omega)
    (by rw [ht 30 (by decide), ht 26 (by decide)]; exact hsep)
    (by rw [ht 31 (by decide)]; exact hlen)
    (by intro n hn; rw [ht 34 (by decide)]; exact hwidth n hn)
    (by rw [ht 26 (by decide), ht 34 (by decide), ht 27 (by decide)]; exact hs)
    (by rw [ht 27 (by decide), tableWords_encoding]; exact hbound)
    (by intro i hi; rw [ht 30 (by decide), ht _ (by omega)]; exact hread i hi)
  let u := writeRows.eval t
  have hu : RowsWritten t u (tableWords p) := hrows.1
  have h₄₁ : u 41 = s 27 := by
    rw [hu.frame 41 (by rw [ht 27 (by decide)]; omega) (by decide)
      (Or.inl (by rw [ht 26 (by decide)]; omega))]
    exact writeReg_same _ _ _
  have hx : u 27 = s 27+p.encode.length := by
    rw [hu.dest, ht 27 (by decide), tableWords_encoding]
  have hUV : StoreValuesLe B u :=
    program_eval_storeValuesLe t writeRows hs₀ htV hrows.2 writeRows_scanFree
  let v := writeReg u 42 (p.encode.length)
  have hv : StoreValuesLe B v := storeValuesLe_writeReg hUV 42 (by omega)
  have hv41 : v 41 = s 27 := (writeReg_diff _ _ _ _ (by decide : (41 : ℕ) ≠ 42)).trans h₄₁
  have huBits : BitsFrom u (s 27) p.encode := by
    simpa only [ht 27 (by decide), tableWords_encoding] using hu.bits
  have hvBits : BitsFrom v (v 41) p.encode := by
    rw [hv41]
    exact bitsFrom_of_eq_on (fun _ _ => writeReg_diff _ _ _ _ (by omega)) huBits
  have hp := publishOutput_correct_bounded B v p.encode (writeReg_same _ _ _) hvBits
    (by rw [hv41]; exact hpublish) (by rw [hv41]; omega) hv
  have he : finishReductionOutput.eval s = publishOutput.eval v := by
    simp only [finishReductionOutput, eval_seq, eval_assign, Expr.eval]
    change publishOutput.eval (writeReg u 42 (u 27-u 41)) = _
    rw [hx, h₄₁, Nat.add_sub_cancel_left]
  dsimp only
  rw [he]
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  have hsave : ProgramBoundedIn B s (.assign 41 (.reg 27)) :=
    ⟨show 41 ≤ B by omega, show 27 ≤ B by omega⟩
  have hlength : ProgramBoundedIn B u (.assign 42 (.sub (.reg 27) (.reg 41))) :=
    ⟨show 42 ≤ B by omega, show 27 ≤ B by omega, show 41 ≤ B by omega, hUV 27⟩
  have hset : (Program.assign 42 (.sub (.reg 27) (.reg 41))).eval u = v := by
    simp only [eval_assign, Expr.eval, hx, h₄₁, Nat.add_sub_cancel_left, v]
  have ht' : (Program.assign 41 (.reg 27)).eval s = t := by simp only [eval_assign, Expr.eval, t]
  have hpost : ProgramBoundedIn B
      ((Program.assign 42 (.sub (.reg 27) (.reg 41))).eval (writeRows.eval t)) publishOutput := by
    change ProgramBoundedIn B ((Program.assign 42 (.sub (.reg 27) (.reg 41))).eval u) publishOutput
    rw [hset]
    exact hp.2.2.2
  simp only [finishReductionOutput, programBoundedIn_seq_iff, ht']
  exact ⟨hsave, hrows.2, hlength, hpost⟩

end ExplicitDivision.TheoremOne


