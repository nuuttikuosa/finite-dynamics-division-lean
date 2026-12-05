module

public import Mathlib
public import ExplicitDivision.BoundedWhileGrid

/-! Decode the relocated formula into a contiguous arena of stride-six clause
rows. Register 10 holds the next row address and registers 11–13 are scratch. -/

@[expose] public section

namespace ExplicitDivision.BoundedWhileClauses

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open NPComplete.BitEncoding
open ExplicitDivision.BoundedWhileInput ExplicitDivision.BoundedWhileGrid

def rowDecoder : Program := decodeThreeClauseProgAt 1 11 12 13 (.reg 10) 10

def rowStep : Program := .seq rowDecoder (.assign 10 (.add (.reg 10) (.const 6)))

def rowInit : Program := .assign 10 (.add (.mul (.const 2) (.reg 0))
  (.const (relocateControlGap + 8)))

def clauseProgram : Program :=
  .seq dimensionProgram (.seq rowInit (.forN (.reg 3) rowStep))

abbrev BoundedWhileClauses_private_Frame (r : ℕ) : Prop :=
  r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13

theorem BoundedWhileClauses_private_decoder_frame (σ : Store) (r : ℕ) (hb : 13 < σ 10)
    (hr : r ≠ 1 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13)
    (ha : r < σ 10 ∨ σ 10 + 5 < r) :
    rowDecoder.eval σ r = σ r := by
  apply decodeThreeClauseProgAt_frame 1 11 12 13 (σ 10) 10 r (.reg 10) σ
    (by omega) (fun _ hs => hs) (by decide) (by decide) (by decide) (by decide)
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  intro j hj
  simp only [literalPolCell, literalVarCell, clauseCell_eq, clauseStride, literalStride]
  omega

theorem BoundedWhileClauses_private_frame_step (σ : Store) (r : ℕ) (hb : 13 < σ 10)
    (hr : BoundedWhileClauses_private_Frame r) (ha : r < σ 10 ∨ σ 10 + 5 < r) :
    rowStep.eval σ r = σ r := by
  rw [rowStep, eval_seq, eval_assign, writeReg_diff _ _ _ _ hr.2.1]
  exact BoundedWhileClauses_private_decoder_frame σ r hb ⟨hr.1, hr.2.2⟩ ha

theorem BoundedWhileClauses_private_rowStep_correct (σ : Store) (c : ThreeClause)
    (hcur : 13 < σ 1) (hsep : σ 1 + (encodeThreeClause c).length ≤ σ 10)
    (hl1 : c.l1.var + 1 ≤ σ 10)
    (hl2 : c.l2.var + 1 ≤ σ 10) (hl3 : c.l3.var + 1 ≤ σ 10)
    (hbits : BitsFrom σ (σ 1) (encodeThreeClause c)) :
    ThreeClauseAt (rowStep.eval σ) (σ 10) 0 c ∧
      rowStep.eval σ 1 = σ 1 + (encodeThreeClause c).length ∧
      rowStep.eval σ 10 = σ 10 + 6 := by
  have hb : 13 < σ 10 := by omega
  have hd := decodeThreeClauseProgAt_correct 1 11 12 13 (σ 10) 10 (σ 1) (.reg 10)
    c σ (by omega) (fun _ hs => hs)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) hcur
    (by omega) (by omega) (by omega) hb hsep hl1 hl2 hl3 rfl hbits
  have hb' : rowDecoder.eval σ 10 = σ 10 :=
    BoundedWhileClauses_private_decoder_frame σ 10 hb (by decide) (Or.inl (by omega))
  simp only [rowStep, eval_seq, eval_assign, Expr.eval, hb']
  refine ⟨?_, ?_, writeReg_same _ _ _⟩
  · have hpol (j : ℕ) : literalPolCell (σ 10) 0 j ≠ 10 := by
      simp only [literalPolCell, clauseCell_eq, literalStride]; omega
    have hvar (j : ℕ) : literalVarCell (σ 10) 0 j ≠ 10 := by
      simp only [literalVarCell, clauseCell_eq, literalStride]; omega
    simpa only [ThreeClauseAt, LiteralAt, writeReg_diff _ _ _ _ (hpol _),
      writeReg_diff _ _ _ _ (hvar _), rowDecoder] using hd.1
  · simpa only [writeReg_diff _ _ _ _ (by decide : (1 : ℕ) ≠ 10), rowDecoder] using hd.2

theorem BoundedWhileClauses_private_clause_row_shift (σ : Store) (base i : ℕ) (c : ThreeClause) :
    ThreeClauseAt σ (base + 6) i c ↔ ThreeClauseAt σ base (i + 1) c := by
  have h (j : ℕ) : clauseCell (base + 6) i j = clauseCell base (i + 1) j := by
    simp only [clauseCell_eq, clauseStride]; omega
  simp only [ThreeClauseAt, LiteralAt, literalPolCell, literalVarCell, h]

theorem BoundedWhileClauses_private_prefix_row_frame
    (s t : Store) (base : ℕ) (c : ThreeClause)
    (hf : ∀ r, BoundedWhileClauses_private_Frame r → r < base + 6 → s r = t r) (hb : 13 < base) :
    ThreeClauseAt s base 0 c ↔ ThreeClauseAt t base 0 c := by
  have hp (j : ℕ) (hj : j < 3) : s (literalPolCell base 0 j) = t (literalPolCell base 0 j) := by
    apply hf
    all_goals simp only [literalPolCell, clauseCell_eq, literalStride, Nat.mul_zero, Nat.add_zero]
    · unfold BoundedWhileClauses_private_Frame; omega
    · omega
  have hv (j : ℕ) (hj : j < 3) : s (literalVarCell base 0 j) = t (literalVarCell base 0 j) := by
    apply hf
    all_goals simp only [literalVarCell, clauseCell_eq, literalStride, Nat.mul_zero, Nat.add_zero]
    · unfold BoundedWhileClauses_private_Frame; omega
    · omega
  simp only [ThreeClauseAt, LiteralAt]
  cases c.l1 <;> cases c.l2 <;> cases c.l3 <;>
    rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
      hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]

theorem BoundedWhileClauses_private_rowLoop_correct
    (cs : List ThreeClause) (σ : Store)
    (hcur : 13 < σ 1) (hsep : σ 1 + (cs.flatMap encodeThreeClause).length ≤ σ 10)
    (hbits : BitsFrom σ (σ 1) (cs.flatMap encodeThreeClause))
    (hvar : ∀ c ∈ cs, ∀ l ∈ ThreeClause.literals c, l.var + 1 ≤ σ 10) :
    let τ := loopEval rowStep cs.length σ
    τ 1 = σ 1 + (cs.flatMap encodeThreeClause).length ∧
      τ 10 = σ 10 + 6 * cs.length ∧
      (∀ i (hi : i < cs.length), ThreeClauseAt τ (σ 10) i cs[i]) ∧
      (∀ r, BoundedWhileClauses_private_Frame r → r < σ 10 → τ r = σ r) := by
  induction cs generalizing σ with
  | nil => simp
  | cons c cs ih =>
    let s := rowStep.eval σ
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at hsep ⊢
    rw [loopEval_succ]
    have h := bitsFrom_append σ (σ 1) (encodeThreeClause c) (cs.flatMap encodeThreeClause) hbits
    have hrow := BoundedWhileClauses_private_rowStep_correct σ c hcur (by omega)
      (hvar c (by simp) c.l1 (by simp [ThreeClause.literals]))
      (hvar c (by simp) c.l2 (by simp [ThreeClause.literals]))
      (hvar c (by simp) c.l3 (by simp [ThreeClause.literals])) h.1
    have hsc : s 1 = σ 1 + (encodeThreeClause c).length := hrow.2.1
    have hsb : s 10 = σ 10 + 6 := hrow.2.2
    have hb' : BitsFrom s (s 1) (cs.flatMap encodeThreeClause) := by
      rw [hsc]
      apply bitsFrom_of_eq_on (hb := h.2)
      intro k hk
      apply BoundedWhileClauses_private_frame_step σ _ (by omega)
      · unfold BoundedWhileClauses_private_Frame; omega
      · exact Or.inl (by omega)
    have hrec := ih s (by omega) (by omega) hb'
      (fun d hd l hl => (hvar d (List.mem_cons_of_mem _ hd) l hl).trans (by omega))
    let t := loopEval rowStep cs.length s
    obtain ⟨hc, hb, hrows, hf⟩ := hrec
    change t 1 = _ ∧ t 10 = _ ∧ _ ∧ _
    refine ⟨by rw [show t 1 = _ from hc, hsc]; omega,
      by rw [show t 10 = _ from hb, hsb]; omega, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        change ThreeClauseAt t (σ 10) 0 c
        apply (BoundedWhileClauses_private_prefix_row_frame t s (σ 10) c (by simpa only [hsb] using hf) (by omega)).2
        exact hrow.1
      | succ i =>
        have hi' : i < cs.length := by omega
        change ThreeClauseAt t (σ 10) (i + 1) (cs[i]'hi')
        apply (BoundedWhileClauses_private_clause_row_shift t (σ 10) i cs[i]).1
        rw [← hsb]
        exact hrows i (by omega)
    · intro r hr hrb
      exact (hf r hr (by omega)).trans (BoundedWhileClauses_private_frame_step σ r (by omega) hr (Or.inl hrb))

theorem BoundedWhileClauses_private_endOfClauses (f : ValidThreeCNF) :
    clauseStart f + (clauseBits f).length = 2 * f.encode.length + relocateControlGap := by
  have h : f.encode.length = (f.val.numVars + 1) + (f.val.clauses.length + 1) +
      (clauseBits f).length := by
    simp [ValidThreeCNF.encode_eq, encodeThreeCNF_eq, clauseBits, encodeNat_length,
      Nat.add_assoc]
  unfold clauseStart inputBase
  omega

theorem clauseProgram_correct (f : ValidThreeCNF) :
    let τ := clauseProgram.eval (bitInputStore f.encode)
    τ 0 = f.encode.length ∧ τ 2 = f.val.numVars ∧ τ 3 = f.val.clauses.length ∧
      τ 5 = ExplicitDivision.Section3.alphabetSize f.val.numVars ∧
      τ 6 = ExplicitDivision.Section3.digitCount f.val.numVars ∧
      τ 10 = inputBound f.encode.length + 6 * f.val.clauses.length ∧
      (∀ i (hi : i < f.val.clauses.length),
        ThreeClauseAt τ (inputBound f.encode.length) i f.val.clauses[i]) := by
  let s := dimensionProgram.eval (bitInputStore f.encode)
  let σ := rowInit.eval s
  have hs := dimensionProgram_correct f
  change s 0 = _ ∧ s 2 = _ ∧ s 3 = _ ∧ s 1 = _ ∧ BitsFrom s _ _ ∧ s 5 = _ ∧ s 6 = _ ∧ _ at hs
  obtain ⟨h0, hn, hm, hc, hbits, hu, hg, _⟩ := hs
  have hB : σ 10 = inputBound f.encode.length := by
    simp [σ, rowInit, eval_assign, Expr.eval, h0, inputBound, Nat.add_assoc]
  have hframe (r : ℕ) (hr : r ≠ 10) : σ r = s r := by
    simp [σ, rowInit, eval_assign, writeReg_diff _ _ _ _ hr]
  have hcursor : σ 1 = clauseStart f := (hframe 1 (by decide)).trans hc
  have hsmall : 13 < clauseStart f := by unfold clauseStart inputBase relocateControlGap; omega
  have hbits' : BitsFrom σ (σ 1) (clauseBits f) := by
    rw [hcursor]
    apply bitsFrom_of_eq_on (hb := hbits)
    intro k _
    exact hframe _ (by omega)
  have he := BoundedWhileClauses_private_endOfClauses f
  have hsep : σ 1 + (clauseBits f).length ≤ σ 10 := by
    rw [hcursor, he, hB]; unfold inputBound; omega
  have hvar (c : ThreeClause) (hcl : c ∈ f.val.clauses) (l : Literal) (hl : l ∈ c.literals) :
      l.var + 1 ≤ σ 10 := by
    have hv := f.property c hcl l hl
    have hnv := encodeThreeCNF_numVars_succ_le f.val
    change f.val.numVars + 1 ≤ f.encode.length at hnv
    rw [hB]; unfold inputBound; omega
  have hloop := BoundedWhileClauses_private_rowLoop_correct f.val.clauses σ (by omega) hsep hbits' hvar
  let τ := loopEval rowStep f.val.clauses.length σ
  have hpres (r : ℕ) (hr : BoundedWhileClauses_private_Frame r) (hrb : r < 100) : τ r = s r := by
    have hcf := hloop.2.2.2 r hr (by rw [hB]; unfold inputBound relocateControlGap; omega)
    exact hcf.trans (hframe r hr.2.1)
  have hrun : clauseProgram.eval (bitInputStore f.encode) = τ := by
    simp only [clauseProgram, eval_seq, eval_forN, Expr.eval]
    change loopEval rowStep (σ 3) σ = τ
    rw [hframe 3 (by decide), hm]
  dsimp only
  rw [hrun]
  refine ⟨(hpres 0 (by decide) (by decide)).trans h0,
    (hpres 2 (by decide) (by decide)).trans hn, (hpres 3 (by decide) (by decide)).trans hm,
    (hpres 5 (by decide) (by decide)).trans hu, (hpres 6 (by decide) (by decide)).trans hg,
    hloop.2.1.trans (congrArg (· + 6 * f.val.clauses.length) hB), ?_⟩
  intro i hi
  rw [← hB]
  exact hloop.2.2.1 i hi


abbrev BoundedWhileClauses_private_decodeSlot (j : ℕ) := decodeLiteralProgAt 1 11 12 13 (.reg 10) 10 j

theorem BoundedWhileClauses_private_slot_bounded (B j : ℕ) (σ : Store) (hj : j < 3)
    (hbase : 13 < σ 10) (ha : σ 10 + 6 ≤ B) (hc : σ 1 + (σ 10 + 1) ≤ B) :
    ProgramBoundedIn B σ (BoundedWhileClauses_private_decodeSlot j) ∧ (BoundedWhileClauses_private_decodeSlot j).eval σ 10 = σ 10 ∧
      (BoundedWhileClauses_private_decodeSlot j).eval σ 1 ≤ σ 1 + (σ 10 + 1) := by
  let s := (readBitAdvanceProg 1 11).eval σ
  let t := writeReg (writeReg s 12 0) 13 0
  let u := (decodeUnaryProgAt 1 12 13 (.reg 10)).eval t
  let v := writeReg u (u 10 + 2 * j) (u 11)
  let w := writeReg v (v 10 + (2 * j + 1)) (v 12)
  have hc' : s 1 = σ 1 + 1 := (readBitAdvanceProg_eval 1 11 σ (by decide)).2
  have ht1 : t 1 = σ 1 + 1 := by
    unfold t
    rw [writeReg_diff _ _ _ _ (by decide : (1 : ℕ) ≠ 13),
      writeReg_diff _ _ _ _ (by decide : (1 : ℕ) ≠ 12), hc']
  have ht12 : t 12 = 0 := by
    unfold t; rw [writeReg_diff _ _ _ _ (by decide : (12 : ℕ) ≠ 13), writeReg_same]
  have ht10 : t 10 = σ 10 := by
    unfold t
    rw [writeReg_diff _ _ _ _ (by decide : (10 : ℕ) ≠ 13),
      writeReg_diff _ _ _ _ (by decide : (10 : ℕ) ≠ 12)]
    exact readBitAdvanceProg_frame 1 11 10 σ (by decide) (by decide)
  have hu10 : u 10 = σ 10 :=
    (decodeUnaryProgAt_frame 1 12 13 (.reg 10) 10 t (by decide) (by decide) (by decide)).trans ht10
  have hu1 : u 1 ≤ σ 1 + (σ 10 + 1) := by
    unfold u
    rw [decodeUnaryProgAt, eval_forN, Expr.eval]
    have h := loopEval_decodeUnaryStep_cursor_le 1 12 13
      (by decide) (by decide) (t 10) t
    omega
  have hv10 : v 10 = σ 10 := by
    unfold v
    rw [writeReg_diff _ _ _ _ (by omega : 10 ≠ u 10 + 2 * j), hu10]
  have hv1 : v 1 = u 1 := by
    unfold v
    rw [writeReg_diff _ _ _ _ (by omega : 1 ≠ u 10 + 2 * j)]
  have heval : (BoundedWhileClauses_private_decodeSlot j).eval σ = w := by
    simp only [decodeLiteralProgAt, eval_seq, eval_assign, eval_assignInd,
      literalPolCellAtBaseExpr, literalVarCellAtBaseExpr, Expr.eval, w, v, u, t, s]
  have hread := readBitAdvanceProg_programBoundedIn 1 11 B σ
    (by decide) ⟨by omega, by omega⟩ (by omega)
  have h12 : ProgramBoundedIn B s (.assign 12 (.const 0)) :=
    ⟨show 12 ≤ B by omega, Nat.zero_le _⟩
  have h13 : ProgramBoundedIn B (writeReg s 12 0) (.assign 13 (.const 0)) :=
    ⟨show 13 ≤ B by omega, Nat.zero_le _⟩
  have hloop : ProgramBoundedIn B t (decodeUnaryProgAt 1 12 13 (.reg 10)) := by
    apply decodeUnaryProgAt_programBoundedIn 1 12 13 B (.reg 10) t (by decide) (by decide)
      (show 10 ≤ B by omega) ⟨by omega, by omega, by omega⟩
    change ∀ m < t 10, _
    intro m hm
    have hu := loopEval_decodeUnaryStep_cursor_le 1 12 13 (by decide) (by decide) m t
    have hv := loopEval_decodeUnaryStep_count_le 1 12 13 (by decide) (by decide) m t
    exact ⟨by omega, by omega⟩
  have hp : ProgramBoundedIn B u (.assignInd (literalPolCellAtBaseExpr 10 j) (.reg 11)) := by
    change ((10 ≤ B ∧ 2 * j ≤ B ∧ u 10 + 2 * j ≤ B) ∧ 11 ≤ B ∧ u 10 + 2 * j ≤ B)
    omega
  have hv : ProgramBoundedIn B v (.assignInd (literalVarCellAtBaseExpr 10 j) (.reg 12)) := by
    change ((10 ≤ B ∧ 2 * j + 1 ≤ B ∧ v 10 + (2 * j + 1) ≤ B) ∧
      12 ≤ B ∧ v 10 + (2 * j + 1) ≤ B)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h : ProgramBoundedIn B σ (BoundedWhileClauses_private_decodeSlot j) := by
      simp only [decodeLiteralProgAt, programBoundedIn_seq_iff, eval_assign, Expr.eval]
      refine ⟨hread, h12, h13, hloop, hp, ?_⟩
      simpa only [v, eval_assignInd, literalPolCellAtBaseExpr, Expr.eval, u, t, s] using hv
    exact h
  · rw [heval]
    unfold w
    rw [writeReg_diff _ _ _ _ (by omega : 10 ≠ v 10 + (2 * j + 1)), hv10]
  · rw [heval]
    unfold w
    rw [writeReg_diff _ _ _ _ (by omega : 1 ≠ v 10 + (2 * j + 1)), hv1]
    exact hu1

theorem BoundedWhileClauses_private_rowStep_bounded (B : ℕ) (σ : Store) (hbase : 13 < σ 10)
    (ha : σ 10 + 6 ≤ B) (hc : σ 1 + 3 * (σ 10 + 1) ≤ B) :
    ProgramBoundedIn B σ rowStep := by
  let s := (BoundedWhileClauses_private_decodeSlot 0).eval σ
  let t := (BoundedWhileClauses_private_decodeSlot 1).eval s
  let u := (BoundedWhileClauses_private_decodeSlot 2).eval t
  have h0 := BoundedWhileClauses_private_slot_bounded B 0 σ (by decide) hbase ha (by omega)
  have hs : s 10 = σ 10 ∧ s 1 ≤ σ 1 + (σ 10 + 1) := h0.2
  have h1 := BoundedWhileClauses_private_slot_bounded B 1 s (by decide) (by omega) (by omega) (by omega)
  have ht : t 10 = s 10 ∧ t 1 ≤ s 1 + (s 10 + 1) := h1.2
  have h2 := BoundedWhileClauses_private_slot_bounded B 2 t (by decide) (by omega) (by omega) (by omega)
  have hu : u 10 = t 10 := h2.2.1
  have hfinal : ProgramBoundedIn B u (.assign 10 (.add (.reg 10) (.const 6))) := by
    change 10 ≤ B ∧ 10 ≤ B ∧ 6 ≤ B ∧ u 10 + 6 ≤ B
    omega
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  simpa only [rowDecoder, decodeThreeClauseProgAt, eval_seq, u, t, s] using hfinal

theorem BoundedWhileClauses_private_rowLoop_bounded (B : ℕ) (cs : List ThreeClause) (σ : Store)
    (hcur : 13 < σ 1) (hsep : σ 1 + (cs.flatMap encodeThreeClause).length ≤ σ 10)
    (hbits : BitsFrom σ (σ 1) (cs.flatMap encodeThreeClause))
    (hvar : ∀ c ∈ cs, ∀ l ∈ ThreeClause.literals c, l.var + 1 ≤ σ 10)
    (hB : σ 1 + (cs.flatMap encodeThreeClause).length +
      3 * (σ 10 + 6 * cs.length + 1) ≤ B) :
    ∀ k < cs.length, ProgramBoundedIn B (loopEval rowStep k σ) rowStep := by
  induction cs generalizing σ with
  | nil => simp
  | cons c cs ih =>
    intro k hk
    have hsep' : σ 1 + (encodeThreeClause c).length +
        (cs.flatMap encodeThreeClause).length ≤ σ 10 := by
      simpa only [List.flatMap_cons, List.length_append, Nat.add_assoc] using hsep
    have hB' : σ 1 + (encodeThreeClause c).length + (cs.flatMap encodeThreeClause).length +
        3 * (σ 10 + 6 * (cs.length + 1) + 1) ≤ B := by
      simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_assoc] using hB
    cases k with
    | zero =>
      rw [loopEval_zero]
      exact BoundedWhileClauses_private_rowStep_bounded B σ (by omega) (by omega) (by omega)
    | succ k =>
      let s := rowStep.eval σ
      have h := bitsFrom_append σ (σ 1) (encodeThreeClause c) (cs.flatMap encodeThreeClause) hbits
      have hrow := BoundedWhileClauses_private_rowStep_correct σ c hcur (by omega)
        (hvar c (by simp) c.l1 (by simp [ThreeClause.literals]))
        (hvar c (by simp) c.l2 (by simp [ThreeClause.literals]))
        (hvar c (by simp) c.l3 (by simp [ThreeClause.literals])) h.1
      have hsc : s 1 = σ 1 + (encodeThreeClause c).length := hrow.2.1
      have hsb : s 10 = σ 10 + 6 := hrow.2.2
      have hb' : BitsFrom s (s 1) (cs.flatMap encodeThreeClause) := by
        rw [hsc]
        apply bitsFrom_of_eq_on (hb := h.2)
        intro i hi
        apply BoundedWhileClauses_private_frame_step σ _ (by omega)
        · unfold BoundedWhileClauses_private_Frame; omega
        · exact Or.inl (by omega)
      rw [loopEval_succ]
      exact ih s (by omega) (by omega) hb'
        (fun d hd l hl => (hvar d (List.mem_cons_of_mem _ hd) l hl).trans (by omega))
        (by omega) k (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)

def clauseBound (L : ℕ) : ℕ := dimensionBound L + 4 * (inputBound L + 6 * L + 1)

theorem clauseProgram_bounded (f : ValidThreeCNF) :
    ProgramBoundedIn (clauseBound f.encode.length) (bitInputStore f.encode) clauseProgram := by
  let L := f.encode.length
  let B := clauseBound L
  let s := dimensionProgram.eval (bitInputStore f.encode)
  let σ := rowInit.eval s
  have hs := dimensionProgram_correct f
  change s 0 = L ∧ s 2 = _ ∧ s 3 = _ ∧ s 1 = _ ∧ BitsFrom s _ _ ∧ s 5 = _ ∧ s 6 = _ ∧ _ at hs
  obtain ⟨h0, _, hm, hc, hbits, _⟩ := hs
  have hB : σ 10 = inputBound L := by
    simp [σ, rowInit, eval_assign, Expr.eval, h0, inputBound, Nat.add_assoc]
  have hframe (r : ℕ) (hr : r ≠ 10) : σ r = s r := by
    simp [σ, rowInit, eval_assign, writeReg_diff _ _ _ _ hr]
  have hcursor : σ 1 = clauseStart f := (hframe 1 (by decide)).trans hc
  have hsmall : 13 < clauseStart f := by unfold clauseStart inputBase relocateControlGap; omega
  have hbits' : BitsFrom σ (σ 1) (clauseBits f) := by
    rw [hcursor]
    apply bitsFrom_of_eq_on (hb := hbits)
    intro k _
    exact hframe _ (by omega)
  have he : clauseStart f + (clauseBits f).length = 2 * L + relocateControlGap := BoundedWhileClauses_private_endOfClauses f
  have hsep : σ 1 + (clauseBits f).length ≤ σ 10 := by
    rw [hcursor, he, hB]; unfold inputBound; omega
  have hvar (c : ThreeClause) (hcl : c ∈ f.val.clauses) (l : Literal) (hl : l ∈ c.literals) :
      l.var + 1 ≤ σ 10 := by
    have hv := f.property c hcl l hl
    have hnv : f.val.numVars + 1 ≤ L := encodeThreeCNF_numVars_succ_le f.val
    rw [hB]; unfold inputBound; omega
  have hcount : f.val.clauses.length + 1 ≤ L := encodeThreeCNF_clauseCount_succ_le f.val
  have hbound : inputBound L ≤ B := by unfold B clauseBound; have := Nat.le_add_left (inputBound L + 6 * L + 1) (3 * (inputBound L + 6 * L + 1)); omega
  have hloop := BoundedWhileClauses_private_rowLoop_bounded B f.val.clauses σ (by omega) hsep hbits' hvar (by
    change σ 1 + (clauseBits f).length + _ ≤ B
    rw [hcursor, he, hB]
    unfold B clauseBound inputBound
    omega)
  have hinit : ProgramBoundedIn B s rowInit := by
    change 10 ≤ B ∧ (2 ≤ B ∧ 0 ≤ B ∧ 2 * s 0 ≤ B) ∧
      relocateControlGap + 8 ≤ B ∧ 2 * s 0 + (relocateControlGap + 8) ≤ B
    unfold inputBound at hbound
    unfold relocateControlGap at hbound ⊢
    omega
  refine ⟨programBoundedIn_mono _ (by unfold clauseBound; omega) (dimensionProgram_bounded f),
    hinit, show 3 ≤ B by unfold inputBound relocateControlGap at hbound; omega, ?_⟩
  change ∀ k < σ 3, _
  rw [hframe 3 (by decide), hm]
  exact hloop

theorem clauseProgram_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, clauseProgram.cost (bitInputStore f.encode) ≤
        c * (f.encode.length + 1) ^ c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c * (f.encode.length + 1) ^ bit_c ∧
        CompiledOperandBound clauseProgram f.encode W) := by
  let input : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (relocateControlGap + 8)
  let q : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ^ 2 + input +
    Polynomial.C 4 * (input + Polynomial.C 6 * Polynomial.X + 1)
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode clauseProgram clauseBound q
  · intro length
    simp [q, input, clauseBound, dimensionBound, inputBound, Nat.add_assoc]
  · refine ⟨⟨?_, gridProgram_scanFree⟩, trivial, ?_⟩
    · simp [inputProgram, initCursor, decodeHeader, relocateProg, relocateSetup, relocateStep,
        relocateCtlAssign, decodeThreeCNFHeaderProgAt, decodeUnaryProgAt, decodeUnaryStep, ScanFree]
    · simp [rowStep, rowDecoder, decodeThreeClauseProgAt, decodeLiteralProgAt,
        readBitAdvanceProg, decodeUnaryProgAt, decodeUnaryStep, ScanFree]
  · exact clauseProgram_bounded

end ExplicitDivision.BoundedWhileClauses


