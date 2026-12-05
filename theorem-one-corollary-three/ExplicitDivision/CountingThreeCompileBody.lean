module

public import Mathlib
public import ExplicitDivision.CountingThreeInit

/-! Compose the input reader with the verified block writer and calculate
the exact serialized output size. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length encodeList)

theorem countingEncoding_parts (φ : CNF) :
    (countingThreeCNF φ).encode =
      encodeNat (countingThreeCNF φ).val.numVars ++
        encodeNat (countingThreeCNF φ).val.clauses.length ++
        pinPrefix φ (countingBase φ) ++ formulaPayload (countingBase φ) φ.clauses := by
  simp [ValidThreeCNF.encode_eq,encodeThreeCNF_eq,encodeList,countingThreeCNF,
    countingThreeFormula,pinUnused,pinPrefix,formulaPayload,List.flatMap_append,List.flatMap,List.append_assoc]

theorem formulaPayload_length_le (φ : CNF) :
    (formulaPayload (countingBase φ) φ.clauses).length ≤ maxCountingPayload (countingBase φ) := by
  have h := encodeCountingThreeCNF_length_le φ
  rw [countingEncoding_parts] at h
  simp only [List.length_append] at h
  unfold maxCountingPayload
  omega

def countingBodyProgram : Program :=
  .seq countingCompilerInit
    (.seq (readCNFNat clauseCountReg) (.forN (.reg clauseCountReg) writeClauseBlock))

theorem countingBodyProgram_scanFree : ScanFree countingBodyProgram :=
  ⟨countingCompilerInit_scanFree,readCNFNat_scanFree _,writeClauseBlock_scanFree⟩

structure CountingBodyReady (s : Store) (φ : CNF) : Prop where
  inputLen : s 0 = countingBase φ
  clauses : s clauseCountReg = φ.clauses.length
  fresh : s freshReg = (countingThreeCNF φ).val.numVars
  seenBase : s seenBaseReg = maskBase (countingBase φ)
  bodyBase : s bodyBaseReg = blocksBase (countingBase φ)
  out : s outputCursorReg = blocksBase (countingBase φ)+(formulaPayload (countingBase φ) φ.clauses).length
  seen : ∀ i < countingBase φ, s (maskBase (countingBase φ)+i) = if cnfHasVar φ i then 1 else 0
  bits : BitsFrom s (blocksBase (countingBase φ)) (formulaPayload (countingBase φ) φ.clauses)

theorem countingBodyProgram_correct_bounded (φ : CNF) :
    let s := bitInputStore (encodeCNF φ)
    let t := countingBodyProgram.eval s
    CountingBodyReady t φ ∧ ProgramBoundedIn (countingCompilerBudget (countingBase φ)) s countingBodyProgram := by
  let L := countingBase φ
  let B := countingCompilerBudget L
  let s := bitInputStore (encodeCNF φ)
  let t := countingCompilerInit.eval s
  let u := (readCNFNat clauseCountReg).eval t
  let v := loopEval writeClauseBlock φ.clauses.length u
  have h := countingCompilerInit_correct_bounded (encodeCNF φ)
  have d : CountingInit t (encodeCNF φ) := h.1
  have hB : 3*L+130 ≤ B := by unfold B countingCompilerBudget assembleBase blocksBase; omega
  have hL : φ.clauses.length+1 ≤ L := by have := cnfCounts_le_bits φ; omega
  have hp : t 1+(encodeCNF φ).length ≤ maskBase L := by
    simpa only [d.seenBase,L,countingBase] using d.input.inputHi
  have hp' : t 1+(encodeNat φ.clauses.length).length+(φ.clauses.flatMap encodeClause).length ≤ maskBase L := by
    simpa only [encodeCNF_split,List.length_append,Nat.add_assoc] using hp
  have hseenT : 50 < t seenBaseReg := by rw [d.seenBase]; unfold maskBase; omega
  have dO : s 0 = L := rfl
  have hh := readCNFNat_correct_bounded t clauseCountReg φ.clauses.length B (φ.clauses.flatMap encodeClause)
    (by decide) (by decide) (by decide) (by have := d.input.inputLo; change max 11 4 < _; omega)
    (by simpa only [encodeCNF_split] using d.input.bitsAt) (by rwa [d.inputLen])
    (by have hlocal := hp'; rw [encodeNat_length,maskBase] at hlocal; omega)
  have fu (r : ℕ) (h1 : r ≠ 1) (h11 : r ≠ clauseCountReg) (h4 : r ≠ 4) : u r = t r :=
    hh.2.2.2.1 r h1 h11 h4
  have hu0 : u 0 = L := (fu _ (by decide) (by decide) (by decide)).trans d.inputLen
  have huc : u clauseCountReg = φ.clauses.length := hh.2.1
  have huf : u freshReg = L := (fu _ (by decide) (by decide) (by decide)).trans d.firstFresh
  have hu42 : u seenBaseReg = maskBase L := (fu _ (by decide) (by decide) (by decide)).trans d.seenBase
  have hu43 : u bodyBaseReg = blocksBase L := (fu _ (by decide) (by decide) (by decide)).trans d.bodyBase
  have hu40 : u outputCursorReg = blocksBase L := (fu _ (by decide) (by decide) (by decide)).trans d.outputCursor
  have hu1 : u 1 = t 1+(encodeNat φ.clauses.length).length := hh.1
  have hdu : GateScanData u (φ.clauses.flatMap encodeClause ++ []) := by
    refine ⟨by rw [hu1]; have := d.input.inputLo; omega,?_,?_,?_⟩
    · rw [List.append_nil,hu1,hu42]
      exact hp'
    · rw [hu42,hu0,hu40]
      simp [maskBase,blocksBase]; omega
    · simpa only [List.append_nil] using hh.2.2.1
  have hpay : (formulaPayload L φ.clauses).length ≤ maxCountingPayload L := formulaPayload_length_le φ
  have hfast := writeBody_correct_bounded u B φ.clauses [] hdu (by
      intro c hc
      rw [hu0]
      exact (encodeCNF_scan_bounds φ c.lits (List.mem_map.mpr ⟨c,hc,rfl⟩)).1)
    (by rw [hu0]; exact cnfVars_bounded φ)
    (by rw [hu40,huf]; exact (Nat.add_le_add_left hpay _).trans (by
      change blocksBase L+maxCountingPayload L ≤ blocksBase L+maxCountingPayload L+128+maxCountingPayload L+L+128
      omega))
    (by rw [huf]; have := countingThree_numVars_le φ; change blockEnd L φ.clauses ≤ 2*L at this; omega)
  have hbase : 50 < maskBase L := by unfold maskBase; omega
  have hO : 50 < blocksBase L := by unfold blocksBase; omega
  have frameV (r : ℕ) (hr : r < 11 ∨ 14 < r) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
      (hr4 : r ≠ 4) (hr40 : r ≠ outputCursorReg) (hl : r < maskBase L) (hp : r < blocksBase L) :
      v r = t r :=
    (hfast.1.frame _ hr1 hr2 hr3 hr4 (by change r ≠ 12; omega)
      (by change r ≠ 13; omega) (by change r ≠ 14; omega) hr40 (Or.inl (by rwa [hu42]))
      (Or.inl (by rwa [hu40]))).trans (fu _ hr1 (by change r ≠ 11; omega) hr4)
  have hex : countingBodyProgram.eval s = v := by
    simp only [countingBodyProgram,eval_seq,eval_forN,Expr.eval_reg]
    change loopEval writeClauseBlock (u clauseCountReg) u = v
    rw [huc]
  dsimp only
  rw [hex]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨h.2,hh.2.2.2.2,?_⟩⟩
  · exact (frameV 0 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega)).trans d.inputLen
  · exact (hfast.1.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl (by rw [hu42]; change 11 < _; omega))
      (Or.inl (by rw [hu40]; change 11 < _; omega))).trans huc
  · exact hfast.1.fresh.trans (by rw [huf]; rfl)
  · exact (frameV _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by change 42 < _; omega) (by change 42 < _; omega)).trans d.seenBase
  · exact (frameV _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by change 43 < _; omega) (by change 43 < _; omega)).trans d.bodyBase
  · simpa only [hu40,huf] using hfast.1.out.1
  · intro j hj
    have H := hfast.1.seen j (by rwa [hu0])
    have Z : u (maskBase L+j) = 0 := (fu _ (by omega) (by change _ ≠ 11; omega) (by omega)).trans
      (by simpa only [d.seenBase,L,countingBase] using d.seenZero j hj)
    rw [hu42,Z] at H
    exact H
  · simpa only [hu40,huf] using hfast.1.out.2
  · change ProgramBoundedIn B u (.forN (.reg clauseCountReg) writeClauseBlock)
    exact ⟨show clauseCountReg ≤ B by change 11 ≤ B; omega,by simpa only [Expr.eval_reg,huc,IteratesBounded] using hfast.2⟩

end ExplicitDivision.Counting



