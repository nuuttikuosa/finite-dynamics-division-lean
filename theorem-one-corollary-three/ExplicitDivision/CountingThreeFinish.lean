module

public import Mathlib
public import ExplicitDivision.CountingThreeCompileBody

/-! Assemble the exact target bitstream and publish it through the verified
forward-output ABI. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length)

abbrev outputClauseCountReg : ℕ := 50
abbrev assembledBaseReg : ℕ := 41

def payloadCapacityExpr : Expr :=
  .mul (.const 64) (.mul (.add (.reg 0) (.const 1)) (.add (.reg 0) (.const 1)))

def beginAssembly : Program :=
  .seq (.assign bodyLenReg (.sub (.reg outputCursorReg) (.reg bodyBaseReg)))
    (.seq (.assign outputClauseCountReg
      (.add (.reg 0) (.sub (.mul (.const 3) (.sub (.reg freshReg) (.reg 0))) (.reg clauseCountReg))))
      (.seq (.assign assembledBaseReg (.add (.add (.reg bodyBaseReg) payloadCapacityExpr) (.const 128)))
        (.assign outputCursorReg (.reg assembledBaseReg))))

def writeCountingHeader : Program :=
  .seq (writeUnaryProgAt 0 outputCursorReg freshReg)
    (writeUnaryProgAt 0 outputCursorReg outputClauseCountReg)

def countingFinishProgram : Program :=
  .seq beginAssembly (.seq writeCountingHeader (.seq writePins (.seq appendBody
    (.seq (.assign 42 (.sub (.reg outputCursorReg) (.reg assembledBaseReg))) ExplicitDivision.TheoremOne.publishOutput))))

theorem countingFinishProgram_scanFree : ScanFree countingFinishProgram :=
  ⟨⟨trivial,trivial,trivial,trivial⟩,
    ⟨scanFree_writeUnaryProgAt _ _ _,scanFree_writeUnaryProgAt _ _ _⟩,writePins_scanFree,
    appendBody_scanFree,trivial,ExplicitDivision.TheoremOne.publishOutput_scanFree⟩

theorem CountingThreeFinish_private_assemblyPoints (φ : CNF) :
    let L := countingBase φ
    let n := (countingThreeCNF φ).val.numVars
    let c := (countingThreeCNF φ).val.clauses.length
    c = L+(3*(n-L)-φ.clauses.length) := by
  dsimp only
  change (pinUnused φ ++ formulaBlocks (countingBase φ) φ.clauses).length =
    countingBase φ+(3*(blockEnd (countingBase φ) φ.clauses-countingBase φ)-φ.clauses.length)
  simp only [List.length_append,pinUnused,List.length_map,List.length_range,formulaBlocks_length,blockEnd_count]
  omega

theorem CountingThreeFinish_private_writeUnaryCount_correct (s : Store) (B r : ℕ) (hr : r ≠ outputCursorReg)
    (hlo : max outputCursorReg r < s outputCursorReg) (hcap : s outputCursorReg+s r+1 ≤ B) :
    ThreeWrite s ((writeUnaryProgAt 0 outputCursorReg r).eval s) (encodeNat (s r)) ∧
      ProgramBoundedIn B s (writeUnaryProgAt 0 outputCursorReg r) := by
  have hw := writeUnaryProgAt_correct (base := 0) (c := outputCursorReg) (k := r) (σ := s)
    hr.symm (by omega) (by omega)
  refine ⟨⟨by simpa only [encodeNat_length,Nat.add_assoc] using hw.1,
    by simpa only [Nat.zero_add] using hw.2.1,?_⟩,?_⟩
  · intro j hj hreg
    exact writeUnaryProgAt_frame (base := 0) hr.symm (by omega) (by omega) hj
      (by simpa only [Nat.zero_add,encodeNat_length,Nat.add_assoc] using hreg)
  · exact writeUnaryProgAt_bounded (base := 0) hr.symm (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simpa only [Nat.zero_add] using hcap)

theorem CountingThreeFinish_private_writeCountingHeader_correct (s : Store) (B : ℕ)
    (hlo : 50 < s outputCursorReg) (hcap : s outputCursorReg+s freshReg+1+s outputClauseCountReg+1 ≤ B) :
    ThreeWrite s (writeCountingHeader.eval s) (encodeNat (s freshReg) ++ encodeNat (s outputClauseCountReg)) ∧
      ProgramBoundedIn B s writeCountingHeader := by
  have ha := CountingThreeFinish_private_writeUnaryCount_correct s B freshReg (by decide)
    (by change max 40 13 < _; omega) (by omega)
  let t := (writeUnaryProgAt 0 outputCursorReg freshReg).eval s
  have ht40 : t outputCursorReg = s outputCursorReg+s freshReg+1 := by
    simpa only [encodeNat_length,Nat.add_assoc] using ha.1.cursor
  have ht50 : t outputClauseCountReg = s outputClauseCountReg :=
    ha.1.frame _ (by decide) (Or.inl (by change 50 < _; omega))
  have hb := CountingThreeFinish_private_writeUnaryCount_correct t B outputClauseCountReg (by decide)
    (by change max 40 50 < _; omega) (by rwa [ht40,ht50])
  have he := ha.1.join (by simpa only [ht50] using hb.1) (by change 40 < _; omega)
  exact ⟨by simpa only [writeCountingHeader,eval_seq,t] using he,⟨ha.2,hb.2⟩⟩

set_option maxHeartbeats 1600000 in
theorem countingFinishProgram_correct_bounded (φ : CNF) (s : Store) (d : CountingBodyReady s φ)
    (hV : StoreValuesLe (countingCompilerBudget (countingBase φ)) s) :
    let t := countingFinishProgram.eval s
    let bits := (countingThreeCNF φ).encode
    t 0 = ExplicitDivision.TheoremOne.outputBase ∧ t 1 = bits.length ∧
      BitsFrom t ExplicitDivision.TheoremOne.outputBase bits ∧
      ProgramBoundedIn (countingCompilerBudget (countingBase φ)) s countingFinishProgram := by
  let L := countingBase φ
  let n := (countingThreeCNF φ).val.numVars
  let C := (countingThreeCNF φ).val.clauses.length
  let B := countingCompilerBudget L
  let P := maxCountingPayload L
  let A := assembleBase L
  let tail := formulaPayload L φ.clauses
  let head := encodeNat n ++ encodeNat C
  let pins := pinPrefix φ L
  let bits := (countingThreeCNF φ).encode
  have hn : n ≤ 2*L := countingThree_numVars_le φ
  have hC : C ≤ 4*L := countingThree_numClauses_le φ
  have hFP : bits.length ≤ P := encodeCountingThreeCNF_length_le φ
  have hBudget : B = A+P+L+128 := rfl
  have hArea : A = blocksBase L+P+128 := rfl
  have hBlocks : blocksBase L = 3*L+128 := rfl
  have hMask : maskBase L = 2*L+128 := rfl
  have hE : bits = head++pins++tail := countingEncoding_parts φ
  have hlim : A+head.length+pins.length+tail.length ≤ B := by
    have hh : bits.length ≤ P := hFP
    rw [hE,List.length_append,List.length_append] at hh
    omega
  have hsmall : 50 < A := by unfold A assembleBase blocksBase; omega
  have hB : 50 ≤ B := by omega
  have hA0 : 1 ≤ B := by omega
  have htL : tail.length ≤ P := formulaPayload_length_le φ
  have hS : blocksBase L+tail.length ≤ A := by unfold A assembleBase; omega
  have hsep : maskBase L+L ≤ A := by unfold A assembleBase maskBase blocksBase; omega
  have hpub : ExplicitDivision.TheoremOne.outputBase + bits.length ≤ A := by
    change 64+bits.length ≤ A
    unfold A assembleBase blocksBase
    omega
  have hs0 : s 0 = L := d.inputLen
  have hs13 : s freshReg = n := d.fresh
  have hs11 : s clauseCountReg = φ.clauses.length := d.clauses
  have hs43 : s bodyBaseReg = blocksBase L := d.bodyBase
  have hs40 : s outputCursorReg = blocksBase L+tail.length := d.out
  have hs42 : s seenBaseReg = maskBase L := d.seenBase
  have hnat : head.length = n+1+C+1 := by simp [head,encodeNat_length,Nat.add_assoc]
  have hLen : bits.length = head.length+pins.length+tail.length := by
    rw [hE,List.length_append,List.length_append]
  have hA : A = s bodyBaseReg+(64*((s 0+1)*(s 0+1)))+128 := by
    simp [A,assembleBase,hs43,hs0,maxCountingPayload,pow_two]
  have hc : s 0+(3*(s freshReg-s 0)-s clauseCountReg) = C := by
    rw [hs0,hs13,hs11]
    exact (CountingThreeFinish_private_assemblyPoints φ).symm
  have hlen : s outputCursorReg-s bodyBaseReg = tail.length := by rw [hs40,hs43]; omega
  let u := beginAssembly.eval s
  have heU : u = writeReg (writeReg (writeReg (writeReg s bodyLenReg tail.length) outputClauseCountReg C)
      assembledBaseReg A) outputCursorReg A := by
    simp only [u,beginAssembly,eval_seq,eval_assign,Expr.eval,payloadCapacityExpr,
      bodyLenReg,outputClauseCountReg,assembledBaseReg,outputCursorReg,freshReg,bodyBaseReg,clauseCountReg,
      writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (13:ℕ) ≠ 44),
      writeReg_diff _ _ _ _ (by decide : (11:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (43:ℕ) ≠ 50),
      writeReg_diff _ _ _ _ (by decide : (43:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 50),
      writeReg_same]
    exact congrArg (fun (t : Store) => t) (by
      change writeReg (writeReg (writeReg (writeReg s bodyLenReg (s outputCursorReg-s bodyBaseReg))
        outputClauseCountReg (s 0+(3*(s freshReg-s 0)-s clauseCountReg))) assembledBaseReg
          (s bodyBaseReg+64*((s 0+1)*(s 0+1))+128)) outputCursorReg
          (s bodyBaseReg+64*((s 0+1)*(s 0+1))+128) = _
      rw [hlen,hc,← hA])
  have fu (r : ℕ) (h1 : r ≠ bodyLenReg) (h2 : r ≠ outputClauseCountReg)
      (h3 : r ≠ assembledBaseReg) (h4 : r ≠ outputCursorReg) : u r = s r := by
    rw [heU,writeReg_diff _ _ _ _ h4,writeReg_diff _ _ _ _ h3,writeReg_diff _ _ _ _ h2,writeReg_diff _ _ _ _ h1]
  have u40 : u outputCursorReg = A := by rw [heU,writeReg_same]
  have u41 : u assembledBaseReg = A := by
    rw [heU,writeReg_diff _ _ _ _ (by decide : (41:ℕ) ≠ 40),writeReg_same]
  have u44 : u bodyLenReg = tail.length := by
    rw [heU,writeReg_diff _ _ _ _ (by decide : (44:ℕ) ≠ 40),writeReg_diff _ _ _ _ (by decide : (44:ℕ) ≠ 41),
      writeReg_diff _ _ _ _ (by decide : (44:ℕ) ≠ 50),writeReg_same]
  have u50 : u outputClauseCountReg = C := by
    rw [heU,writeReg_diff _ _ _ _ (by decide : (50:ℕ) ≠ 40),writeReg_diff _ _ _ _ (by decide : (50:ℕ) ≠ 41),writeReg_same]
  have u13 : u freshReg = n := (fu _ (by decide) (by decide) (by decide) (by decide)).trans hs13
  have u0 : u 0 = L := (fu _ (by decide) (by decide) (by decide) (by decide)).trans hs0
  have hUbound : ProgramBoundedIn B s beginAssembly := by
    have hb := hV bodyBaseReg
    have ho := hV outputCursorReg
    have hg : (s 0+1)*(s 0+1) ≤ 64*((s 0+1)*(s 0+1)) :=
      Nat.le_mul_of_pos_left _ (by decide)
    have hPval : P = 64*((L+1)*(L+1)) := by simp [P,maxCountingPayload,pow_two]
    have hProd : 3*(n-L) ≤ B := by omega
    have hNnext : L+1 ≤ B := by omega
    have hPoly : (L+1)*(L+1) ≤ P := by rw [hPval]; exact Nat.le_mul_of_pos_left _ (by decide)
    have hSmallExpr : L+1 ≤ (L+1)*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [beginAssembly,payloadCapacityExpr,ProgramBoundedIn,ExprBoundedIn,eval_assign,Expr.eval,
      bodyLenReg,outputClauseCountReg,assembledBaseReg,outputCursorReg,freshReg,bodyBaseReg,clauseCountReg,
      writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (13:ℕ) ≠ 44),
      writeReg_diff _ _ _ _ (by decide : (11:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (43:ℕ) ≠ 50),
      writeReg_diff _ _ _ _ (by decide : (43:ℕ) ≠ 44),writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 50)]
    repeat' apply And.intro
    all_goals first
    | exact hb
    | exact ho
    | exact hA.ge.trans (show A ≤ B by omega)
    | rw [hc]; omega
    | simpa only [hs0,hs13] using hProd
    | rw [writeReg_same, ← hA]; omega
    | (try simp only [hs0,hs13,hs43,hs11,writeReg_same])
      try rw [← hPval]
      omega
    | fail "unresolved arithmetic bound"
  let v := writeCountingHeader.eval u
  have hv := CountingThreeFinish_private_writeCountingHeader_correct u B (by rwa [u40])
    (by rw [u40,u13,u50]; omega)
  have v40 : v outputCursorReg = A+head.length := by
    simpa only [u40,u13,u50] using hv.1.cursor
  have fV (r : ℕ) (h1 : r ≠ outputCursorReg) (hr : r < A ∨ A+head.length ≤ r) : v r = u r :=
    hv.1.frame _ h1 (by simpa only [u40,u13,u50] using hr)
  have fLow (r : ℕ) (hr : r < A) (h1 : r ≠ bodyLenReg) (h2 : r ≠ outputClauseCountReg)
      (h3 : r ≠ assembledBaseReg) (h4 : r ≠ outputCursorReg) : v r = s r :=
    (fV _ h4 (Or.inl hr)).trans (fu _ h1 h2 h3 h4)
  have v0 : v 0 = L := (fV _ (by decide) (Or.inl (by omega))).trans u0
  have v42 : v seenBaseReg = maskBase L :=
    (fLow _ (by change 42 < A; omega) (by decide) (by decide) (by decide) (by decide)).trans hs42
  have vseen (i : ℕ) (hi : i < L) :
      v (v seenBaseReg+i) = if cnfHasVar φ i then 1 else 0 := by
    rw [v42,fLow _ (by omega) (by unfold maskBase; change _ ≠ 44; omega)
      (by unfold maskBase; change _ ≠ 50; omega) (by unfold maskBase; change _ ≠ 41; omega)
      (by unfold maskBase; change _ ≠ 40; omega)]
    exact d.seen i hi
  have hUV := program_eval_storeValuesLe s beginAssembly hA0 hV hUbound ⟨trivial,trivial,trivial,trivial⟩
  have hVV := program_eval_storeValuesLe u writeCountingHeader hA0 hUV hv.2
    ⟨scanFree_writeUnaryProgAt _ _ _,scanFree_writeUnaryProgAt _ _ _⟩
  have hpins := writePins_correct_bounded v B φ v0 (by rw [v40]; omega) hB
    (by rw [v42]; change maskBase L+L ≤ B; omega) (by rw [v42,v40]; change maskBase L+L ≤ A+head.length; omega)
    (by rw [v40]; change A+head.length+pins.length ≤ B; omega)
    (by rw [v42]; omega) vseen hVV
  let w := writePins.eval v
  have w40 : w outputCursorReg = A+head.length+pins.length := by simpa only [v40] using hpins.1.1
  have fW (r : ℕ) (h1 : r ≠ pinIndexReg) (h2 : r ≠ outputCursorReg) (hr : r < A+head.length) : w r = v r :=
    hpins.2.1 _ h1 h2 (Or.inl (by rwa [v40]))
  have w43 : w bodyBaseReg = blocksBase L := (fW _ (by decide) (by decide) (by change 43 < _; omega)).trans
    ((fLow _ (by change 43 < A; omega) (by decide) (by decide) (by decide) (by decide)).trans hs43)
  have w44 : w bodyLenReg = tail.length := (fW _ (by decide) (by decide) (by change 44 < _; omega)).trans
    ((fV _ (by decide) (Or.inl (by change 44 < A; omega))).trans u44)
  have wb : BitsFrom w (w bodyBaseReg) tail := by
    rw [w43]
    apply bitsFrom_of_eq_on (hb := d.bits)
    intro i hi
    have hmin : 50 < blocksBase L+i := by omega
    have hlt : blocksBase L+i < A :=
      lt_of_lt_of_le (Nat.add_lt_add_left (show i < tail.length from hi) _) hS
    have hn (r : ℕ) (hr : r ≤ 50) : blocksBase L+i ≠ r :=
      (lt_of_le_of_lt hr hmin).ne'
    have hw : w (blocksBase L+i) = v (blocksBase L+i) :=
      fW _ (hn _ (by decide)) (hn _ (by decide)) (lt_of_lt_of_le hlt (by omega))
    have hv : v (blocksBase L+i) = s (blocksBase L+i) :=
      fLow _ hlt (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))
    exact hw.trans hv
  have wV := program_eval_storeValuesLe v writePins hA0 hVV hpins.2.2 writePins_scanFree
  have happ := appendBody_correct_bounded w B tail w44 wb (by rw [w43]; unfold blocksBase; omega)
    (by rw [w43,w40]; omega) (by rw [w40]; exact hlim) wV
  let x := appendBody.eval w
  have fx (r : ℕ) (h1 : r ≠ outputCursorReg) (h2 : r ≠ bodyCopyReg)
      (hr : r < A+head.length+pins.length) : x r = w r :=
    happ.2.1 _ h1 h2 (Or.inl (by rwa [w40]))
  have x40 : x outputCursorReg = A+head.length+pins.length+tail.length := by simpa only [w40] using happ.1.1
  have x41 : x assembledBaseReg = A := (fx _ (by decide) (by decide) (by change 41 < _; omega)).trans
    ((fW _ (by decide) (by decide) (by change 41 < _; omega)).trans
      ((fV _ (by decide) (Or.inl (by change 41 < A; omega))).trans u41))
  have headAt : BitsFrom x A head := by
    have hbits : BitsFrom v A head := by simpa only [u40,u13,u50] using hv.1.bits
    apply bitsFrom_of_eq_on (hb := hbits)
    intro i hi
    exact (fx _ (by change _ ≠ 40; omega) (by change _ ≠ 45; omega) (by omega)).trans
      (fW _ (by change _ ≠ 10; omega) (by change _ ≠ 40; omega) (by omega))
  have pinsAt : BitsFrom x (A+head.length) pins := by
    have hbits : BitsFrom w (A+head.length) pins := by simpa only [v40] using hpins.1.2
    apply bitsFrom_of_eq_on (hb := hbits)
    intro i hi
    exact fx _ (by change _ ≠ 40; omega) (by change _ ≠ 45; omega) (by omega)
  have xbits : BitsFrom x A bits := by
    rw [hE]
    exact (headAt.append pinsAt).append (by
      rw [List.length_append,← Nat.add_assoc,← w40]
      exact happ.1.2)
  have xlen : x outputCursorReg-x assembledBaseReg = bits.length := by
    rw [x40,x41,hLen]
    omega
  let y := writeReg x 42 bits.length
  have y41 : y 41 = A := (writeReg_diff _ _ _ _ (by decide)).trans x41
  have y42 : y 42 = bits.length := writeReg_same ..
  have ybits : BitsFrom y (y 41) bits := by
    rw [y41]
    exact bitsFrom_of_eq_on (fun _ _ => writeReg_diff _ _ _ _ (by omega)) xbits
  have yV : StoreValuesLe B y := storeValuesLe_writeReg
    (program_eval_storeValuesLe w appendBody hA0 wV happ.2.2 appendBody_scanFree) 42
    (show bits.length ≤ B by omega)
  have hP := ExplicitDivision.TheoremOne.publishOutput_correct_bounded B y bits y42 ybits
    (by rw [y41];exact hpub) (by rw [y41,hLen]; omega) yV
  have hY : (Program.assign 42 (.sub (.reg outputCursorReg) (.reg assembledBaseReg))).eval x = y := by
    simp only [eval_assign,Expr.eval,xlen,y]
  have hX : countingFinishProgram.eval s = ExplicitDivision.TheoremOne.publishOutput.eval y := by
    simp only [countingFinishProgram,eval_seq]
    have hx : appendBody.eval (writePins.eval (writeCountingHeader.eval (beginAssembly.eval s))) = x := rfl
    rw [hx,hY]
  dsimp only
  rw [hX]
  refine ⟨hP.1,hP.2.1,hP.2.2.1,⟨hUbound,hv.2,hpins.2.2,happ.2.2,?_,?_⟩⟩
  · change ProgramBoundedIn B x (.assign 42 (.sub (.reg outputCursorReg) (.reg assembledBaseReg)))
    exact ⟨show 42 ≤ B by omega,show outputCursorReg ≤ B by change 40 ≤ B; omega,
      show assembledBaseReg ≤ B by change 41 ≤ B; omega,show x outputCursorReg ≤ B by rw [x40]; exact hlim⟩
  · change ProgramBoundedIn B ((Program.assign 42 (.sub (.reg outputCursorReg) (.reg assembledBaseReg))).eval x)
      ExplicitDivision.TheoremOne.publishOutput
    rw [hY]
    exact hP.2.2.2

end ExplicitDivision.Counting




