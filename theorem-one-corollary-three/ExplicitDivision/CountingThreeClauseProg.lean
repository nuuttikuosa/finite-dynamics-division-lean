module

public import Mathlib
public import ExplicitDivision.CountingThreeGateLoop
public import ExplicitDivision.CountingThreeSize

/-! A complete parsed clause, including its initial false bit and its final
true bit. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length)

abbrev clauseLengthReg : ℕ := 12

def blockPayload (k : ℕ) (c : Clause) : Bits :=
  (clauseBlock k c.lits).flatMap encodeThreeClause

def blockParts (k : ℕ) (ls : List Literal) : Bits :=
  encodeThreeClause (forceBit (.neg k)) ++
    gatePayload k ls ++ encodeThreeClause (forceBit (.pos (k+ls.length)))

theorem blockPayload_parts (k : ℕ) (c : Clause) :
    blockPayload k c = blockParts k c.lits := by
  simp [blockPayload,blockParts,clauseBlock,clauseLadder_payload,List.append_assoc]

def writeOneUnit (od : LitOperand) : Program := emitLiterals (unitOperands od)

theorem writeOneUnit_correct_bounded (s : Store) (B : ℕ) (od : LitOperand)
    (hs : od.safe) (ho : outputCursorReg < s outputCursorReg)
    (hcap : s outputCursorReg+(encodeThreeClause (forceBit (od.read s))).length ≤ B) :
    ThreeWrite s ((writeOneUnit od).eval s) (encodeThreeClause (forceBit (od.read s))) ∧
      ProgramBoundedIn B s (writeOneUnit od) := by
  have hw := emitLiterals_correct_bounded s B (unitOperands od) (by
    intro x hx
    have hh : x = od := by simpa [unitOperands] using hx
    exact hh ▸ hs) ho (by rwa [unitOperands_payload])
  simpa only [writeOneUnit,unitOperands_payload] using hw

def writeClauseBlock : Program :=
  .seq (readCNFNat clauseLengthReg)
    (.seq (writeOneUnit (negOperand freshReg))
      (.seq (.forN (.reg clauseLengthReg) loadAndWriteGate)
        (.seq (writeOneUnit (posOperand freshReg)) (incr freshReg))))

theorem writeClauseBlock_scanFree : ScanFree writeClauseBlock :=
  ⟨readCNFNat_scanFree _,emitLiterals_scanFree _,loadAndWriteGate_scanFree,
    emitLiterals_scanFree _,ScanFree_incr _⟩

structure ClauseProgOutput (s t : Store) (c : Clause) (tail : Bits) : Prop where
  inputCursor : t 1 = s 1+(encodeClause c).length
  fresh : t freshReg = s freshReg+c.lits.length+1
  out : t outputCursorReg = s outputCursorReg+(blockPayload (s freshReg) c).length ∧
    BitsFrom t (s outputCursorReg) (blockPayload (s freshReg) c)
  seen : ∀ i < s 0, t (s seenBaseReg+i) =
    if c.lits.any (fun l => l.var == i) then 1 else s (s seenBaseReg+i)
  data : GateScanData t tail
  frame : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ clauseLengthReg →
    r ≠ freshReg → r ≠ nextFreshReg → r ≠ outputCursorReg →
    (r < s seenBaseReg ∨ s seenBaseReg+s 0 ≤ r) →
    (r < s outputCursorReg ∨ s outputCursorReg+(blockPayload (s freshReg) c).length ≤ r) → t r = s r

theorem writeClauseBlock_correct_bounded (s : Store) (B : ℕ) (c : Clause) (tail : Bits)
    (d : GateScanData s (encodeClause c ++ tail))
    (hcount : c.lits.length+1 ≤ s 0) (hlit : ∀ l ∈ c.lits, l.var < s 0)
    (hcap : s outputCursorReg+(blockPayload (s freshReg) c).length ≤ B)
    (hF : s freshReg+c.lits.length+1 ≤ B) :
    ClauseProgOutput s (writeClauseBlock.eval s) c tail ∧ ProgramBoundedIn B s writeClauseBlock := by
  let k := s freshReg
  let n := c.lits.length
  let o := s outputCursorReg
  let b := s seenBaseReg
  let init := encodeThreeClause (forceBit (.neg k))
  let middle := gatePayload k c.lits
  let fin := encodeThreeClause (forceBit (.pos (k+n)))
  have he : blockPayload k c = init++middle++fin := blockPayload_parts k c
  have hroom : 50 < s 1 ∧ s 1 ≤ b ∧ b+s 0 ≤ o := ⟨d.inputLo,by have := d.inputHi; omega,d.outputLo⟩
  have hlim : o+init.length+middle.length+fin.length ≤ B := by
    change o+(blockPayload k c).length ≤ B at hcap
    rwa [he,List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc] at hcap
  have hB : 50 ≤ B := by omega
  have hi : s 1+(encodeNat n).length+(c.lits.flatMap encodeLiteral).length+tail.length ≤ b := by
    have hh := d.inputHi
    rw [encodeClause_split,List.length_append,List.length_append] at hh
    simpa [n,Nat.add_assoc] using hh
  have hr := readCNFNat_correct_bounded s clauseLengthReg n B (c.lits.flatMap encodeLiteral ++ tail)
    (by decide) (by decide) (by decide) (by change max 12 4 < _; omega)
    (by simpa only [encodeClause_split,List.append_assoc,n] using d.bitsAt) hcount
    (by rw [encodeNat_length] at hi; omega)
  let u := (readCNFNat clauseLengthReg).eval s
  have fu (r : ℕ) (h1 : r ≠ 1) (h12 : r ≠ clauseLengthReg) (h4 : r ≠ 4) : u r = s r :=
    hr.2.2.2.1 r h1 h12 h4
  have hu40 : u outputCursorReg = o := fu _ (by decide) (by decide) (by decide)
  have hu13 : u freshReg = k := fu _ (by decide) (by decide) (by decide)
  have hu12 : u clauseLengthReg = n := hr.2.1
  have hw0 := writeOneUnit_correct_bounded u B (negOperand freshReg)
    (by simp [negOperand,LitOperand.safe,OperandSign.safe,freshReg,outputCursorReg])
    (by rw [hu40]; change 40 < o; omega)
    (by rw [negOperand_read,hu13,hu40]; change o+init.length ≤ B; omega)
  let v := (writeOneUnit (negOperand freshReg)).eval u
  have hv40 : v outputCursorReg = o+init.length := by simpa only [negOperand_read,hu13,hu40] using hw0.1.cursor
  have fv (r : ℕ) (h40 : r ≠ outputCursorReg)
      (hr : r < o ∨ o+init.length ≤ r) : v r = u r :=
    hw0.1.frame _ h40 (by simpa only [hu40,negOperand_read,hu13] using hr)
  have fvs (r : ℕ) (h1 : r ≠ 1) (h12 : r ≠ clauseLengthReg) (h4 : r ≠ 4)
      (h40 : r ≠ outputCursorReg) (hr : r < o) : v r = s r :=
    (fv _ h40 (Or.inl hr)).trans (fu _ h1 h12 h4)
  have hv0 : v 0 = s 0 := fvs _ (by decide) (by decide) (by decide) (by decide) (by omega)
  have hv42 : v seenBaseReg = b := fvs _ (by decide) (by decide) (by decide) (by decide) (by change 42 < o; omega)
  have hv13 : v freshReg = k := fvs _ (by decide) (by decide) (by decide) (by decide) (by change 13 < o; omega)
  have hv12 : v clauseLengthReg = n :=
    (fv _ (by decide) (Or.inl (by change 12 < o; omega))).trans hu12
  have hv1 : v 1 = s 1+(encodeNat n).length := by
    have hu1 : u 1 = s 1+(encodeNat n).length := hr.1
    exact (fv _ (by decide) (Or.inl (by omega))).trans hu1
  have dv : GateScanData v (c.lits.flatMap encodeLiteral ++ tail) := by
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hv1,hv42,List.length_append]
      omega
    · rw [hv42,hv0,hv40]; omega
    · have hbits : BitsFrom u (s 1+(encodeNat n).length) (c.lits.flatMap encodeLiteral ++ tail) := by
        simpa only [hr.1] using hr.2.2.1
      rw [hv1]
      apply bitsFrom_of_eq_on (hb := hbits)
      intro i hi'
      rw [List.length_append] at hi'
      exact fv _ (by change _ ≠ 40; omega) (Or.inl (by omega))
  have hg := writeGateLoop_correct_bounded v B c.lits tail dv (by rwa [hv0])
    (by rw [hv13,hv40]; change o+init.length+middle.length ≤ B; omega)
    (by rw [hv13]; change k+n ≤ B; omega)
  let w := loopEval loadAndWriteGate n v
  have wO : w outputCursorReg = o+init.length+middle.length := by
    simpa only [hv40,hv13] using hg.1.out.1
  have wF : w freshReg = k+n := hg.1.fresh.trans (by rw [hv13])
  have fw (r : ℕ) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4)
      (h13 : r ≠ freshReg) (h14 : r ≠ nextFreshReg) (h40 : r ≠ outputCursorReg)
      (hrB : r < b ∨ b+s 0 ≤ r)
      (hrO : r < o+init.length ∨ o+init.length+middle.length ≤ r) : w r = v r :=
    hg.1.frame _ h1 h2 h3 h4 h13 h14 h40 (by simpa only [hv42,hv0] using hrB)
      (by simpa only [hv40,hv13] using hrO)
  have hw1 := hg.1.inputCursor
  have hwF := writeOneUnit_correct_bounded w B (posOperand freshReg)
    (by simp [posOperand,LitOperand.safe,OperandSign.safe,freshReg,outputCursorReg])
    (by rw [wO]; change 40 < _; omega)
    (by rw [posOperand_read,wF,wO]; exact hlim)
  let y := (writeOneUnit (posOperand freshReg)).eval w
  have fy (r : ℕ) (h40 : r ≠ outputCursorReg)
      (ho : r < o+init.length+middle.length ∨ o+init.length+middle.length+fin.length ≤ r) : y r = w r :=
    hwF.1.frame r h40 (by simpa only [wO,posOperand_read,wF] using ho)
  let t := writeReg y freshReg (y freshReg+1)
  have fT (r : ℕ) (hr : r ≠ freshReg) (h40 : r ≠ outputCursorReg)
      (ho : r < o+init.length+middle.length ∨ o+init.length+middle.length+fin.length ≤ r) : t r = w r :=
    (writeReg_diff _ _ _ _ hr).trans (fy _ h40 ho)
  have t1 : t 1 = s 1+(encodeClause c).length := by
    have hh := fT 1 (by decide) (by decide) (Or.inl (by omega))
    rw [hh]
    simpa [encodeClause_split,List.length_append,hv1,Nat.add_assoc,n] using hw1
  have t40 : t outputCursorReg = o+init.length+middle.length+fin.length :=
    (writeReg_diff _ _ _ _ (by decide)).trans (by simpa only [wO,posOperand_read,wF] using hwF.1.cursor)
  have hlen : o+(blockPayload k c).length = o+init.length+middle.length+fin.length := by
    simp only [he,List.length_append]
    omega
  have frame (r : ℕ) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4)
      (h12 : r ≠ clauseLengthReg) (h13 : r ≠ freshReg) (h14 : r ≠ nextFreshReg) (h40 : r ≠ outputCursorReg)
      (hb : r < b ∨ b+s 0 ≤ r)
      (ho : r < o ∨ o+(blockPayload k c).length ≤ r) : t r = s r := by
    rw [hlen] at ho
    exact (fT _ h13 h40 (by omega)).trans
      ((fw _ h1 h2 h3 h4 h13 h14 h40 hb (by omega)).trans
        ((fv _ h40 (by omega)).trans (fu _ h1 h12 h4)))
  have h0 : t 0 = s 0 := frame _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))
  have h42 : t seenBaseReg = b := frame _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by change 42 < b; omega))
    (Or.inl (by change 42 < o; omega))
  have hfinal : writeClauseBlock.eval s = t := by
    simp only [writeClauseBlock,eval_seq]
    change (incr freshReg).eval ((writeOneUnit (posOperand freshReg)).eval
      ((Program.forN (.reg clauseLengthReg) loadAndWriteGate).eval v)) = t
    rw [eval_forN,Expr.eval_reg,hv12]
    exact incr_eval _ _
  rw [hfinal]
  refine ⟨⟨t1,?_,⟨t40.trans hlen.symm,?_⟩,?_,?_,frame⟩,?_⟩
  · have hy : y freshReg = k+n := (fy _ (by decide) (Or.inl (by change 13 < _; omega))).trans wF
    exact (writeReg_same ..).trans (by rw [hy])
  · have bi : BitsFrom u (s outputCursorReg) [] := bitsFrom_nil _ _
    have bi' : BitsFrom v o init := by simpa only [hu40,negOperand_read,hu13] using hw0.1.bits
    have bm : BitsFrom w (o+init.length) middle := by simpa only [hv40,hv13] using hg.1.out.2
    have bf : BitsFrom y (o+init.length+middle.length) fin := by simpa only [wO,posOperand_read,wF] using hwF.1.bits
    have bi'' : BitsFrom w o init := by
      apply bitsFrom_of_eq_on (hb := bi')
      intro i hi
      have hh : 50 < o := by omega
      exact fw _ (by omega) (by omega) (by omega) (by omega)
        (by change _ ≠ 13; omega) (by change _ ≠ 14; omega) (by change _ ≠ 40; omega)
        (Or.inr (by omega)) (Or.inl (by omega))
    have bx : BitsFrom t o (init++middle) := by
      apply bitsFrom_of_eq_on (hb := bi''.append bm)
      intro i hi
      rw [List.length_append] at hi
      exact fT _ (by change _ ≠ 13; omega) (by change _ ≠ 40; omega) (Or.inl (by omega))
    have bf' : BitsFrom t (o+init.length+middle.length) fin := by
      apply bitsFrom_of_eq_on (hb := bf)
      intro i hi
      exact writeReg_diff _ _ _ _ (by change _ ≠ 13; omega)
    rw [he]
    exact bx.append (by rwa [List.length_append,← Nat.add_assoc])
  · intro j hj
    have hp : b+j < o := by omega
    have hh := hg.1.seen j (by rwa [hv0])
    rw [hv42] at hh
    exact (fT _ (by change _ ≠ 13; omega) (by change _ ≠ 40; omega) (Or.inl (by omega))).trans
      (hh.trans (by rw [fvs _ (by omega) (by change _ ≠ 12; omega) (by omega)
        (by change _ ≠ 40; omega) hp]))
  · refine ⟨by rw [t1]; omega,?_,?_,?_⟩
    · have dw : GateScanData w tail := hg.1.data
      have hh := dw.inputHi
      rw [show w seenBaseReg = v seenBaseReg from fw _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (Or.inl (by change 42 < b; omega))
        (Or.inl (by change 42 < _; omega)),hv42] at hh
      have h := fT 1 (by decide) (by decide) (Or.inl (by omega))
      rwa [h,h42]
    · rw [h42,h0,t40]; omega
    · have hh := fT 1 (by decide) (by decide) (Or.inl (by omega))
      rw [hh]
      have dw : GateScanData w tail := hg.1.data
      apply bitsFrom_of_eq_on (hb := dw.bitsAt)
      intro i hi
      have hu1 : w 1 = s 1+(encodeNat n).length+(c.lits.flatMap encodeLiteral).length :=
        hg.1.inputCursor.trans (by rw [hv1])
      exact fT _ (by rw [hu1]; change _ ≠ 13; omega)
        (by rw [hu1]; change _ ≠ 40; omega) (Or.inl (by rw [hu1]; omega))
  · have hfor : ProgramBoundedIn B v (.forN (.reg clauseLengthReg) loadAndWriteGate) :=
      ⟨show clauseLengthReg ≤ B by change 12 ≤ B; omega,by simpa only [Expr.eval_reg,hv12,IteratesBounded,n] using hg.2⟩
    have heval : (Program.forN (.reg clauseLengthReg) loadAndWriteGate).eval v = w := by
      rw [eval_forN,Expr.eval_reg,hv12]
    have hy : y freshReg = k+n := (fy _ (by decide) (Or.inl (by change 13 < _; omega))).trans wF
    refine ⟨hr.2.2.2.2,hw0.2,hfor,?_,?_⟩
    · change ProgramBoundedIn B ((Program.forN (.reg clauseLengthReg) loadAndWriteGate).eval v) _
      rw [heval]
      exact hwF.2
    · change ProgramBoundedIn B ((writeOneUnit (posOperand freshReg)).eval
        ((Program.forN (.reg clauseLengthReg) loadAndWriteGate).eval v)) _
      rw [heval]
      exact incr_bounded (i := freshReg) (τ := y) (by change 13 ≤ B; omega) hF hy

end ExplicitDivision.Counting



