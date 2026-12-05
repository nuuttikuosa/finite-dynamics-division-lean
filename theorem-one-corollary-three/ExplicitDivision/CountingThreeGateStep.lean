module

public import Mathlib
public import ExplicitDivision.CountingThreeRead

/-! Read one source literal, mark its index as used, and append its three
definitional gate clauses. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

abbrev freshReg : ℕ := 13
abbrev nextFreshReg : ℕ := 14
abbrev seenBaseReg : ℕ := 42

def readOperand : LitOperand := ⟨.fromReg 2 false,3⟩

def rowGate (k : ℕ) (l : Literal) : Bits :=
  (orGate3 (.pos k) l (k+1)).flatMap encodeThreeClause

def markOperand : Program := .assignInd (.add (.reg seenBaseReg) (.reg 3)) (.const 1)

def advanceFresh : Program := .assign freshReg (.reg nextFreshReg)

def loadAndWriteGate : Program :=
  .seq readCNFLiteral
    (.seq markOperand
      (.seq (.assign nextFreshReg (.add (.reg freshReg) (.const 1)))
        (.seq (emitLiterals (gateOperands (posOperand freshReg) readOperand (posOperand nextFreshReg)))
          advanceFresh)))

theorem loadAndWriteGate_scanFree : ScanFree loadAndWriteGate :=
  ⟨readCNFLiteral_scanFree,trivial,trivial,emitLiterals_scanFree _,trivial⟩

structure GateScanData (s : Store) (bits : Bits) : Prop where
  inputLo : 50 < s 1
  inputHi : s 1+bits.length ≤ s seenBaseReg
  outputLo : s seenBaseReg+s 0 ≤ s outputCursorReg
  bitsAt : BitsFrom s (s 1) bits

structure GateOutput (s t : Store) (l : Literal) (tail : Bits) : Prop where
  inputCursor : t 1 = s 1+(encodeLiteral l).length
  fresh : t freshReg = s freshReg+1
  out : t outputCursorReg = s outputCursorReg+(rowGate (s freshReg) l).length ∧
    BitsFrom t (s outputCursorReg) (rowGate (s freshReg) l)
  seen : ∀ i < s 0, t (s seenBaseReg+i) = if i = l.var then 1 else s (s seenBaseReg+i)
  data : GateScanData t tail
  frame : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ freshReg → r ≠ nextFreshReg →
    r ≠ outputCursorReg → r ≠ s seenBaseReg+l.var →
    (r < s outputCursorReg ∨ s outputCursorReg+(rowGate (s freshReg) l).length ≤ r) → t r = s r

theorem loadAndWriteGate_correct_bounded (s : Store) (B : ℕ) (l : Literal) (tail : Bits)
    (d : GateScanData s (encodeLiteral l ++ tail))
    (hl : l.var < s 0) (hcap : s outputCursorReg+(rowGate (s freshReg) l).length ≤ B)
    (hR : s freshReg+1 ≤ B) :
    GateOutput s (loadAndWriteGate.eval s) l tail ∧ ProgramBoundedIn B s loadAndWriteGate := by
  let k := s freshReg
  let o := s outputCursorReg
  let b := s seenBaseReg
  let loc := b+l.var
  have hoff : s 1+(encodeLiteral l).length+tail.length ≤ b := by
    have := d.inputHi
    simpa [b,List.length_append,Nat.add_assoc] using this
  have hroom : 50 < s 1 ∧ s 1 ≤ b ∧ b+s 0 ≤ o := ⟨d.inputLo,by omega,d.outputLo⟩
  have hB : 50 ≤ B := by change o+(rowGate k l).length ≤ B at hcap; omega
  have hloc : 50 < loc ∧ loc < o := by dsimp [loc]; omega
  let u := readCNFLiteral.eval s
  have hr := readCNFLiteral_correct_bounded s l B tail (by omega) d.bitsAt (by omega)
    (by rw [encodeCountingLiteral_length] at hoff; omega)
  have fU (r : ℕ) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) : u r = s r :=
    hr.2.2.2.2.1 r h1 h2 h3 h4
  have hu42 : u seenBaseReg = b := fU _ (by decide) (by decide) (by decide) (by decide)
  have hu3 : u 3 = l.var := hr.2.2.1
  have hu2 : u 2 = literalPolarity l := hr.2.1
  let v := writeReg u loc 1
  have hv : markOperand.eval u = v := by
    simp [markOperand,eval_assignInd,Expr.eval,hu42,hu3,v,loc]
  have fv (r : ℕ) (hr : r ≠ loc) : v r = u r := writeReg_diff _ _ _ _ hr
  let w := writeReg v nextFreshReg (k+1)
  have hw14 : w nextFreshReg = k+1 := writeReg_same ..
  have fw (r : ℕ) (h14 : r ≠ nextFreshReg) (hl : r ≠ loc) : w r = u r :=
    (writeReg_diff _ _ _ _ h14).trans (fv _ hl)
  have hw13 : w freshReg = k := (fw _ (by decide) (by change 13 ≠ loc; omega)).trans
    (fU _ (by decide) (by decide) (by decide) (by decide))
  have hw40 : w outputCursorReg = o := (fw _ (by decide) (by change 40 ≠ loc; omega)).trans
    (fU _ (by decide) (by decide) (by decide) (by decide))
  have hw1 : w 1 = u 1 := fw _ (by decide) (by omega)
  have hw3 : w 3 = l.var := (fw _ (by decide) (by omega)).trans hu3
  have hw2 : w 2 = literalPolarity l := (fw _ (by decide) (by omega)).trans hu2
  have hpol : w 2 ≤ 1 := by rw [hw2]; cases l <;> simp [literalPolarity]
  let operands := gateOperands (posOperand freshReg) readOperand (posOperand nextFreshReg)
  have hpay : operandPayload w operands = rowGate k l := by
    have hread : readOperand.read w = l := by
      cases l <;> simp [readOperand,LitOperand.read,OperandSign.read,hw2,hw3,literalPolarity,Literal.var]
    have hgate := gateOperands_payload w nextFreshReg (posOperand freshReg) readOperand
      (by intro i h; rcases h with h | h <;> cases h)
      (by intro i h; rcases h with h | h <;> cases h <;> exact hpol)
    simpa [operands,rowGate,hread,hw14,hw13] using hgate
  have safeOps : ∀ od ∈ operands, od.safe := by
    intro od hm
    simp [operands,gateOperands] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LitOperand.safe,LitOperand.neg,OperandSign.neg,OperandSign.safe,
        posOperand,readOperand,freshReg,nextFreshReg,outputCursorReg]
  have ho := emitLiterals_correct_bounded w B operands safeOps (by rw [hw40]; change 40 < o; omega)
    (by rw [hw40,hpay]; exact hcap)
  let y := (emitLiterals operands).eval w
  have fy (r : ℕ) (hr : r ≠ outputCursorReg)
      (hr' : r < o ∨ o+(rowGate k l).length ≤ r) : y r = w r :=
    ho.1.frame _ hr (by simpa only [hw40,hpay] using hr')
  let t := writeReg y freshReg (y nextFreshReg)
  have hframe (r : ℕ) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4)
      (h13 : r ≠ freshReg) (h14 : r ≠ nextFreshReg) (h40 : r ≠ outputCursorReg)
      (hloc : r ≠ loc) (hout : r < o ∨ o+(rowGate k l).length ≤ r) : t r = s r :=
    (writeReg_diff _ _ _ _ h13).trans ((fy _ h40 hout).trans ((fw _ h14 hloc).trans (fU _ h1 h2 h3 h4)))
  have ht1 : t 1 = s 1+(encodeLiteral l).length :=
    (writeReg_diff _ _ _ _ (by decide)).trans
      ((fy _ (by decide) (Or.inl (by omega))).trans (hw1.trans hr.1))
  have ht0 : t 0 = s 0 := hframe _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (Or.inl (by omega))
  have ht42 : t seenBaseReg = b := hframe _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      change 42 ≠ loc
      omega) (Or.inl (by change 42 < o; omega))
  have ht40 : t outputCursorReg = o+(rowGate k l).length :=
    (writeReg_diff _ _ _ _ (by decide)).trans (by simpa [hpay,hw40] using ho.1.cursor)
  have hats : BitsFrom t o (rowGate k l) := by
    have hi : BitsFrom y o (rowGate k l) := by simpa [hpay,hw40] using ho.1.bits
    apply bitsFrom_of_eq_on (hb := hi)
    intro i _
    exact writeReg_diff _ _ _ _ (by change o+i ≠ 13; omega)
  have hex : loadAndWriteGate.eval s = t := by
    simp only [loadAndWriteGate,eval_seq]
    rw [hv]
    have h13 : v freshReg = k := (fv _ (by change 13 ≠ loc; omega)).trans
      (fU _ (by decide) (by decide) (by decide) (by decide))
    simp [advanceFresh,eval_assign,Expr.eval,h13,t,y,w,operands,u]
  rw [hex]
  refine ⟨⟨ht1,?_,⟨ht40,hats⟩,?_,?_,hframe⟩,?_⟩
  · have hh : y nextFreshReg = k+1 := (fy _ (by decide) (Or.inl (by change 14 < o; omega))).trans hw14
    exact (writeReg_same ..).trans hh
  · intro i hi
    let r := b+i
    have hb : 50 < r ∧ r < o := by dsimp [r]; omega
    by_cases h : i = l.var
    · subst i
      rw [ite_eq_left rfl]
      change t loc = 1
      exact (writeReg_diff _ _ _ _ (by change loc ≠ 13; omega)).trans
        ((fy _ (by change loc ≠ 40; omega) (Or.inl hloc.2)).trans
          ((writeReg_diff _ _ _ _ (by change loc ≠ 14; omega)).trans (writeReg_same ..)))
    · change t r = if i = l.var then 1 else s r
      rw [ite_eq_right h]
      exact hframe _ (by omega) (by omega) (by omega) (by omega)
        (by change r ≠ 13; omega) (by change r ≠ 14; omega) (by change r ≠ 40; omega)
        (by dsimp [r,loc]; omega) (Or.inl hb.2)
  · refine ⟨by omega,?_,?_,?_⟩
    · rw [ht42,ht1]; omega
    · rw [ht42,ht40,ht0]; omega
    · rw [ht1]
      apply bitsFrom_of_eq_on (hb := (bitsFrom_append _ _ _ _ d.bitsAt).2)
      intro i hi
      have hhi : s 1+(encodeLiteral l).length+i < b := by omega
      exact hframe _ (by omega) (by omega) (by omega) (by omega)
        (by change _ ≠ 13; omega) (by change _ ≠ 14; omega) (by change _ ≠ 40; omega)
        (by dsimp [loc]; omega) (Or.inl (by omega))
  · have hm : ProgramBoundedIn B u markOperand := by
      have ha : u seenBaseReg+u 3 = loc := by rw [hu42,hu3]
      exact ⟨⟨show seenBaseReg ≤ B by change 42 ≤ B; omega,show 3 ≤ B by omega,
        show u seenBaseReg+u 3 ≤ B by rw [ha]; omega⟩,show 1 ≤ B by omega,
        show u seenBaseReg+u 3 ≤ B by rw [ha]; omega⟩
    have h13 : v freshReg = k := (fv _ (by change 13 ≠ loc; omega)).trans
      (fU _ (by decide) (by decide) (by decide) (by decide))
    refine ⟨hr.2.2.2.2.2,hm,?_,?_,?_⟩
    · rw [hv]
      exact ⟨show nextFreshReg ≤ B by change 14 ≤ B; omega,
        show freshReg ≤ B by change 13 ≤ B; omega,show 1 ≤ B by omega,
        show v freshReg+1 ≤ B by rwa [h13]⟩
    · rw [hv]
      simpa only [eval_assign,Expr.eval,h13,w,operands] using ho.2
    · exact ⟨show freshReg ≤ B by change 13 ≤ B; omega,
        show nextFreshReg ≤ B by change 14 ≤ B; omega⟩

end ExplicitDivision.Counting




