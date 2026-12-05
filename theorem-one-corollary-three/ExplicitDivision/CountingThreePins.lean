module

public import Mathlib
public import ExplicitDivision.CountingThreeBody

/-! Emit one clause per original index. An unused index is forced false and a
used index receives a tautology. This prevents padding from changing counts. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

abbrev pinIndexReg : ℕ := 10

def pinPrefix (φ : CNF) (j : ℕ) : Bits :=
  ((List.range j).map (pinClause φ)).flatMap encodeThreeClause

theorem pinPrefix_succ (φ : CNF) (j : ℕ) :
    pinPrefix φ (j+1) = pinPrefix φ j ++ encodeThreeClause (pinClause φ j) := by
  simp [pinPrefix,List.range_succ,List.flatMap_append]

def writeOnePin : Program :=
  .ifNZ (.regInd (.add (.reg seenBaseReg) (.reg pinIndexReg)))
    (emitLiterals [posOperand pinIndexReg,negOperand pinIndexReg,posOperand pinIndexReg])
    (writeOneUnit (negOperand pinIndexReg))

def writePins : Program := forCnt pinIndexReg 0 writeOnePin

theorem writeOnePin_scanFree : ScanFree writeOnePin :=
  ⟨emitLiterals_scanFree _,emitLiterals_scanFree _⟩

theorem writePins_scanFree : ScanFree writePins := ScanFree_forCnt writeOnePin_scanFree

theorem pinClause_neg_length (φ : CNF) (j : ℕ) :
    (encodeThreeClause (pinClause φ j)).length = 3*j+6 := by
  rw [encodeThreeClause_length_eq]
  unfold pinClause
  split <;> simp [forceBit,Literal.var] <;> omega

theorem writeOnePin_correct_bounded (s : Store) (B : ℕ) (φ : CNF) (j : ℕ)
    (hj : s pinIndexReg = j) (hlo : outputCursorReg < s outputCursorReg)
    (hseen : s (s seenBaseReg+j) = if cnfHasVar φ j then 1 else 0)
    (hcap : s outputCursorReg+(encodeThreeClause (pinClause φ j)).length ≤ B)
    (haddr : s seenBaseReg+j ≤ B) (hB : 50 ≤ B) :
    ThreeWrite s (writeOnePin.eval s) (encodeThreeClause (pinClause φ j)) ∧
      ProgramBoundedIn B s writeOnePin := by
  let ds := [posOperand pinIndexReg,negOperand pinIndexReg,posOperand pinIndexReg]
  have hw (l : Literal) : (encodeThreeClause (forceBit l)).length = 3*l.var+6 := by
    simp [encodeThreeClause_length_eq,forceBit]
    omega
  have hp : operandPayload s ds = encodeThreeClause ⟨.pos j,.neg j,.pos j⟩ := by
    simp [ds,operandPayload,encodeThreeClause,hj,List.append_assoc]
  have hlen : (operandPayload s ds).length = 3*j+6 := by
    rw [hp,encodeThreeClause_length_eq]; simp [Literal.var]; omega
  have hbudget : s outputCursorReg+(3*j+6) ≤ B := by rwa [pinClause_neg_length] at hcap
  have hpos := emitLiterals_correct_bounded s B ds
    (by intro o ho; simp [ds] at ho; rcases ho with rfl | rfl | rfl <;>
      simp [posOperand,negOperand,LitOperand.safe,OperandSign.safe,pinIndexReg,outputCursorReg])
    hlo (by rwa [hlen])
  have hneg := writeOneUnit_correct_bounded s B (negOperand pinIndexReg)
    (by simp [negOperand,LitOperand.safe,OperandSign.safe,pinIndexReg,outputCursorReg])
    hlo (by rw [negOperand_read,hj,hw]; exact hbudget)
  have hc : ExprBoundedIn B s (.regInd (.add (.reg seenBaseReg) (.reg pinIndexReg))) :=
    ⟨⟨show seenBaseReg ≤ B by change 42 ≤ B; omega,show pinIndexReg ≤ B by change 10 ≤ B; omega,
      show s seenBaseReg+s pinIndexReg ≤ B by rwa [hj]⟩,show s seenBaseReg+s pinIndexReg ≤ B by rwa [hj]⟩
  refine ⟨?_,⟨hc,hpos.2,hneg.2⟩⟩
  cases h : cnfHasVar φ j
  · have hh : s (s seenBaseReg+j) = 0 := by simpa [h] using hseen
    simpa [writeOnePin,Expr.eval,hj,hh,pinClause,h] using hneg.1
  · have hh : s (s seenBaseReg+j) = 1 := by simpa [h] using hseen
    simpa [writeOnePin,Expr.eval,hj,hh,pinClause,h,ds] using (hp ▸ hpos.1)

theorem pinPrefix_suffix (φ : CNF) {j n : ℕ} (hj : j ≤ n) :
    ∃ bits, pinPrefix φ n = pinPrefix φ j ++ bits := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    subst j
    exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      exact ⟨[],by simp⟩
    · obtain ⟨bs,hb⟩ := ih (by omega)
      exact ⟨bs++encodeThreeClause (pinClause φ n),by rw [pinPrefix_succ,hb,List.append_assoc]⟩

theorem writePins_correct_bounded (s : Store) (B : ℕ) (φ : CNF)
    (hN : s 0 = countingBase φ) (hlo : 50 < s outputCursorReg)
    (hB : 50 ≤ B) (hmask : s seenBaseReg+countingBase φ ≤ B)
    (hmasksep : s seenBaseReg+countingBase φ ≤ s outputCursorReg)
    (hcap : s outputCursorReg+(pinPrefix φ (countingBase φ)).length ≤ B)
    (hbase : 50 < s seenBaseReg)
    (hseen : ∀ i < countingBase φ, s (s seenBaseReg+i) = if cnfHasVar φ i then 1 else 0)
    (hV : StoreValuesLe B s) :
    let t := writePins.eval s
    (t outputCursorReg = s outputCursorReg+(pinPrefix φ (countingBase φ)).length ∧
      BitsFrom t (s outputCursorReg) (pinPrefix φ (countingBase φ))) ∧
    (∀ r, r ≠ pinIndexReg → r ≠ outputCursorReg →
      (r < s outputCursorReg ∨ s outputCursorReg+(pinPrefix φ (countingBase φ)).length ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s writePins := by
  let N := countingBase φ
  let o := s outputCursorReg
  let endPos := o+(pinPrefix φ N).length
  have hend : endPos ≤ B := hcap
  let safe (r : ℕ) := r ≠ pinIndexReg ∧ r ≠ outputCursorReg ∧ (r < o ∨ endPos ≤ r)
  let Q : Store → Prop := fun t => ∀ r, safe r → t r = s r
  let P : ℕ → Store → Prop := fun j t =>
    t outputCursorReg = o+(pinPrefix φ j).length ∧ BitsFrom t o (pinPrefix φ j)
  have hNB : N < B := by omega
  have outer (j : ℕ) (hj : j < N) (t : Store) (hj' : t pinIndexReg = j) (hq : Q t) (hp : P j t) :
      let u := writeOnePin.eval t
      Q u ∧ u pinIndexReg = j ∧ P (j+1) u ∧ ProgramBoundedIn B t writeOnePin := by
    have hz : t seenBaseReg = s seenBaseReg := hq _ ⟨by decide,by decide,Or.inl (by change 42 < o; omega)⟩
    have hs0 : 50 < o := hlo
    have htO : t outputCursorReg = o+(pinPrefix φ j).length := hp.1
    have hlast : o+(pinPrefix φ (j+1)).length ≤ endPos := by
      obtain ⟨bs,hb⟩ := pinPrefix_suffix φ (show j+1 ≤ N by omega)
      dsimp [endPos]
      rw [hb,List.length_append]
      omega
    have hcount : t (t seenBaseReg+j) = if cnfHasVar φ j then 1 else 0 := by
      rw [hz,hq _ ⟨by change _ ≠ 10; omega,by change _ ≠ 40; omega,Or.inl (by omega)⟩,hseen j hj]
    have w := writeOnePin_correct_bounded t B φ j hj' (by rw [htO]; change 40 < _; omega) hcount
      (by rw [htO,Nat.add_assoc,← List.length_append,← pinPrefix_succ]; omega)
      (by rw [hz]; omega) hB
    let u := writeOnePin.eval t
    have hstep : t outputCursorReg+(encodeThreeClause (pinClause φ j)).length ≤ endPos := by
      rw [htO,Nat.add_assoc,← List.length_append,← pinPrefix_succ]
      exact hlast
    refine ⟨?_,?_,⟨?_,?_⟩,w.2⟩
    · intro r hr
      have hh := hr.2.2
      exact (w.1.frame _ hr.2.1 (by omega)).trans (hq _ hr)
    · exact (w.1.frame _ (by decide) (Or.inl (by change 10 < _; omega))).trans hj'
    · simpa only [htO,pinPrefix_succ,List.length_append,Nat.add_assoc] using w.1.cursor
    · have hbits : BitsFrom u o (pinPrefix φ j) := by
        apply bitsFrom_of_eq_on (hb := hp.2)
        intro i hi
        exact w.1.frame _ (by change _ ≠ 40; omega) (Or.inl (by omega))
      rw [pinPrefix_succ]
      exact hbits.append (by rw [← htO]; exact w.1.bits)
  have cs : CntStep pinIndexReg 0 writeOnePin N B Q P := by
    refine ⟨by decide,by change 10 ≤ B; omega,hNB,Nat.zero_le _,writeOnePin_scanFree,?_,?_,?_,?_,?_⟩
    · intro t j ht r hr
      rw [writeReg_diff _ _ _ _ hr.1,ht r hr]
    · intro j t x ht
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans ht.1,?_⟩
      apply bitsFrom_of_eq_on (hb := ht.2)
      intro i hi
      exact writeReg_diff _ _ _ _ (by change _ ≠ 10; omega)
    · intro t ht
      exact (ht 0 ⟨by decide,by decide,Or.inl (by omega)⟩).trans hN
    · intro j hj t hj' hq hp _
      have h := outer j hj t hj' hq hp
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro j hj t hj' hq hp _
      exact (outer j hj t hj' hq hp).2.2.2
  have hq : Q s := fun _ _ => rfl
  have hp : P 0 s := by simp [P,pinPrefix,bitsFrom_nil,o]
  have hRun := forCnt_eval cs s hq hp hV
  exact ⟨hRun.2.1,fun r h1 h2 h3 => hRun.1 r ⟨h1,h2,h3⟩,forCnt_bounded cs s hq hp hV⟩

end ExplicitDivision.Counting



