module

public import Mathlib
public import ExplicitDivision.DecodedClauseKeys

/-! Decide whether a listed variable occurs before generating the padding
tautologies. Only the original decoded clauses are read by this scan. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT

abbrev variableOccursInRow (v : ℕ) (c : ThreeClause) : Prop :=
  c.l1.var = v ∨ c.l2.var = v ∨ c.l3.var = v

def variableInDecodedFormula (v : ℕ) (cs : List ThreeClause) : Prop :=
  ∃ c ∈ cs, variableOccursInRow v c

def checkVariableRow : Program :=
  .ifNZ (.eq (decodedLiteralVar 0) (.reg 86)) (.assign 87 (.const 1))
    (.ifNZ (.eq (decodedLiteralVar 1) (.reg 86)) (.assign 87 (.const 1))
      (.ifNZ (.eq (decodedLiteralVar 2) (.reg 86)) (.assign 87 (.const 1)) .skip))

def scanVariable : Program := .seq (.assign 87 (.const 0)) (forCnt 88 3 checkVariableRow)

theorem checkVariableRow_scanFree : ScanFree checkVariableRow :=
  ⟨trivial,trivial,trivial,trivial⟩

theorem scanVariable_scanFree : ScanFree scanVariable :=
  ⟨trivial,ScanFree_forCnt checkVariableRow_scanFree⟩

theorem UnusedVariableScan_private_checkVariableRow_eval (s : Store) (c : ThreeClause)
    (h : ThreeClauseAt s (s 85) (s 88) c) :
    checkVariableRow.eval s =
      if variableOccursInRow (s 86) c then writeReg s 87 1 else s := by
  have hl := decodedLiteralVar_correct s 0 _ h.1
  have hm := decodedLiteralVar_correct s 1 _ h.2.1
  have hh := decodedLiteralVar_correct s 2 _ h.2.2
  unfold variableOccursInRow
  by_cases hp : c.l1.var = s 86 <;> by_cases hq : c.l2.var = s 86 <;>
    by_cases hr : c.l3.var = s 86 <;>
    simp [checkVariableRow,Expr.eval,eval_assign,hl,hm,hh,hp,hq,hr]

theorem scanVariable_correct_bounded (B : ℕ) (s : Store) (cs : List ThreeClause)
    (hS : StoreValuesLe B s) (hbase : 95 < s 85) (hcap : s 85+6*cs.length ≤ B)
    (hlen : s 3 = cs.length)
    (hdata : ∀ i (hi : i < cs.length), ThreeClauseAt s (s 85) i cs[i]) :
    let t := scanVariable.eval s
    (t 87 ≤ 1 ∧ (t 87 = 1 ↔ variableInDecodedFormula (s 86) cs) ∧
      ∀ r, r ≠ 87 → r ≠ 88 → t r = s r) ∧ ProgramBoundedIn B s scanVariable := by
  let base := s 85
  let v := s 86
  let n := cs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 87 → r ≠ 88 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 87 ≤ 1 ∧
    (t 87 = 1 ↔ ∃ (i : ℕ) (hi : i < cs.length), i < k ∧ variableOccursInRow v cs[i])
  have hB : 95 ≤ B := by omega
  have hCnt {t : Store} (ht : Q t) : t 3 = n := (ht _ (by decide) (by decide)).trans hlen
  have hbaseF {t : Store} (ht : Q t) : t 85 = s 85 := ht _ (by decide) (by decide)
  have hvarF {t : Store} (ht : Q t) : t 86 = v := ht _ (by decide) (by decide)
  have hm (t : Store) (ht : Q t) (i : ℕ) (hi : i < cs.length) (h88 : t 88 = i) :
      ThreeClauseAt t (t 85) (t 88) cs[i] := by
    rw [hbaseF ht,h88]
    have hword (r : ℕ) (h : 95 < r) : t r = s r := ht _ (by omega) (by omega)
    have hLiteral (j : ℕ) (l : Literal) (h : LiteralAt s (s 85) i j l) :
        LiteralAt t (s 85) i j l := by
      cases l <;>
        exact ⟨(hword _ (by simp only [literalPolCell,clauseCell_eq,literalStride,clauseStride]; omega)).trans h.1,
          (hword _ (by simp only [literalVarCell,clauseCell_eq,literalStride,clauseStride]; omega)).trans h.2⟩
    exact ⟨hLiteral _ _ (hdata i hi).1,hLiteral _ _ (hdata i hi).2.1,hLiteral _ _ (hdata i hi).2.2⟩
  have hloop : CntStep 88 3 checkVariableRow n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,checkVariableRow_scanFree,
      ?_,?_,fun _ => hCnt,?_,?_⟩
    · intro t x ht r hr hr'
      rw [writeReg_diff _ _ _ _ hr', ht _ hr hr']
    · intro k t x ht
      change (writeReg t 88 x) 87 ≤ 1 ∧ ((writeReg t 88 x) 87 = 1 ↔ _)
      rw [writeReg_diff _ _ _ _ (by decide : (87 : ℕ) ≠ 88)]
      exact ht
    · intro i hi t h88 ht hp _
      have he := UnusedVariableScan_private_checkVariableRow_eval t cs[i] (hm t ht i hi h88)
      rw [hvarF ht] at he
      rw [he]
      by_cases h : variableOccursInRow v cs[i]
      · rw [ite_eq_left h]
        refine ⟨fun r hr hr' => (writeReg_diff _ _ _ _ hr).trans (ht _ hr hr'),
          (writeReg_diff _ _ _ _ (by decide)).trans h88,?_⟩
        change (writeReg t 87 1) 87 ≤ 1 ∧ ((writeReg t 87 1) 87 = 1 ↔ _)
        rw [writeReg_same]
        exact ⟨le_rfl,⟨fun _ => ⟨i,hi,by omega,h⟩, fun _ => rfl⟩⟩
      · rw [ite_eq_right h]
        refine ⟨ht,h88,hp.1,?_⟩
        constructor
        · intro hx
          obtain ⟨j,hj,hlt,hd⟩ := hp.2.mp hx
          exact ⟨j,hj,by omega,hd⟩
        · rintro ⟨j,hj,hlt,hd⟩
          have hne : j ≠ i := by rintro rfl; exact h hd
          exact hp.2.mpr ⟨j,hj,by omega,hd⟩
    · intro i hi t h88 ht hp _
      have hb (j : ℕ) (hj : j ≤ 2) : ExprBoundedIn B t (decodedLiteralVar j) :=
        decodedLiteralVar_bounded B t j hB (by rw [hbaseF ht,h88]; omega)
      have h86 : 86 ≤ B := by omega
      have h87 : 87 ≤ B := by omega
      have h1 : 1 ≤ B := by omega
      exact ⟨⟨hb 0 (by decide),h86⟩,⟨h87,h1⟩,
        ⟨hb 1 (by decide),h86⟩,⟨h87,h1⟩,⟨hb 2 (by decide),h86⟩,⟨h87,h1⟩,trivial⟩
  let t := writeReg s 87 0
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (by omega)
  have htQ : Q t := fun _ h _ => writeReg_diff _ _ _ _ h
  have htP : P 0 t := by simp [P,t]
  obtain ⟨hQ,hP,_,_⟩ := forCnt_eval hloop t htQ htP htS
  have hb := forCnt_bounded hloop t htQ htP htS
  simp only [scanVariable,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨hP.1,?_,hQ⟩,⟨show 87 ≤ B by omega,show 0 ≤ B by omega⟩,hb⟩
  refine hP.2.trans ⟨?_,?_⟩
  · rintro ⟨j,hj,_,hc⟩
    exact ⟨cs[j],List.getElem_mem hj,hc⟩
  · rintro ⟨c,hc,hm⟩
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    exact ⟨j,hj,hj,hm⟩

theorem variableInDecodedFormula_iff_occurs (f : ValidThreeCNF) (v : Fin f.val.numVars) :
    variableInDecodedFormula v.val f.val.clauses ↔
      Section3.occurs (NPCompleteFormula.formula f) v := by
  have hrow (c : ThreeClause) (hc : c ∈ f.val.clauses) :
      variableOccursInRow v.val c ↔
        ∃ l ∈ NPCompleteFormula.clause f c hc, l.1 = v := by
    have he : (∃ l ∈ c.literals, l.var = v.val) ↔ variableOccursInRow v.val c := by
      simp [ThreeClause.literals]
    rw [← he]
    constructor
    · rintro ⟨l,hl,he⟩
      refine ⟨NPCompleteFormula.literal l (f.property c hc l hl),?_,Fin.ext he⟩
      exact List.mem_map.mpr ⟨⟨l,hl⟩,List.mem_attach _ _,rfl⟩
    · rintro ⟨l,hl,hv⟩
      obtain ⟨⟨p,hp⟩,_,rfl⟩ := List.mem_map.mp hl
      exact ⟨p,hp,congrArg Fin.val hv⟩
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨l,hl,hv⟩ := (hrow c hc).mp h
    exact ⟨_,List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩,l,hl,hv⟩
  · rintro ⟨ls,hls,l,hl,hv⟩
    obtain ⟨⟨c,hc⟩,_,rfl⟩ := List.mem_map.mp hls
    exact ⟨c,hc,(hrow c hc).mpr ⟨l,hl,hv⟩⟩

end ExplicitDivision.TheoremOne
