module

public import Mathlib
public import ExplicitDivision.CountingOrBlocks
public import ExplicitDivision.CountingDenseCookLevin

/-! All inputs used by the CNF and all newly allocated gate bits are retained.
Unused input indices are pinned to false. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin

def blockEnd (k : ℕ) (cs : List Clause) : ℕ :=
  k + (cs.map fun c => c.lits.length+1).sum

theorem blockEnd_le (k : ℕ) (cs : List Clause) : k ≤ blockEnd k cs := by
  simp [blockEnd]

theorem blockEnd_cons (k : ℕ) (c : Clause) (cs : List Clause) :
    blockEnd k (c::cs) = blockEnd (k+c.lits.length+1) cs := by
  simp [blockEnd,Nat.add_assoc]

def formulaBlocks (k : ℕ) : List Clause → List ThreeClause
  | [] => []
  | c::cs => clauseBlock k c.lits ++ formulaBlocks (k+c.lits.length+1) cs

def extendBlocks (a : Literal.Assignment) (k : ℕ) : List Clause → Literal.Assignment
  | [] => a
  | c::cs => extendBlocks (setBlock a k c.lits) (k+c.lits.length+1) cs

theorem extendBlocks_below (a : Literal.Assignment) (k : ℕ) (cs : List Clause) {i : ℕ} (hi : i < k) :
    extendBlocks a k cs i = a i := by
  induction cs generalizing a k with
  | nil => rfl
  | cons c cs ih =>
    rw [extendBlocks,ih _ _ (by omega),setBlock_below _ _ _ hi]

theorem formulaBlocks_bounded {k : ℕ} {cs : List Clause} (hb : ClausesVarsSat (· < k) cs) :
    ∀ c ∈ formulaBlocks k cs, ∀ l ∈ c.literals, l.var < blockEnd k cs := by
  induction cs generalizing k with
  | nil => simp [formulaBlocks]
  | cons c cs ih =>
    intro d hd l hl
    rw [formulaBlocks,List.mem_append] at hd
    rw [blockEnd_cons]
    rcases hd with hd | hd
    · exact (clauseBlock_bounded (fun l hl => hb c (by simp) l hl) d hd l hl).trans_le
        (blockEnd_le _ _)
    · exact ih (fun c' hc' l hl => (hb c' (by simp [hc']) l hl).trans (by omega)) d hd l hl

theorem extendBlocks_sat (a : Literal.Assignment) (k : ℕ) (cs : List Clause)
    (hb : ClausesVarsSat (· < k) cs)
    (hs : ∀ c ∈ cs, c.Satisfied a) : ThreeListSat (formulaBlocks k cs) (extendBlocks a k cs) := by
  induction cs generalizing k a with
  | nil => simp [ThreeListSat,formulaBlocks]
  | cons c cs ih =>
    let d := setBlock a k c.lits
    let j := k+c.lits.length+1
    rw [formulaBlocks,threeListSat_append,extendBlocks]
    have hc : ∀ l ∈ c.lits, l.var < k := hb c (by simp)
    have hcd := setBlock_sat a k c.lits hc (hs c (by simp))
    have hcs : ∀ e ∈ cs, e.Satisfied d := by
      intro e he
      obtain ⟨l,hl,htrue⟩ := hs e (by simp [he])
      have hvar := hb e (by simp [he]) l hl
      exact ⟨l,hl,(literal_eval_congr_var l (setBlock_below a k c.lits hvar)).trans htrue⟩
    refine ⟨?_,ih d j (fun e he l hl => (hb e (by simp [he]) l hl).trans (by dsimp [j]; omega)) hcs⟩
    apply (threeListSat_congr (fun e he l hl =>
      extendBlocks_below d j cs (clauseBlock_bounded hc e he l hl))).mpr
    exact hcd

theorem formulaBlocks_projects {a : Literal.Assignment} {k : ℕ} {cs : List Clause}
    (h : ThreeListSat (formulaBlocks k cs) a) : ∀ c ∈ cs, c.Satisfied a := by
  induction cs generalizing k with
  | nil => simp
  | cons d cs ih =>
    rw [formulaBlocks,threeListSat_append] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ((clauseBlock_correct _ _ _).mp h.1).2
    · exact ih h.2 c hc

theorem formulaBlocks_agree {a d : Literal.Assignment} {k : ℕ} {cs : List Clause}
    (hb : ClausesVarsSat (· < k) cs)
    (h0 : ∀ i < k, a i = d i) (ha : ThreeListSat (formulaBlocks k cs) a)
    (hd : ThreeListSat (formulaBlocks k cs) d) :
    ∀ i < blockEnd k cs, a i = d i := by
  induction cs generalizing k with
  | nil => simpa [blockEnd] using h0
  | cons c cs ih =>
    rw [formulaBlocks,threeListSat_append] at ha hd
    rw [blockEnd_cons]
    exact ih (fun e he l hl => (hb e (by simp [he]) l hl).trans (by omega))
      (clauseBlock_agree (hb c (by simp)) h0 ha.1 hd.1) ha.2 hd.2

def cnfHasVar (φ : CNF) (i : ℕ) : Bool :=
  φ.clauses.any fun c => c.lits.any fun l => l.var == i

theorem cnfHasVar_true (φ : CNF) (i : ℕ) : cnfHasVar φ i = true ↔ CNFOccurs φ i := by
  simp [cnfHasVar,CNFOccurs,List.any_eq_true]

def pinClause (φ : CNF) (i : ℕ) : ThreeClause :=
  if cnfHasVar φ i then ⟨.pos i,.neg i,.pos i⟩ else forceBit (.neg i)

def countingBase (φ : CNF) : ℕ := (encodeCNF φ).length

def pinUnused (φ : CNF) : List ThreeClause :=
  (List.range (countingBase φ)).map (pinClause φ)

theorem pinUnused_correct (φ : CNF) (a : Literal.Assignment) :
    ThreeListSat (pinUnused φ) a ↔ ∀ i < countingBase φ, ¬ CNFOccurs φ i → a i = false := by
  have hp (i : ℕ) : (pinClause φ i).Satisfied a ↔ (¬ CNFOccurs φ i → a i = false) := by
    unfold pinClause
    cases h : cnfHasVar φ i
    · have hnot : ¬ CNFOccurs φ i := by simp [← cnfHasVar_true,h]
      simp [h,hnot,Literal.eval]
    · have hyes := (cnfHasVar_true φ i).mp h
      cases ha : a i <;> simp [h,ThreeClause.Satisfied,Literal.eval,ha,hyes]
  simp only [ThreeListSat,pinUnused,List.mem_map]
  constructor
  · intro h i hi
    exact (hp i).mp (h _ ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := hc
    exact (hp i).mpr (h i (List.mem_range.mp hi))

theorem cnfVars_bounded (φ : CNF) : ClausesVarsSat (· < countingBase φ) φ.clauses := by
  intro c hc l hl
  exact (encodeCNF_scan_bounds φ c.lits (List.mem_map.mpr ⟨c,hc,rfl⟩)).2 l hl

def countingThreeFormula (φ : CNF) : ThreeCNF :=
  ⟨blockEnd (countingBase φ) φ.clauses,pinUnused φ ++ formulaBlocks (countingBase φ) φ.clauses⟩

theorem countingThreeFormula_bounded (φ : CNF) : (countingThreeFormula φ).Bounded := by
  intro c hc l hl
  change c ∈ pinUnused φ ++ formulaBlocks (countingBase φ) φ.clauses at hc
  change l.var < blockEnd (countingBase φ) φ.clauses
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hi' := List.mem_range.mp hi
    have he : l.var = i := by
      unfold pinClause at hl
      split at hl <;>
        simp only [forceBit,ThreeClause.literals,List.mem_cons,List.not_mem_nil,or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;> rfl
    exact he ▸ hi'.trans_le (blockEnd_le _ _)
  · exact formulaBlocks_bounded (cnfVars_bounded φ) c hc l hl

def countingThreeCNF (φ : CNF) : ValidThreeCNF :=
  ⟨countingThreeFormula φ,countingThreeFormula_bounded φ⟩

noncomputable def cnfToThreeModelEquiv (φ : CNF) :
    CNFModels φ ≃ SatAssignments (countingThreeCNF φ) := by
  let k := countingBase φ
  let e := blockEnd k φ.clauses
  let a' (a : CNFModels φ) := extendBlocks a.val k φ.clauses
  have he (a : CNFModels φ) : ThreeListSat (countingThreeFormula φ).clauses (a' a) := by
    apply (threeListSat_append _ _ _).mpr
    constructor
    · apply (pinUnused_correct _ _).mpr
      intro i hi hnot
      exact (extendBlocks_below a.val k φ.clauses hi).trans (a.property.2 i hnot)
    · exact extendBlocks_sat a.val k φ.clauses (cnfVars_bounded _) a.property.1
  let f : CNFModels φ → SatAssignments (countingThreeCNF φ) := fun a =>
    let b : Fin e → Bool := fun i => a' a i.val
    ⟨b,by
      change ThreeListSat (countingThreeFormula φ).clauses (extendAssignment b)
      exact (threeListSat_congr (a := a' a) (d := extendAssignment b)
        (fun c hc l hl => by
          have hv : l.var < e := countingThreeFormula_bounded φ c hc l hl
          simp [extendAssignment,b,hv])).mp (he a)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a d h
    apply cnfModels_ext
    intro i hi
    obtain ⟨c,hc,l,hl,rfl⟩ := hi
    have hb : l.var < k := cnfVars_bounded φ c hc l hl
    have H := congrFun (congrArg Subtype.val h) ⟨l.var,hb.trans_le (blockEnd_le _ _)⟩
    change a' a l.var = a' d l.var at H
    simpa [a',extendBlocks_below _ _ _ hb] using H
  · intro u
    let d : Literal.Assignment := extendAssignment u.val
    have hd : ThreeListSat (countingThreeFormula φ).clauses d := u.property
    have hdp := (threeListSat_append _ _ _).mp hd
    have hs : CNFSatisfies φ d := formulaBlocks_projects hdp.2
    let a : CNFModels φ := modelOfSat hs
    refine ⟨a,?_⟩
    apply Subtype.ext
    funext i
    have heq : ∀ j < k, a' a j = d j := by
      intro j hj
      change extendBlocks a.val k φ.clauses j = d j
      rw [extendBlocks_below a.val _ _ hj]
      change normalizeCNF φ d j = d j
      classical
      by_cases h : CNFOccurs φ j
      · exact normalizeCNF_on h
      · exact (normalizeCNF_off h).trans (((pinUnused_correct _ _).mp hdp.1) j hj h).symm
    have H := formulaBlocks_agree (cnfVars_bounded φ) heq
      (extendBlocks_sat a.val k φ.clauses (cnfVars_bounded φ) a.property.1) hdp.2 i.val i.isLt
    change a' a i.val = u.val i
    simpa [d,extendAssignment,i.isLt] using H

theorem cnfToThree_count_eq (φ : CNF) : countCNF φ = countThreeSAT (countingThreeCNF φ) :=
  Nat.card_congr (cnfToThreeModelEquiv φ)

theorem countingThreeCNF_sharpPHard_of_machine
    (machine : Nonempty (TM0ComputableInPolyTime encodeCNF ValidThreeCNF.encode countingThreeCNF)) :
    SharpPHard ValidThreeCNF.encode countThreeSAT := by
  intro α enc C h
  obtain ⟨r⟩ := sharpP_parsimonious_to_CNF enc C h
  exact ⟨r.trans ⟨countingThreeCNF,machine,cnfToThree_count_eq⟩⟩

theorem corollaryThree_of_threeCNF_machine
    (machine : Nonempty (TM0ComputableInPolyTime encodeCNF ValidThreeCNF.encode countingThreeCNF)) :
    SharpPComplete PermutationInstance.encode countPermutationQuotients :=
  corollaryThree_of_source (countingThreeCNF_sharpPHard_of_machine machine)

end ExplicitDivision.Counting


