module

public import Mathlib
public import ExplicitDivision.CountingThreeRead

/-! Polynomial sizes of the actual unary encodings. These bounds supply the
separation between the input, occurrence mask, and output buffers. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BitEncoding (encodeNat encodeNat_length encodeList)

theorem clauseLadder_length (k : ℕ) (ls : List Literal) :
    (clauseLadder k ls).length = 3*ls.length+1 := by
  induction ls generalizing k with
  | nil => simp [clauseLadder]
  | cons l ls ih => simp [clauseLadder,orGate3,ih]; omega

theorem clauseBlock_length (k : ℕ) (ls : List Literal) :
    (clauseBlock k ls).length = 3*ls.length+2 := by
  simp [clauseBlock,clauseLadder_length]

def literalCount (cs : List Clause) : ℕ := (cs.map fun c => c.lits.length).sum

theorem blockEnd_count (k : ℕ) (cs : List Clause) :
    blockEnd k cs = k+literalCount cs+cs.length := by
  induction cs generalizing k with
  | nil => simp [blockEnd,literalCount]
  | cons c cs ih => rw [blockEnd_cons,ih]; simp only [literalCount,List.map_cons,List.sum_cons,List.length_cons]; omega

theorem formulaBlocks_length (k : ℕ) (cs : List Clause) :
    (formulaBlocks k cs).length = 3*literalCount cs+2*cs.length := by
  induction cs generalizing k with
  | nil => simp [formulaBlocks,literalCount]
  | cons c cs ih =>
    simp only [formulaBlocks,List.length_append,clauseBlock_length,ih,literalCount,
      List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem cnfCounts_le_bits (φ : CNF) :
    φ.clauses.length+1+φ.clauses.length+2*literalCount φ.clauses ≤ countingBase φ := by
  have hc : ∀ c : Clause, c.lits.length+1+2*c.lits.length ≤ (encodeClause c).length := by
    intro c
    rw [encodeClause_split,List.length_append,encodeNat_length]
    have h (ls : List Literal) : 2*ls.length ≤ (ls.flatMap encodeLiteral).length := by
      induction ls with
      | nil => simp
      | cons l ls ih =>
        simp only [List.flatMap_cons,List.length_append,encodeCountingLiteral_length,List.length_cons]
        omega
    have hh := h c.lits
    omega
  have h (cs : List Clause) : cs.length+2*literalCount cs ≤ (cs.flatMap encodeClause).length := by
    induction cs with
    | nil => simp [literalCount]
    | cons c cs ih =>
      have hh := hc c
      simp only [literalCount,List.map_cons,List.sum_cons,List.length_cons,
        List.flatMap_cons,List.length_append]
      change _ ≤ _ at ih
      unfold literalCount at ih
      omega
  rw [countingBase,encodeCNF_split,List.length_append,encodeNat_length]
  have hh := h φ.clauses
  omega

theorem countingThree_numVars_le (φ : CNF) :
    (countingThreeCNF φ).val.numVars ≤ 2*countingBase φ := by
  change blockEnd (countingBase φ) φ.clauses ≤ _
  rw [blockEnd_count]
  have := cnfCounts_le_bits φ
  omega

theorem countingThree_numClauses_le (φ : CNF) :
    (countingThreeCNF φ).val.clauses.length ≤ 4*countingBase φ := by
  change (pinUnused φ ++ formulaBlocks (countingBase φ) φ.clauses).length ≤ _
  simp only [List.length_append,pinUnused,List.length_map,List.length_range,formulaBlocks_length]
  have := cnfCounts_le_bits φ
  omega

theorem encodeThreeClause_length_eq (c : ThreeClause) :
    (encodeThreeClause c).length = c.l1.var+c.l2.var+c.l3.var+6 := by
  cases c
  simp [encodeThreeClause,encodeCountingLiteral_length]
  omega

theorem encodeThreeClause_length_le {N : ℕ} (c : ThreeClause)
    (h : ∀ l ∈ c.literals, l.var < N) : (encodeThreeClause c).length ≤ 3*(N+1) := by
  rw [encodeThreeClause_length_eq]
  have h1 := h c.l1 (by simp [ThreeClause.literals])
  have h2 := h c.l2 (by simp [ThreeClause.literals])
  have h3 := h c.l3 (by simp [ThreeClause.literals])
  omega

theorem encodeCountingThreeCNF_length_le (φ : CNF) :
    (countingThreeCNF φ).encode.length ≤ 64*(countingBase φ+1)^2 := by
  let F := (countingThreeCNF φ).val
  let L := countingBase φ
  have hf : F.numVars ≤ 2*L := countingThree_numVars_le φ
  have hc : F.clauses.length ≤ 4*L := countingThree_numClauses_le φ
  have hb : ∀ c ∈ F.clauses, (encodeThreeClause c).length ≤ 3*(2*L+1) :=
    fun c hc => (encodeThreeClause_length_le c ((countingThreeCNF φ).property c hc)).trans
      (Nat.mul_le_mul_left _ (show (countingThreeCNF φ).val.numVars+1 ≤ 2*L+1 from Nat.add_le_add_right hf 1))
  have hflat (cs : List ThreeClause) (hv : ∀ c ∈ cs, (encodeThreeClause c).length ≤ 3*(2*L+1)) :
      (cs.flatMap encodeThreeClause).length ≤ cs.length*(3*(2*L+1)) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have h := ih (fun q hq => hv q (by simp [hq]))
      have hh := hv c (by simp)
      exact (Nat.add_le_add hh h).trans_eq (Nat.add_comm _ _)
  have hlen : (countingThreeCNF φ).encode.length = F.numVars+1+F.clauses.length+1+
      (F.clauses.flatMap encodeThreeClause).length := by
    simp [F,ValidThreeCNF.encode_eq,encodeThreeCNF_eq,encodeList,encodeNat_length,List.flatMap,Nat.add_assoc]
  have hquad : (F.clauses.flatMap encodeThreeClause).length ≤ 4*L*(3*(2*L+1)) :=
    (hflat F.clauses hb).trans (Nat.mul_le_mul_right _ hc)
  rw [hlen]
  calc
    _ ≤ 2*L+1+4*L+1+4*L*(3*(2*L+1)) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hf 1) hc) 1) hquad
    _ ≤ _ := by change _ ≤ 64*(L+1)^2; nlinarith

end ExplicitDivision.Counting



