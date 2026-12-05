module

public import Mathlib
public import ExplicitDivision.UnusedVariableScan
public import ExplicitDivision.CanonicalEnumerationBounds

/-! The three stored integers are the literal identifiers, in the order
in which the formula-to-plan compiler uses the three planes. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.SAT Section3

abbrev KeyTriple := ℕ × ℕ × ℕ

def KeyTriple.words (ks : KeyTriple) : List ℕ := [ks.1,ks.2.1,ks.2.2]

def clauseKeys (c : ThreeClause) : KeyTriple :=
  (literalKey c.l1,literalKey c.l2,literalKey c.l3)

def tautologyKeys (v : ℕ) : KeyTriple := (2*v+1,2*v,2*v+1)

instance (v : ℕ) (cs : List ThreeClause) : Decidable (variableInDecodedFormula v cs) := by
  unfold variableInDecodedFormula
  infer_instance

def paddingKeys (cs : List ThreeClause) (n : ℕ) : List KeyTriple :=
  (List.range n).filterMap fun v =>
    if variableInDecodedFormula v cs then none else some (tautologyKeys v)

theorem paddingKeys_succ (cs : List ThreeClause) (n : ℕ) :
    paddingKeys cs (n+1) = paddingKeys cs n ++
      (if variableInDecodedFormula n cs then [] else [tautologyKeys n]) := by
  simp only [paddingKeys,List.range_succ,List.filterMap_append]
  by_cases h : variableInDecodedFormula n cs <;> simp [h]

theorem paddingKeys_length_le (cs : List ThreeClause) (n : ℕ) :
    (paddingKeys cs n).length ≤ n :=
  (List.length_filterMap_le _ _).trans_eq List.length_range

def tripleKeys {n : ℕ} (x : Triple n) : KeyTriple :=
  (identifierCode (some (x 0)),identifierCode (some (x 1)),identifierCode (some (x 2)))

def regularKeyTriples (f : ValidThreeCNF) : List KeyTriple :=
  f.val.clauses.map clauseKeys ++ paddingKeys f.val.clauses f.val.numVars

theorem RegularTriplesSpec_private_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp

theorem RegularTriplesSpec_private_padded_clauseKeys (f : ValidThreeCNF) (hn : 0 < f.val.numVars)
    (c : ThreeClause) (hc : c ∈ f.val.clauses) :
    tripleKeys (pad (fallback hn) (NPCompleteFormula.clause f c hc)) = clauseKeys c := by
  cases c
  rfl

theorem RegularTriplesSpec_private_padded_tautologyKeys {n : ℕ} (hn : 0 < n) (v : Fin n) :
    tripleKeys (pad (fallback hn) (tautology v)) = tautologyKeys v := by
  simp [tripleKeys,pad,tautology,identifierCode,tautologyKeys,Bool.toNat]

theorem regularTriples_encoded (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    (regularTriples f hn).map tripleKeys = regularKeyTriples f := by
  simp only [regularTriples,regularKeyTriples,List.map_map,Function.comp_def,addUnused,List.map_append]
  congr 1
  · unfold NPCompleteFormula.formula
    simp only [List.map_map,Function.comp_def]
    have h :
        (fun c : {c // c ∈ f.val.clauses} =>
          tripleKeys (pad (fallback hn) (NPCompleteFormula.clause f c.val c.property))) =
        fun c => clauseKeys c.val := by
      funext c
      exact RegularTriplesSpec_private_padded_clauseKeys f hn c.val c.property
    rw [h]
    simp
  · unfold paddingKeys
    rw [← RegularTriplesSpec_private_finRange_val,List.filterMap_map,List.map_filterMap]
    congr 1
    funext v
    have h := variableInDecodedFormula_iff_occurs f v
    by_cases he : variableInDecodedFormula v.val f.val.clauses
    · simp [he,h.mp he]
    · have hnot : ¬occurs (NPCompleteFormula.formula f) v := mt h.mpr he
      simp [he,hnot,RegularTriplesSpec_private_padded_tautologyKeys hn v]

theorem regularKeyTriples_length_le (f : ValidThreeCNF) :
    (regularKeyTriples f).length ≤ f.encode.length := by
  have h := encodeThreeCNF_numVars_add_clauses_length_le f.val
  change f.val.numVars+f.val.clauses.length ≤ f.encode.length at h
  have hp := paddingKeys_length_le f.val.clauses f.val.numVars
  simp only [regularKeyTriples,List.length_append,List.length_map]
  omega

theorem clauseKeys_bound (f : ValidThreeCNF) (c : ThreeClause) (hc : c ∈ f.val.clauses) :
    ∀ x ∈ (clauseKeys c).words, x < 2*f.val.numVars := by
  have h (l : Literal) (hl : l ∈ c.literals) : literalKey l < 2*f.val.numVars := by
    have hv := f.property c hc l hl
    cases l <;> simp [literalKey,Literal.var,Literal.is_pos,Bool.toNat] at * <;> omega
  simp only [clauseKeys,KeyTriple.words,List.mem_cons,List.mem_nil_iff,or_false]
  rintro x (rfl | rfl | rfl)
  · exact h c.l1 (by simp [ThreeClause.literals])
  · exact h c.l2 (by simp [ThreeClause.literals])
  · exact h c.l3 (by simp [ThreeClause.literals])

end ExplicitDivision.TheoremOne
