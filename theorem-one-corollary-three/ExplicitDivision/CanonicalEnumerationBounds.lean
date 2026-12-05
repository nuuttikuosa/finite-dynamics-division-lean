module

public import Mathlib
public import ExplicitDivision.ResolveFaceBounds
public import ExplicitDivision.TheoremOneMachineLink

/-! Polynomial sizes of the arenas that an exhaustive enumeration needs. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler NPComplete.SAT NPComplete.BitEncoding

theorem regularTriples_length_le (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    (regularTriples f hn).length ≤ f.encode.length := by
  have h := List.length_filterMap_le (l := List.finRange f.val.numVars)
    (f := fun v => if occurs (NPCompleteFormula.formula f) v then none else
      some (tautology v))
  simp only [List.length_finRange] at h
  have hf : (NPCompleteFormula.formula f).length = f.val.clauses.length := by
    simp [NPCompleteFormula.formula]
  have he := encodeThreeCNF_numVars_add_clauses_length_le f.val
  change f.val.numVars+f.val.clauses.length ≤ f.encode.length at he
  simp only [regularTriples,List.length_map,addUnused,List.length_append,hf]
  omega

theorem CanonicalEnumerationBounds_private_allNodes_length_le (n : ℕ) :
    (nodeEnumeration (alphabetSize n) (digitCount n)).values.length ≤ scale n^14 := by
  classical
  let a := standardAddresses n
  have h := ((nodeEnumeration (alphabetSize n) (digitCount n)).transport a.site).length_univ
  simp only [Enumeration.transport,List.length_map] at h
  exact h.trans_le (card_sites_le n)

theorem canonicalNumericMarks_length_le {n : ℕ} (F : List (Triple n)) :
    (canonicalNumericMarks F).length ≤ (scale n^14)*(2*n)+9*n+F.length := by
  let a := standardAddresses n
  let vs := activeNodes a
  have hvs : vs.length ≤ scale n^14 :=
    (List.length_filter_le _ _).trans (CanonicalEnumerationBounds_private_allNodes_length_le n)
  let L := ((Enumeration.fin n).product Enumeration.bool).values
  have hL : L.length = 2*n := by
    simp [L,Enumeration.fin,Enumeration.bool,Enumeration.product,List.product,Nat.mul_comm]
  have hpair (v : Node (alphabetSize n) (digitCount n)) :
      (L.filterMap fun l => if hc : a.InCopy v l then
        if hr : v ≠ a.root v.1 l then some (Addresses.Instruction.copy v l hc hr : a.Instruction F)
        else none else none).length ≤ 2*n :=
    (List.length_filterMap_le _ L).trans_eq hL
  have hc : (vs.flatMap fun v => L.filterMap fun l => if hc : a.InCopy v l then
        if hr : v ≠ a.root v.1 l then some (Addresses.Instruction.copy v l hc hr : a.Instruction F)
        else none else none).length ≤ vs.length*(2*n) := by
    clear hvs
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm (vs.length*(2*n)) (2*n)]
      exact Nat.add_le_add (hpair v) ih
  let sign (v : Fin n) (j : Fin 3) : List (a.Instruction F) :=
    (List.finRange 3).filterMap fun k => if h : j ≠ k then some (.sign v j k h) else none
  have hs (v : Fin n) : ((List.finRange 3).flatMap (sign v)).length ≤ 9 := by
    have h (j : Fin 3) : (sign v j).length ≤ 3 := by
      simpa only [List.length_finRange] using
        (List.length_filterMap_le (l := List.finRange 3)
          (f := fun k => if h : j ≠ k then some (Addresses.Instruction.sign v j k h : a.Instruction F)
            else none))
    rw [List.finRange_succ,List.finRange_succ,List.finRange_succ]
    simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.length_append]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    change (sign v 0).length+((sign v 1).length+((sign v 2).length+0)) ≤ 9
    omega
  have ht : ∀ (ws : List (Fin n)),
      (ws.flatMap fun v => (List.finRange 3).flatMap (sign v)).length ≤ 9*ws.length := by
    intro ws
    induction ws with
    | nil => simp
    | cons v ws ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have hh := hs v
      omega
  have hsign := ht (List.finRange n)
  simp only [List.length_finRange] at hsign
  simp only [canonicalNumericMarks,Compiler.marks,List.length_map,instructions,List.length_append,List.length_attach]
  exact Nat.add_le_add_right
    (Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ hvs)) hsign) _

def geometryScale (L : ℕ) : ℕ := (2*L+4)^4

theorem exhaustiveGeometryBounds_bits (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let n := f.val.numVars
    let L := f.encode.length
    let R := geometryScale L
    (canonicalFaceRows (regularTriples f hn)).length ≤ R^14 ∧
      (nodeEnumeration (alphabetSize n) (digitCount n)).values.length ≤ R^14 ∧
      (canonicalNumericMarks (regularTriples f hn)).length ≤ R^14*(2*L)+10*L ∧
      Dimension (digitCount n) ≤ 7*(2*L+4) := by
  let n := f.val.numVars
  let L := f.encode.length
  let R := geometryScale L
  have hnL : n ≤ L :=
    (Nat.le_add_right n f.val.clauses.length).trans (encodeThreeCNF_numVars_add_clauses_length_le f.val)
  have hscale : scale n ≤ R := by
    unfold scale identifierCount R geometryScale
    apply Nat.pow_le_pow_left
    omega
  have h14 : scale n^14 ≤ R^14 := Nat.pow_le_pow_left hscale _
  have hcl := regularTriples_length_le f hn
  change (regularTriples f hn).length ≤ L at hcl
  have hmark : (canonicalNumericMarks (regularTriples f hn)).length ≤
      R^14*(2*L)+10*L := by
    apply (canonicalNumericMarks_length_le _).trans
    calc
      _ ≤ R^14*(2*L)+9*L+L := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul h14 (Nat.mul_le_mul_left 2 hnL))
          (Nat.mul_le_mul_left 9 hnL)) hcl
      _ = _ := by omega
  have hu : alphabetSize n ≤ 2*n+4 := by
    apply alphabetSize_min
    · omega
    · calc
        identifierCount n ≤ 2*n+4 := by simp [identifierCount]
        _ = (2*n+4)^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hd := digitCount_le_alphabetSize n
  refine ⟨(canonicalFaceRows_length_le _).trans h14,(CanonicalEnumerationBounds_private_allNodes_length_le n).trans h14,hmark,?_⟩
  change 6*digitCount n+1 ≤ 7*(2*L+4)
  omega

end ExplicitDivision.TheoremOne
