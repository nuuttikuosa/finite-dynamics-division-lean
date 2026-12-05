module

public import Mathlib
public import ExplicitDivision.FaceHeaderSpec
public import ExplicitDivision.ActiveSiteCode

/-! Match the dependent enumerations with a numeric lexicographic
enumeration. The last coordinate (the plane) changes fastest. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Compiler Section33

def lexCodes : List ℕ → List (List ℕ)
  | [] => [[]]
  | r :: rs => (List.range r).flatMap fun d => (lexCodes rs).map (List.cons d)

theorem lexCodes_length (rs : List ℕ) : (lexCodes rs).length = rs.prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [lexCodes,List.length_flatMap,List.length_map,List.prod_cons,ih]
    rw [show (List.map (fun _ : ℕ => rs.prod) (List.range r)) =
        List.replicate r rs.prod by simp]
    simp

theorem encodeFinFunctions (n : ℕ) (T : Fin n → Type)
    (E : ∀ i, Enumeration (T i)) (code : ∀ i, T i → ℕ)
    (hcode : ∀ i, ((E i).values.map (code i)) = List.range (E i).values.length) :
    ((Enumeration.finFunctions n T E).values.map fun v =>
      (List.finRange n).map fun i => code i (v i)) =
      lexCodes ((List.finRange n).map fun i => (E i).values.length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let tail := (Enumeration.finFunctions n (fun i => T i.succ) (fun i => E i.succ)).values
    let C (v : ∀ i : Fin (n+1), T i) := (List.finRange (n+1)).map fun i => code i (v i)
    let Ct (v : ∀ i : Fin n, T i.succ) := (List.finRange n).map fun i => code i.succ (v i)
    change ((E 0).values.flatMap fun x => tail.map (Fin.cons x)).map C = _
    have hc (x : T 0) (v : ∀ i : Fin n, T i.succ) : C (Fin.cons x v) = code 0 x :: Ct v := by
      simp [C,Ct,List.finRange_succ,List.map_map,Function.comp_def]
    have ht : tail.map Ct = lexCodes ((List.finRange n).map fun i => (E i.succ).values.length) :=
      ih (fun i => T i.succ) (fun i => E i.succ) (fun i => code i.succ) (fun i => hcode i.succ)
    simp only [List.map_flatMap,List.map_map,Function.comp_def,hc,List.finRange_succ,List.map_cons,lexCodes]
    rw [← hcode 0,List.flatMap_map]
    simp only [← ht,List.map_map,Function.comp_def]

def axisRadices (u g extra : ℕ) : List ℕ :=
  List.replicate (6*g) (u+extra) ++ [3+extra]

theorem CanonicalOrder_private_axisRadices_eq (u g e : ℕ) :
    (List.finRange (Dimension g)).map (fun i => arity u ((axisNumber g).symm i)+e) = axisRadices u g e := by
  apply List.ext_getElem
  · simp [axisRadices,Dimension]
  intro i hi hj
  simp only [List.getElem_map,List.getElem_finRange]
  unfold axisRadices
  by_cases h : i < 6*g
  · have hh : i < (List.replicate (6*g) (u+e)).length := by simpa
    rw [List.getElem_append_left hh]
    simp [axisNumber,arity,h]
  · have hh : (List.replicate (6*g) (u+e)).length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [List.getElem_append_right hh]
    have hi' : i < 6*g+1 := by simpa [Dimension] using hi
    have he : i = 6*g := by omega
    simp [axisNumber,arity,he]

theorem CanonicalOrder_private_optionCode_range (r : ℕ) :
    (((Enumeration.fin r).option).values.map (fun x => x.elim 0 (fun d => d.val+1))) =
      List.range ((Enumeration.fin r).option).values.length := by
  have hr : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  change ((none :: (List.finRange r).map some).map _) = _
  simp only [List.map_cons,List.map_map,Function.comp_def,Option.elim,Enumeration.option,
    Enumeration.fin,List.length_cons,List.length_map,List.length_finRange]
  conv_rhs => rw [List.range_succ_eq_map,← hr,List.map_map]
  rfl

theorem rawFaceEnumeration_numericOrder (u g : ℕ) :
    (rawFaceEnumeration u g).values.map faceCode = lexCodes (axisRadices u g 1) := by
  let T (j : Fin (Dimension g)) := Option (Fin (arity u ((axisNumber g).symm j)))
  let E (j : Fin (Dimension g)) := (Enumeration.fin (arity u ((axisNumber g).symm j))).option
  let C (j : Fin (Dimension g)) (x : T j) := x.elim 0 (fun d => d.val+1)
  have h := encodeFinFunctions (Dimension g) T E C (fun j => CanonicalOrder_private_optionCode_range _)
  have he : ((List.finRange (Dimension g)).map fun j => (E j).values.length) = axisRadices u g 1 := by
    simpa [E,Enumeration.option,Enumeration.fin] using CanonicalOrder_private_axisRadices_eq u g 1
  let equiv := (Equiv.piCongrLeft' (fun i : Axis g => Option (Fin (arity u i))) (axisNumber g)).symm
  change (((Enumeration.finFunctions (Dimension g) T E).values.map equiv).map faceCode) = _
  rw [List.map_map,← he,← h]
  apply List.map_congr_left
  intro v hv
  change faceCode (equiv v) = _
  simp only [faceCode,axisEnumeration,Enumeration.transport,Enumeration.fin,List.map_map]
  apply List.map_congr_left
  intro j hj
  have hval := congrFun (equiv.symm_apply_apply v) j
  change equiv v ((axisNumber g).symm j) = v j at hval
  change (equiv v ((axisNumber g).symm j)).elim 0 (fun d => d.val+1) = C j (v j)
  rw [hval]

def siteCode {u g : ℕ} (v : Node u g) : List ℕ :=
  (axisEnumeration g).values.map fun j => (get v j).val

theorem nodeEnumeration_numericOrder (u g : ℕ) :
    (nodeEnumeration u g).values.map siteCode = lexCodes (axisRadices u g 0) := by
  let T (j : Fin (Dimension g)) := Fin (arity u ((axisNumber g).symm j))
  let E (j : Fin (Dimension g)) := Enumeration.fin (arity u ((axisNumber g).symm j))
  let C (j : Fin (Dimension g)) (x : T j) := x.val
  have hc (j : Fin (Dimension g)) : ((E j).values.map (C j)) = List.range (E j).values.length := by
    change (List.finRange (arity u ((axisNumber g).symm j))).map Fin.val = _
    rw [show (E j).values.length = arity u ((axisNumber g).symm j) by
      simp [E,Enumeration.fin]]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have h := encodeFinFunctions (Dimension g) T E C hc
  have he : ((List.finRange (Dimension g)).map fun j => (E j).values.length) = axisRadices u g 0 := by
    simpa [E,Enumeration.fin] using CanonicalOrder_private_axisRadices_eq u g 0
  let equiv := (Equiv.piCongrLeft' (fun i : Axis g => Fin (arity u i)) (axisNumber g)).symm
  change (((Enumeration.finFunctions (Dimension g) T E).values.map
    (equiv.trans (nodeEquiv u g).symm)).map siteCode) = _
  rw [List.map_map,← he,← h]
  apply List.map_congr_left
  intro v hv
  change siteCode ((nodeEquiv u g).symm (equiv v)) = _
  simp only [siteCode,axisEnumeration,Enumeration.transport,Enumeration.fin,List.map_map]
  apply List.map_congr_left
  intro j hj
  change ((nodeEquiv u g) ((nodeEquiv u g).symm (equiv v)) ((axisNumber g).symm j)).val = _
  rw [Equiv.apply_symm_apply]
  have hval := congrFun (equiv.symm_apply_apply v) j
  change equiv v ((axisNumber g).symm j) = v j at hval
  rw [hval]

end ExplicitDivision.TheoremOne
