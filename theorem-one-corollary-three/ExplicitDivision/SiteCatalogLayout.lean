module

public import Mathlib
public import ExplicitDivision.ActiveSiteLayout
public import ExplicitDivision.CanonicalDecode

/-! Relate the contiguous site digits to the packed pairs used by the
local copying-tree search and by the active-site test. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Compiler

theorem SiteCatalogLayout_private_consecutiveBlocks (m k : ℕ) :
    (List.range m).flatMap (fun j => (List.range k).map fun i => j*k+i) =
      List.range (m*k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul]
    calc
      _ = List.range' 0 (m*k) ++ List.range' (m*k) k := by
        rw [← List.range_eq_range',List.range'_eq_map_range]
      _ = _ := by
        simpa [List.range_eq_range'] using (List.range'_append_1 (s := 0) (m := m*k) (n := k))

theorem SiteCatalogLayout_private_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp

theorem placeIndices_eq_range (g : ℕ) :
    (places g).map (fun d => d.1.val*g+d.2.val) = List.range (3*g) := by
  simp only [places,List.map_flatMap,List.map_map,Function.comp_def]
  have h (j : Fin 3) : (List.finRange g).map (fun i => j.val*g+i.val) =
      (List.range g).map (fun i => j.val*g+i) := by
    rw [← SiteCatalogLayout_private_val_finRange,List.map_map]
    rfl
  simp only [h,← SiteCatalogLayout_private_val_finRange 3,List.flatMap_map,Function.comp_def]
  exact SiteCatalogLayout_private_consecutiveBlocks 3 g

theorem places_length (g : ℕ) : (places g).length = 3*g := by
  have h := congrArg List.length (placeIndices_eq_range g)
  simpa only [List.length_map,List.length_range] using h

def slotAxisEnumeration (g : ℕ) : List (Axis g) :=
  (places g).flatMap (fun d => [some (d,false),some (d,true)]) ++ [none]

theorem SiteCatalogLayout_private_slotAxis_number {g : ℕ} (d : Place g) (b : Bool) :
    (axisNumber g (some (d,b))).val = 2*(d.1.val*g+d.2.val)+b.toNat := by
  rcases d with ⟨j,i⟩
  cases b <;> simp [axisNumber,addressAxes,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  · rfl
  · change (i.val+g*j.val)*2+1 = 1+(i.val+g*j.val)*2
    omega

theorem slotAxisEnumeration_eq (g : ℕ) :
    slotAxisEnumeration g = (axisEnumeration g).values := by
  let code (a : Axis g) := (axisNumber g a).val
  have h₀ : (slotAxisEnumeration g).map code = List.range (Dimension g) := by
    simp only [slotAxisEnumeration,List.map_append,List.map_flatMap,List.map_cons,List.map_nil,
      code,SiteCatalogLayout_private_slotAxis_number]
    have h : ((places g).flatMap fun d =>
        [2*(d.1.val*g+d.2.val)+false.toNat,2*(d.1.val*g+d.2.val)+true.toNat]) =
          (List.range (3*g)).flatMap fun j => (List.range 2).map (fun i => j*2+i) := by
      rw [← placeIndices_eq_range,List.flatMap_map]
      congr 1
      funext d
      simp [show List.range 2 = [0,1] by rfl,Nat.mul_comm]
    rw [h,SiteCatalogLayout_private_consecutiveBlocks]
    change List.range (3*g*2) ++ [6*g] = List.range (6*g+1)
    rw [show 3*g*2 = 6*g by omega,← List.range_succ]
  have h₁ : (axisEnumeration g).values.map code = List.range (Dimension g) := by
    simpa [axisEnumeration,Enumeration.transport,Enumeration.fin,List.map_map,code,Function.comp_def]
      using SiteCatalogLayout_private_val_finRange (Dimension g)
  have hi : Function.Injective code := by
    intro a b h
    exact (axisNumber g).injective (Fin.ext h)
  have h := h₀.trans h₁.symm
  apply List.ext_getElem
  · simpa only [List.length_map] using congrArg List.length h
  · intro i hi₀ hi₁
    apply hi
    have hh := congrArg (fun xs : List ℕ => xs[i]?) h
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi₀,List.getElem?_eq_getElem hi₁,
      Option.map_some,Option.some.injEq] using hh

theorem siteCode_as_packedPairs {u g : ℕ} (v : Node u g) :
    siteCode v = (packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2]) ++ [v.1.val] := by
  unfold siteCode
  rw [← slotAxisEnumeration_eq]
  simp only [slotAxisEnumeration,packedSitePairs,List.map_append,List.map_flatMap,List.flatMap_map,
    Function.comp_def,List.map_cons,List.map_nil]
  rfl

theorem packedSitePairs_length {u g : ℕ} (v : Node u g) :
    (packedSitePairs v).length = 3*g := by
  rw [packedSitePairs,List.length_map,places_length]

theorem packedSitePairs_owner {u g : ℕ} (v : Node u g) (hg : 0 < g)
    (i : ℕ) (hi : i < (packedSitePairs v).length) :
    (packedSitePairs v)[i].1 = i/g := by
  have hp : i < (places g).length := by simpa [packedSitePairs] using hi
  let d := (places g)[i]
  have h : d.1.val*g+d.2.val = i := by
    have hh := congrArg (fun xs : List ℕ => xs[i]?) (placeIndices_eq_range g)
    have hi' : i < (List.range (3*g)).length := by simpa [places_length] using hp
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hi',
      Option.map_some,Option.some.injEq,List.getElem_range,d] using hh
  have hh : i/g = d.1.val := by
    rw [← h,Nat.add_comm,Nat.add_mul_div_right _ _ hg,Nat.div_eq_of_lt d.2.isLt,Nat.zero_add]
  simpa only [packedSitePairs,List.getElem_map,d] using hh.symm

theorem SiteCatalogLayout_private_pairVector_length (xs : List CopySlot) (p : ℕ) :
    ((xs.flatMap (fun x => [x.2.1,x.2.2]))++[p]).length = 2*xs.length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem SiteCatalogLayout_private_pairVector_get {xs : List CopySlot} (p i : ℕ) (hi : i < xs.length) :
    let ys := (xs.flatMap (fun x => [x.2.1,x.2.2]))++[p]
    ys[2*i]'(by rw [SiteCatalogLayout_private_pairVector_length]; omega) = xs[i].2.1 ∧
      ys[2*i+1]'(by rw [SiteCatalogLayout_private_pairVector_length]; omega) = xs[i].2.2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.getElem_cons_succ,Nat.mul_succ,
        Nat.add_assoc] at *
      exact h

theorem siteCode_length {u g : ℕ} (v : Node u g) : (siteCode v).length = 6*g+1 := by
  rw [siteCode_as_packedPairs,SiteCatalogLayout_private_pairVector_length,packedSitePairs_length]
  omega

theorem siteCode_plane {u g : ℕ} (v : Node u g) :
    (siteCode v)[6*g]'(by rw [siteCode_length]; omega) = v.1.val := by
  have h := siteCode_as_packedPairs v
  rw [List.getElem_of_eq h]
  have hl : ((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])).length = 6*g := by
    have hlen := SiteCatalogLayout_private_pairVector_length (packedSitePairs v) v.1.val
    simp only [List.length_append,List.length_cons,List.length_nil,packedSitePairs_length] at hlen
    omega
  have he : ((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])).length ≤ 6*g := hl.le
  simpa only [List.getElem_append_right he,hl,Nat.sub_self,List.getElem_cons_zero]

theorem packedSitePairs_coordinates {u g : ℕ} (v : Node u g)
    (i : ℕ) (hi : i < (packedSitePairs v).length) :
    (siteCode v)[2*i]'(by rw [siteCode_length]; rw [packedSitePairs_length] at hi; omega) =
        (packedSitePairs v)[i].2.1 ∧
      (siteCode v)[2*i+1]'(by rw [siteCode_length]; rw [packedSitePairs_length] at hi; omega) =
        (packedSitePairs v)[i].2.2 := by
  have h := SiteCatalogLayout_private_pairVector_get v.1.val i hi
  have he := siteCode_as_packedPairs v
  constructor
  · rw [List.getElem_of_eq he]
    exact h.1
  · rw [List.getElem_of_eq he]
    exact h.2

end ExplicitDivision.TheoremOne
