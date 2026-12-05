module

public import Mathlib
public import ExplicitDivision.SiteCatalogLayout
public import ExplicitDivision.ClauseIntervalSpec
public import ExplicitDivision.RegularTriplesSpec

/-! A line's face key is obtained from its site's digits by adding one
to the fixed coordinates and writing zero at its only free coordinate. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses Compiler

theorem MarkKeyLayout_private_flatMap_twice {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_append,ih]

theorem faceCode_rawLine {u g : ℕ} (a : Axis g) (v : Node u g) :
    faceCode (rawLine a v) = ((siteCode v).map (·+1)).set (axisNumber g a).val 0 := by
  apply List.ext_getElem
  · simp [faceCode,siteCode]
  · intro j hj hk
    have hJ : j < (axisEnumeration g).values.length := by simpa [faceCode] using hj
    let b := (axisEnumeration g).values[j]
    have hb : (axisNumber g b).val = j := by
      simp [b,axisEnumeration,Enumeration.transport,Enumeration.fin]
    have hba : b = a ↔ j = (axisNumber g a).val := by
      constructor
      · rintro rfl
        exact hb.symm
      · intro h
        apply (axisNumber g).injective
        exact Fin.ext (hb.trans h)
    have hL : (faceCode (rawLine a v))[j] = ((rawLine a v) b).elim 0 (fun d => d.val+1) := by
      unfold faceCode
      rw [List.getElem_map]
      rfl
    rw [hL]
    by_cases h : j = (axisNumber g a).val
    · have he : b = a := hba.mpr h
      simp [rawLine,he,List.getElem_set,h]
    · have h' : (axisNumber g a).val ≠ j := Ne.symm h
      simp only [rawLine,if_neg (mt hba.mp h),Option.elim_some,List.getElem_set_ne h',
        List.getElem_map,siteCode,b]

theorem MarkKeyLayout_private_planeLineDigitWord {n u g : ℕ} (a : Addresses n u g)
    (hword : ∀ id i, (a.word id i).val = Section3.digitValue u (identifierCode id) i.val)
    (ids : Fin 3 → Identifier n) (p : Fin 3) :
    faceCode (rawLine none (a.onPlane ids p)) =
      ((List.finRange 3).flatMap fun j =>
        (fixedRadixDigits u (identifierCode (ids j)) g).flatMap
          (fun d => [d+1,d+1])) ++ [0] := by
  let v := a.onPlane ids p
  rw [faceCode_rawLine,siteCode_as_packedPairs]
  have hl : ((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])).length =
      6 * g := by
    have h₁ := siteCode_as_packedPairs v
    have h₂ := siteCode_length v
    rw [h₁,List.length_append] at h₂
    simpa using h₂
  have hfixed (j : Fin 3) :
      ((List.finRange g).map fun i => (a.word (ids j) i).val) =
        fixedRadixDigits u (identifierCode (ids j)) g := by
    apply List.ext_getElem
    · simp
    · intro i h₀ h₁
      have hi : i < g := by simpa using h₁
      rw [List.getElem_map,fixedRadixDigits_at _ _ _ _ hi]
      simpa using hword (ids j) (⟨i,hi⟩ : Fin g)
  change (((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2]) ++ [v.1.val]).map (·+1)).set
    (6*g) 0 = _
  simp only [List.map_append,List.map_flatMap,List.map_cons,List.map_nil]
  have hlen : ((packedSitePairs v).flatMap (fun x => [x.2.1+1,x.2.2+1])).length =
      6*g := by
    simpa only [List.map_flatMap,List.map_cons,List.map_nil,List.length_map] using
      (show (((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])).map (·+1)).length = _ by
        rw [List.length_map,hl])
  rw [← hlen,List.set_append_right _ _ (le_refl _),Nat.sub_self]
  simp only [List.set_cons_zero,List.append_cancel_right_eq]
  unfold packedSitePairs places
  simp only [List.map_flatMap,List.map_map,MarkKeyLayout_private_flatMap_twice,List.flatMap_map,Function.comp_def]
  congr 1
  funext j
  rw [← hfixed j,List.flatMap_map]
  rfl

def planeLineKey (u g : ℕ) (ids : KeyTriple) : ℕ :=
  let digits (x : ℕ) : List ℕ := (fixedRadixDigits u x g).flatMap fun d => [d+1,d+1]
  lexRank (axisRadices u g 1) (digits ids.1 ++ digits ids.2.1 ++ digits ids.2.2 ++ [0])

theorem planeLineKey_radix {n u g : ℕ} (a : Addresses n u g)
    (hword : ∀ id i, (a.word id i).val = Section3.digitValue u (identifierCode id) i.val)
    (ids : Fin 3 → Identifier n) (p : Fin 3) :
    numericFaceKey (rawLine none (a.onPlane ids p)) =
      planeLineKey u g
        (identifierCode (ids 0),identifierCode (ids 1),identifierCode (ids 2)) := by
  unfold numericFaceKey planeLineKey
  rw [MarkKeyLayout_private_planeLineDigitWord a hword]
  rw [show List.finRange 3 = [0,1,2] by rfl]
  simp [List.append_assoc]

theorem planeLineKey_canonical (n : ℕ) (ids : Fin 3 → Identifier n) (p : Fin 3) :
    numericFaceKey (rawLine none ((standardAddresses n).onPlane ids p)) =
      planeLineKey (alphabetSize n) (digitCount n)
        (identifierCode (ids 0),identifierCode (ids 1),identifierCode (ids 2)) :=
  planeLineKey_radix (standardAddresses n) (fun _ _ => rfl) ids p

theorem numericClauseMark_fromKeys {n : ℕ} (F : List (Triple n)) (c : Triple n) (hc : c ∈ F) :
    let a := standardAddresses n
    let u := alphabetSize n
    let g := digitCount n
    let bounds := clausePrimeLimits (planePrimes u g)
    numericMark (computeMark a (primeTable u g) (activeNodes a) (.clause c hc)) =
      ⟨planeLineKey u g (tripleKeys c),bounds.1,bounds.2⟩ := by
  intro a u g bounds
  let m := computeMark a (primeTable u g) (activeNodes a) (.clause c hc)
  have hl : m.limits = bounds := computeClauseMark_limits a c hc
  have hkey : numericFaceKey m.key = planeLineKey u g (tripleKeys c) :=
    planeLineKey_canonical n (some ∘ c) 0
  change NumericMark.mk (numericFaceKey m.key) m.limits.1 m.limits.2 = _
  rw [hkey,hl]

end ExplicitDivision.TheoremOne
