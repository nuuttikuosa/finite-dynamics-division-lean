module

public import Mathlib
public import ExplicitDivision.ActiveSiteMachine
public import ExplicitDivision.CanonicalDefault

/-! Interpret the packed slot records as a site in the mathematical
compiler. The layout is also the input layout of firstCopySlot. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3

def packedSitePairs {u g : ℕ} (v : Node u g) : List CopySlot :=
  (places g).map fun d => (d.1.val,(v.2 d).1.val,(v.2 d).2.val)

theorem packedSitePairs_admissible {u g : ℕ} (v : Node u g) :
    (∀ x ∈ packedSitePairs v, pairAdmissible v.1.val x) ↔
      (∀ j, Section3.Path (v.2 j)) ∧ (∀ j, (v.2 (v.1,j)).1 = (v.2 (v.1,j)).2) := by
  constructor
  · intro h
    have hall (j : Place g) :
        pairAdmissible v.1.val (j.1.val,(v.2 j).1.val,(v.2 j).2.val) :=
      h _ (List.mem_map.mpr ⟨j,mem_places j,rfl⟩)
    exact ⟨fun j => ⟨(hall j).1,(hall j).2.1⟩,fun j => Fin.ext ((hall (v.1,j)).2.2 rfl)⟩
  · rintro ⟨hp,hd⟩ x hx
    obtain ⟨⟨j,i⟩,_,rfl⟩ := List.mem_map.mp hx
    refine ⟨(hp (j,i)).1,(hp (j,i)).2,?_⟩
    intro h
    have he : j = v.1 := Fin.ext h
    subst j
    exact congrArg Fin.val (hd i)

theorem ActiveSiteLayout_private_literalDigits_plane {u g : ℕ} (v : Node u g) (js : List (Fin 3)) :
    literalDigits v.1.val
      (js.flatMap fun j => (List.finRange g).map fun i =>
        (j.val,(v.2 (j,i)).1.val,(v.2 (j,i)).2.val)) =
    (js.filter (· == v.1)).flatMap fun j => (List.finRange g).map fun i => (v.2 (j,i)).1.val := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hFilter : ((List.finRange g).map fun i =>
        (j.val,(v.2 (j,i)).1.val,(v.2 (j,i)).2.val)).filter (fun x => x.1 == v.1.val) =
        if j = v.1 then (List.finRange g).map (fun i =>
          (j.val,(v.2 (j,i)).1.val,(v.2 (j,i)).2.val)) else [] := by
      rw [List.filter_map]
      by_cases h : j = v.1
      · simp [h,Function.comp_def]
      · have hv : j.val ≠ v.1.val := fun he => h (Fin.ext he)
        simp [h,hv,Function.comp_def]
    simp only [List.flatMap_cons]
    change (List.filter (fun x : CopySlot => x.1 == v.1.val) (_ ++ _)).map (fun x => x.2.1) = _
    rw [List.filter_append,List.map_append,hFilter]
    change _ ++ literalDigits v.1.val _ = _
    rw [ih]
    by_cases h : j = v.1 <;> simp [h,List.map_map,Function.comp_def]

theorem packedSitePairs_literalDigits {u g : ℕ} (v : Node u g) :
    literalDigits v.1.val (packedSitePairs v) =
      List.ofFn (fun i : Fin g => (v.2 (v.1,i)).1.val) := by
  unfold packedSitePairs places
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  rw [ActiveSiteLayout_private_literalDigits_plane]
  have h : (List.finRange 3).filter (· == v.1) = [v.1] := by
    have h₀ : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by omega
    rcases h₀ with h₀ | h₀ | h₀ <;>
      simp [h₀,List.finRange_succ]
  rw [h]
  simp [List.ofFn_eq_map]

theorem packedSitePairs_digits (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    literalDigits v.1.val (packedSitePairs v) = siteOwnDigits n v :=
  packedSitePairs_literalDigits v

theorem packedSitePairs_active_iff (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    (standardAddresses n).Active v ↔
      (∀ x ∈ packedSitePairs v, pairAdmissible v.1.val x) ∧
      encodeDigits (alphabetSize n) (literalDigits v.1.val (packedSitePairs v)) < 2*n := by
  rw [packedSitePairs_admissible,packedSitePairs_digits,standardSite_active_code]
  exact and_assoc.symm

end ExplicitDivision.TheoremOne
