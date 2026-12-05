module

public import Mathlib
public import ExplicitDivision.SelectSiteCopySlot

/-! Identify the index returned by the numerical search with the place
selected by the combinatorial copying tree. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses

theorem CopySlotSpec_private_findAtFirst {α : Type} (p : α → Bool) (xs : List α) (i : ℕ)
    (hi : i < xs.length) (hYes : p xs[i] = true)
    (hBefore : ∀ j (hj : j < xs.length), j < i → p xs[j] = false) :
    xs.find? p = some xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have H : p x = true := hYes
      simp [List.find?_cons,H]
    | succ i =>
      have h0 : p x = false := hBefore 0 (by simp) (by omega)
      have hi' : i < xs.length := by simpa using hi
      have h1 : p xs[i] = true := hYes
      have hB (j : ℕ) (hj : j < xs.length) (h : j < i) : p xs[j] = false :=
        hBefore (j+1) (by simpa using hj) (by omega)
      simp [List.find?_cons,h0,ih i hi' h1 hB]

theorem packedCopySlot_eligible {u g : ℕ} (v : Node u g) (i : ℕ)
    (hi : i < (places g).length) :
    let hs : i < (packedSitePairs v).length := by simpa [packedSitePairs] using hi
    slotEligible v.1.val (packedSitePairs v)[i] ↔
      (places g)[i].1 ≠ v.1 ∧ 0 < position (v.2 (places g)[i]) := by
  simp [packedSitePairs,slotEligible,position,Fin.val_inj]

theorem packedCopySlot_parent {n u g : ℕ} (a : Addresses n u g)
    (v : Node u g) (l : Lit n) (hv : a.InCopy v l) (hr : v ≠ a.root v.1 l)
    (i : ℕ) (h : IsFirstCopySlot (packedSitePairs v) v.1.val i) :
    ∃ hj : i < (places g).length, (places g)[i] = (a.parent v l hv hr).coordinate.1 := by
  have hp := a.parent_selects_first v l hv hr
  let pred := fun d : Place g => decide (d.1 ≠ v.1 ∧ 0 < position (v.2 d))
  change (places g).find? pred = _ at hp
  rcases h with ⟨_,hNo⟩|⟨hi,hYes,hBefore⟩
  · have hNone : (places g).find? pred = none := by
      rw [List.find?_eq_none]
      intro d hd
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
      have hc : j < (packedSitePairs v).length := by simpa [packedSitePairs] using hj
      have hh := hNo j hc
      simpa [pred] using fun hy => hh ((packedCopySlot_eligible v j hj).mpr hy)
    rw [hp] at hNone
    cases hNone
  · have hi' : i < (places g).length := by simpa [packedSitePairs] using hi
    refine ⟨hi',?_⟩
    have H := CopySlotSpec_private_findAtFirst pred (places g) i hi' (by
      simpa [pred] using (packedCopySlot_eligible v i hi').mp hYes) (by
      intro j hj hjlt
      have hJ : j < (packedSitePairs v).length := by simpa [packedSitePairs] using hj
      simpa [pred] using fun hy => hBefore j hJ hjlt ((packedCopySlot_eligible v j hj).mpr hy))
    rw [hp] at H
    exact (Option.some.inj H).symm

end ExplicitDivision.TheoremOne
