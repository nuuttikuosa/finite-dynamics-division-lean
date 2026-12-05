module

public import Mathlib
public import ExplicitDivision.DivisionVerifierCore
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Relate the numeric verifier to the existing product-isomorphism checker.
There is no permutation assumption on the divisor, the target or the witness. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section33

structure TableAt (s : Store) (base count : ℕ) (T : SuccessorTable) : Prop where
  size_eq : s count = T.size
  row : ∀ i : T.State, cell s base i.val = (T.next i).val

structure ImagesAt (s : Store) (image : List ℕ) : Prop where
  length_eq : s 16 = image.length
  row : ∀ i (hi : i < image.length), cell s 12 i = image[i]

def DivisionVerifierSpec_private_flat {A X : SuccessorTable} (p : A.State × X.State) : ℕ :=
  p.1.val * X.size + p.2.val

theorem DivisionVerifierSpec_private_flat_eq {A X : SuccessorTable} (p : A.State × X.State) :
    DivisionVerifierSpec_private_flat p = (finProdFinEquiv p).val := by
  change p.1.val * X.size + p.2.val = p.2.val + X.size * p.1.val
  ac_rfl

theorem DivisionVerifierSpec_private_flat_lt {A B X : SuccessorTable} (h : A.size * X.size = B.size)
    (p : A.State × X.State) : DivisionVerifierSpec_private_flat p < B.size := by
  rw [DivisionVerifierSpec_private_flat_eq, ← h]
  exact (finProdFinEquiv p).isLt

theorem DivisionVerifierSpec_private_flat_proposed {s : Store} {A B X : SuccessorTable} {image : List ℕ}
    (hcard : A.size * X.size = B.size) (hsize : image.length = B.size)
    (hi : ImagesAt s image) (p : A.State × X.State) :
    A.proposed X image p = cell s 12 (DivisionVerifierSpec_private_flat p) := by
  have hp := DivisionVerifierSpec_private_flat_lt hcard p
  have hr : DivisionVerifierSpec_private_flat p < image.length := hsize ▸ hp
  unfold SuccessorTable.proposed
  rw [← DivisionVerifierSpec_private_flat_eq, List.getElem?_eq_getElem hr, Option.getD_some, hi.row _ hr]

theorem loadedChecks_equiv {s : Store} {A B X : SuccessorTable} {image : List ℕ}
    (ha : TableAt s 9 6 A) (hb : TableAt s 10 7 B)
    (hx : TableAt s 11 8 X) (hi : ImagesAt s image) :
    LoadedChecks s ↔ A.Checks B X image := by
  have sizes : (s 6 * s 8 = s 7 ∧ s 16 = s 7) ↔
      (A.size * X.size = B.size ∧ image.length = B.size) := by
    rw [ha.size_eq, hb.size_eq, hx.size_eq, hi.length_eq]
  constructor
  · intro h
    obtain ⟨hc, hn⟩ := sizes.mp h.1
    have readImage := DivisionVerifierSpec_private_flat_proposed hc hn hi
    have range (p : A.State × X.State) : A.proposed X image p < B.size := by
      rw [readImage, ← hb.size_eq]
      exact h.2.2.1 _ (hb.size_eq ▸ DivisionVerifierSpec_private_flat_lt hc p)
    refine ⟨hc, hn, range, ?_, ?_⟩
    · intro p q hpq
      apply finProdFinEquiv.injective
      apply Fin.ext
      rw [← DivisionVerifierSpec_private_flat_eq, ← DivisionVerifierSpec_private_flat_eq]
      apply h.2.2.2.1 _ (hb.size_eq ▸ DivisionVerifierSpec_private_flat_lt hc p) _ (hb.size_eq ▸ DivisionVerifierSpec_private_flat_lt hc q)
      simpa only [readImage] using hpq
    · intro p
      have hh := h.2.2.2.2 p.1.val
        (ha.size_eq ▸ p.1.isLt) p.2.val (hx.size_eq ▸ p.2.isLt)
      rw [ha.row p.1, hx.row p.2, hx.size_eq] at hh
      change cell s 12 (DivisionVerifierSpec_private_flat (A.next p.1, X.next p.2)) =
        cell s 10 (cell s 12 (DivisionVerifierSpec_private_flat p)) at hh
      have hnext := hb.row ⟨A.proposed X image p, range p⟩
      change cell s 10 (A.proposed X image p) = B.rows[A.proposed X image p]'(range p) at hnext
      rw [readImage (A.next p.1, X.next p.2),
        List.getElem?_eq_getElem (range p), Option.getD_some, ← hnext, readImage p]
      exact hh
  · rintro ⟨hc, hn, hrange, hinj, hcom⟩
    have readImage := DivisionVerifierSpec_private_flat_proposed hc hn hi
    let unflatten (i : ℕ) (h : i < s 7) : A.State × X.State :=
      finProdFinEquiv.symm ⟨i, by rw [hc, ← hb.size_eq]; exact h⟩
    have unflat (i : ℕ) (h : i < s 7) : DivisionVerifierSpec_private_flat (unflatten i h) = i := by
      rw [DivisionVerifierSpec_private_flat_eq]
      have h' : i < A.size * X.size := by rw [hc, ← hb.size_eq]; exact h
      change (finProdFinEquiv (finProdFinEquiv.symm ⟨i, h'⟩)).val = i
      rw [Equiv.apply_symm_apply]
    refine ⟨sizes.mpr ⟨hc, hn⟩, ?_, ?_, ?_, ?_⟩
    · intro i h
      let q : X.State := ⟨i, by change i < X.size; rwa [← hx.size_eq]⟩
      rw [show cell s 11 i = _ from hx.row q, hx.size_eq]
      exact (X.next _).isLt
    · intro i h
      have hp := hrange (unflatten i h)
      rw [readImage, unflat i h, ← hb.size_eq] at hp
      exact hp
    · intro i h₁ j h₂ he
      have hh : A.proposed X image (unflatten i h₁) =
          A.proposed X image (unflatten j h₂) := by
        rw [readImage, readImage, unflat i h₁, unflat j h₂]
        exact he
      rw [← unflat i h₁, ← unflat j h₂, hinj _ _ hh]
    · intro a ha' x hx'
      let p : A.State × X.State :=
        (⟨a, by change a < A.size; rwa [← ha.size_eq]⟩,
         ⟨x, by change x < X.size; rwa [← hx.size_eq]⟩)
      have hh := hcom p
      have hnext := hb.row ⟨A.proposed X image p, hrange p⟩
      change cell s 10 (A.proposed X image p) = B.rows[A.proposed X image p]'(hrange p) at hnext
      rw [readImage (A.next p.1, X.next p.2),
        List.getElem?_eq_getElem (hrange p), Option.getD_some, ← hnext, readImage p] at hh
      rw [show cell s 9 a = _ from ha.row p.1, show cell s 11 x = _ from hx.row p.2, hx.size_eq]
      exact hh

theorem verifyLoaded_sound {V : ℕ} {s : Store} {p : Instance} (hv : LoadedValues V s)
    (ha : TableAt s 9 6 p.A) (hb : TableAt s 10 7 p.B)
    (h : verifyLoaded.eval s acceptReg = 1) : p.language := by
  have hl := (verifyLoaded_correct_bounded hv).1.mp h
  let X : SuccessorTable :=
    ⟨List.ofFn (fun i : Fin (s 8) => cell s 11 i.val), by
      intro i
      simpa only [List.length_ofFn, List.getElem_ofFn] using
        hl.2.1 i.val (by simpa only [List.length_ofFn] using i.isLt)⟩
  let image := List.ofFn (fun i : Fin (s 16) => cell s 12 i.val)
  have hx : TableAt s 11 8 X := by
    refine ⟨by simp [X, SuccessorTable.size], ?_⟩
    intro i
    simp [X, SuccessorTable.next]
  have hi : ImagesAt s image := by
    refine ⟨by simp [image], ?_⟩
    intro i h
    simp [image]
  exact ⟨X, SuccessorTable.verify_sound
    ((SuccessorTable.verify_iff _ _ _ _).mpr ((loadedChecks_equiv ha hb hx hi).mp hl))⟩

theorem verifyLoaded_complete {V : ℕ} {s : Store} {A B X : SuccessorTable}
    {image : List ℕ} (hV : LoadedValues V s)
    (ha : TableAt s 9 6 A) (hb : TableAt s 10 7 B) (hx : TableAt s 11 8 X)
    (hi : ImagesAt s image) (h : A.verify B X image = true) :
    verifyLoaded.eval s acceptReg = 1 :=
  (verifyLoaded_correct_bounded hV).1.mpr
    ((loadedChecks_equiv ha hb hx hi).mpr ((SuccessorTable.verify_iff _ _ _ _).mp h))

theorem verifyLoaded_cost :
    ∃ c : ℕ, ∀ V s, LoadedValues V s →
      verifyLoaded.cost s ≤ c * (loadedBound V + 1) ^ c := by
  obtain ⟨c, hc⟩ := exists_cost_le_of_programBoundedIn verifyLoaded verifyLoaded_scanFree
  refine ⟨c, fun V s hs => hc (loadedBound V) s (by unfold loadedBound; omega) ?_
    (verifyLoaded_correct_bounded hs).2⟩
  intro i
  exact (hs.values i).trans (by unfold loadedBound; omega)

end ExplicitDivision.TheoremOne

