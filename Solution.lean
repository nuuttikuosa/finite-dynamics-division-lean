module

public import ExplicitDivision.SquareScopeAudit

@[expose] public section

namespace PalomarLemmaSix

open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.SquareGrid

/-- Isomorphism classes represented by a permutation X with A times X
isomorphic to B. The equation here is on actual state maps. -/
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

theorem productQuotient_iff (A B : FinitePermutation) (C : IsoClass) :
    (∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)) ↔
      classProduct (classOf A) C = classOf B := by
  constructor
  · rintro ⟨X, rfl, hX⟩
    rw [classProduct_classOf]
    exact (classOf_eq_iff _ _).mpr hX
  · induction C using Quotient.inductionOn with
    | h X =>
      change classProduct (classOf A) (classOf X) = classOf B → _
      rw [classProduct_classOf]
      intro h
      exact ⟨X, rfl, (classOf_eq_iff _ _).mp h⟩

noncomputable def quotientView (A B : FinitePermutation) :
    ExplicitDivision.Section3.QuotientClasses A B ≃ ProductQuotientClasses A B where
  toFun C := ⟨C.val, (productQuotient_iff A B C.val).mpr C.property⟩
  invFun C := ⟨C.val, (productQuotient_iff A B C.val).mp C.property⟩
  left_inv C := Subtype.ext rfl
  right_inv C := Subtype.ext rfl

/-- The target is nonempty and realizes the stated signed product exactly.
Sending a feasible integral array to its realization gives a bijection with
quotient isomorphism classes. Its inverse reads the full site's marked
cycle multiplicity from any cycle-sum representation of the class. -/
theorem quotient_bijection (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (hc : ∃ v, 0 < I.capacity v) :
    Nonempty I.targetPerm.State ∧
    mapCoeffs (Nat.castRingHom ℚ) I.target = multiplyCycles G.divisor (I.Y (fun _ => (0 : ℚ))) ∧
    ∃ E : I.IntegralArrays ≃ ProductQuotientClasses I.divisorPerm I.targetPerm,
      (∀ x, (E x).val = classOf (ofCycles (I.realize x.val)) ∧
        mapCoeffs (Nat.castRingHom ℚ) (I.realize x.val) = I.Y (fun v => (x.val v : ℚ))) ∧
      (∀ C (X : CycleSum ℕ), X 0 = 0 → C.val = classOf (ofCycles X) →
        ∀ v, (E.symm C).val v = X (G.period (true, siteFace v))) := by
  let F := I.arrayQuotientEquiv hD hf
  let Q := quotientView I.divisorPerm I.targetPerm
  refine ⟨I.targetPerm_nonempty hf hc, I.target_cast hf, F.trans Q, ?_, ?_⟩
  · intro x
    exact ⟨I.arrayQuotientEquiv_class hD hf x, I.realize_cast x.val x.property⟩
  · intro C X hX hC v
    change (F.symm (Q.symm C)).val v = _
    rw [I.arrayQuotientEquiv_symm_read hD hf]
    change (classEquiv C.val).val _ = _
    rw [hC, classEquiv_classOf, cycles_ofCycles _ hX]

/-- The bijection covers quotients given as arbitrary state maps, in any
universe. A product isomorphism already forces the map to be a permutation
on a finite state set. -/
theorem all_quotient_maps (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {S : Type*} (f : S → S)
    (e : I.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : I.divisorPerm.State × S,
      e (I.divisorPerm.next p.1, f p.2) = I.targetPerm.next (e p)) :
    ∃! x : I.IntegralArrays, ∃ k : S ≃ (ofCycles (I.realize x.val)).State,
      ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s) := by
  exact I.unique_array_for_quotient_map hD hf f e he

end PalomarLemmaSix
