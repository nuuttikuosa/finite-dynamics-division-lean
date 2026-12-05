module

public import ExplicitDivision.CountingCorollaryThreeComplete

@[expose] public section

namespace PalomarDivisionCompleteness
open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.Section33 ExplicitDivision.TheoremOne ExplicitDivision.Counting
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}
noncomputable def countQuotients (p : PermutationInstance) : ℕ :=
  Nat.card (ProductQuotientClasses p.divisor p.target)

theorem normalizedArrayQuotientEquiv_from_general {n : ℕ}
    (F : List (ExplicitDivision.Section3.Triple n)) :
    ExplicitDivision.Section3.normalizedArrayQuotientEquiv F =
      (ExplicitDivision.Section3.standardIntervals F).asCoprime.arrayQuotientClassEquiv
        (by have := ExplicitDivision.Section3.standard_dimension n; omega)
        ⟨(ExplicitDivision.Section3.standardAddresses n).halfArray,
          ExplicitDivision.Section3.standard_half_feasible F⟩ := rfl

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

theorem count_eq (p : PermutationInstance) : countQuotients p = countPermutationQuotients p :=
  Nat.card_congr (quotientView p.divisor p.target).symm

theorem theorem_one : NPComplete.CookLevin.NPComplete Instance.encode Instance.language :=
  explicitDivision_NPComplete

theorem corollary_three : SharpPComplete PermutationInstance.encode countQuotients := by
  have h : countQuotients = countPermutationQuotients := funext count_eq
  rw [h]
  exact countPermutationQuotients_sharpPComplete

theorem restricted_reduction {α : Type} (enc : α → List Bool) (C : α → ℕ)
    (h : InSharpP enc C) :
    ∃ r : ParsimoniousReduction enc PermutationInstance.encode C countQuotients,
      ∀ x, let p := r.map x
        CycleRestrictions p.divisor.cycles p.target.cycles ∧
          Nonempty (ProductQuotientClasses p.divisor (sumPermutation p.target p.target)) := by
  have heq : countQuotients = countPermutationQuotients := funext count_eq
  have H := countingDivision_restricted_reduction enc C h
  rw [← heq] at H
  obtain ⟨r, hr⟩ := H
  refine ⟨r, fun x => ⟨(hr x).1, ?_⟩⟩
  obtain ⟨q⟩ := (hr x).2
  exact ⟨quotientView _ _ q⟩
end PalomarDivisionCompleteness
