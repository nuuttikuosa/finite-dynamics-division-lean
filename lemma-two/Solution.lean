module

public import ExplicitDivision.GeneralLemmaTwo

@[expose] public section

namespace PalomarLemmaTwo

open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.CoprimeGrid

/-- Isomorphism classes represented by a permutation X with A times X
isomorphic to B. The equation here is on actual state maps. -/
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}

variable {D : ℕ} {G : CoprimeGrid D} (I : G.Intervals)

open scoped BigOperators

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
    {C : IsoClass // classProduct (classOf A) C = classOf B} ≃ ProductQuotientClasses A B where
  toFun C := ⟨C.val, (productQuotient_iff A B C.val).mpr C.property⟩
  invFun C := ⟨C.val, (productQuotient_iff A B C.val).mp C.property⟩
  left_inv C := Subtype.ext rfl
  right_inv C := Subtype.ext rfl

/-- Parts (a), (b) and (c) of the general interval-realization lemma.
The signed target is exact, every quotient class has a unique array, and
the target state count satisfies both the identity and the upper bound. -/
theorem interval_realization (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (hc : ∃ v, 0 < I.capacity v) :
    Nonempty G.divisorPerm.State ∧ Nonempty I.targetPerm.State ∧ I.B 0 = 0 ∧
    mapCoeffs (Nat.castRingHom ℤ) I.B = I.signedTarget ∧
    (∀ x : G.Site → ℚ, multiplyCycles (G.divisorOver ℚ) (I.Y x) =
      mapCoeffs (Nat.castRingHom ℚ) I.B) ∧
    (∃ E : I.IntegralArrays ≃ ProductQuotientClasses G.divisorPerm I.targetPerm,
      (∀ x, (E x).val = classOf (ofCycles (I.realize x.val)) ∧
        mapCoeffs (Nat.castRingHom ℚ) (I.realize x.val) = I.Y (fun v => (x.val v : ℚ))) ∧
      (∀ C (X : CycleSum ℕ), X 0 = 0 → C.val = classOf (ofCycles X) →
        ∀ v, (E.symm C).val v = X (G.period (true, G.siteFace v)))) ∧
    (Nat.card I.targetPerm.State = Nat.card G.divisorPerm.State * G.marker *
      (∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e)) ∧
    Nat.card I.targetPerm.State ≤ Nat.card G.divisorPerm.State * G.marker * 2 ^ D *
      ∑ v : G.Site, G.faceLength (G.siteFace v) * I.capacity v) := by
  let F := I.arrayQuotientClassEquiv hD hf
  let Q := quotientView G.divisorPerm I.targetPerm
  obtain ⟨_, hb, hsigned, hp, hforward, hinverse, hsize⟩ := I.lemmaTwo hD hf hc
  rw [I.targetPerm_cycles hf] at hsigned hp
  refine ⟨G.divisorPerm_nonempty, hb, I.target_zero_length hf, hsigned, hp, ?_, hsize⟩
  refine ⟨F.trans Q, ?_, ?_⟩
  · intro x
    exact hforward x
  · intro C X hX hC v
    change (F.symm (Q.symm C)).val v = _
    rw [I.arrayQuotientClassEquiv_symm_apply hD hf]
    change (classEquiv C.val).val _ = _
    rw [hC, classEquiv_classOf, cycles_ofCycles _ hX]

/-- The bijection covers quotients given as arbitrary state maps, in any
universe. A product isomorphism already forces the map to be a permutation
on a finite state set. -/
theorem all_quotient_maps (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {S : Type*} (f : S → S)
    (e : G.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : G.divisorPerm.State × S,
      e (G.divisorPerm.next p.1, f p.2) = I.targetPerm.next (e p)) :
    ∃! x : I.IntegralArrays, ∃ k : S ≃ (ofCycles (I.realize x.val)).State,
      ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s) := by
  exact I.unique_array_for_quotient_map hD hf f e he

end PalomarLemmaTwo
