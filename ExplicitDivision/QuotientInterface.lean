module

public import ExplicitDivision.PermutationClasses

@[expose] public section

namespace ExplicitDivision.Section3

open FinitePermutation

noncomputable section

abbrev QuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // classProduct (classOf A) C = classOf B}

theorem classEquation_iff (A B : CycleSum ℕ) (hA : A 0 = 0) (hB : B 0 = 0) (C : IsoClass) :
    classProduct (classOf (ofCycles A)) C = classOf (ofCycles B) ↔
      multiplyCycles A (classEquiv C).val = B := by
  constructor
  · intro h
    simpa [cycles_ofCycles _ hA, cycles_ofCycles _ hB] using
      congrArg (fun D => (classEquiv D).val) h
  · intro h
    apply classEquiv.injective
    apply Subtype.ext
    simpa [cycles_ofCycles _ hA, cycles_ofCycles _ hB] using h

theorem finite_map_bijective_of_product {A B : FinitePermutation} (hA : Nonempty A.State)
    {S : Type*} [Finite S] (f : S → S) (e : A.State × S ≃ B.State)
    (he : ∀ p : A.State × S, e (A.next p.1, f p.2) = B.next (e p)) :
    Function.Bijective f := by
  obtain ⟨a⟩ := hA
  have hinj : Function.Injective f := by
    intro s t h
    have hh : e (A.next a, f s) = e (A.next a, f t) := by rw [h]
    rw [he (a, s), he (a, t)] at hh
    exact congrArg Prod.snd (e.injective (B.next.injective hh))
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

end
end ExplicitDivision.Section3
