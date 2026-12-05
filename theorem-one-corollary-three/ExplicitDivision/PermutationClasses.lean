module

public import Mathlib
public import ExplicitDivision.PermutationBridge

/-! Isomorphism classes of finite permutations and the synchronous product. -/

@[expose] public section

namespace ExplicitDivision.FinitePermutation

def isoSetoid : Setoid FinitePermutation where
  r P Q := Nonempty (Iso P Q)
  iseqv := ⟨fun P => ⟨Iso.refl P⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev IsoClass := Quotient isoSetoid

def classOf (P : FinitePermutation) : IsoClass := Quotient.mk _ P

theorem classOf_eq_iff (P Q : FinitePermutation) :
    classOf P = classOf Q ↔ Nonempty (Iso P Q) :=
  ⟨@Quotient.exact _ isoSetoid P Q, @Quotient.sound _ isoSetoid P Q⟩

def validCycles (X : CycleSum ℕ) : Prop := X 0 = 0

/-- Every class has a unique cycle sum with positive cycle lengths. -/
noncomputable def classEquiv : IsoClass ≃ {X : CycleSum ℕ // validCycles X} where
  toFun := Quotient.lift
    (fun P => ⟨P.cycles, P.cycles_zero_coeff⟩)
    (fun _ _ ⟨e⟩ => Subtype.ext (cycles_iso e))
  invFun X := classOf (ofCycles X.1)
  left_inv C := by
    induction C using Quotient.inductionOn with
    | h P =>
      change classOf (ofCycles P.cycles) = classOf P
      exact (classOf_eq_iff _ _).mpr ((cycles_eq_iff_iso _ _).mp
        (cycles_ofCycles _ P.cycles_zero_coeff))
  right_inv X := Subtype.ext (cycles_ofCycles X.1 X.2)

@[simp] theorem classEquiv_classOf (P : FinitePermutation) :
    (classEquiv (classOf P)).val = P.cycles := rfl

noncomputable def classProduct (C D : IsoClass) : IsoClass :=
  classEquiv.symm ⟨multiplyCycles (classEquiv C).val (classEquiv D).val,
    multiplyCycles_zero_coeff (classEquiv C).2 (classEquiv D).2⟩

@[simp] theorem classEquiv_classProduct (C D : IsoClass) :
    (classEquiv (classProduct C D)).val = multiplyCycles (classEquiv C).val (classEquiv D).val := by
  simp [classProduct]

theorem classProduct_classOf (P Q : FinitePermutation) :
    classProduct (classOf P) (classOf Q) = classOf (P.prod Q) := by
  apply classEquiv.injective
  apply Subtype.ext
  simp [cycles_prod]

end ExplicitDivision.FinitePermutation
