module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Fintype.Option

/-!
# The general interval realization lemma for permutation division

The axis lengths are pairwise coprime. Each axis has a finite nonempty
set of divisor labels greater than one. The guard is coprime to all axes.
An unspecified coordinate is 1. In a face sum, a free coordinate supplies
the site label as its weight, and a mismatch at a specified coordinate
gives weight zero. Each face contributes two slacks to the cycle sum Y.
The signed target is computed at the zero array, with its integer
coefficients read back as naturals. The theorem proves this is exact.
-/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

abbrev CycleSum (R : Type*) [Zero R] := ℕ →₀ R

noncomputable def fromCycles {I R : Type*} [AddCommMonoid R]
    (s : Finset I) (len : I → ℕ) (coef : I → R) : CycleSum R :=
  ∑ i ∈ s, Finsupp.single (len i) (coef i)

noncomputable def mapCoeffs {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (X : CycleSum R) : CycleSum S :=
  Finsupp.mapRange f f.map_zero X

noncomputable def multiplyCycles {R : Type*} [Semiring R] (A X : CycleSum R) :
    CycleSum R :=
  fromCycles (A.support ×ˢ X.support) (fun t => t.1.lcm t.2)
    (fun t => (t.1.gcd t.2 : R) * A t.1 * X t.2)

structure FinitePermutation where
  State : Type
  [finiteState : Finite State]
  next : Equiv.Perm State

attribute [instance] FinitePermutation.finiteState

namespace FinitePermutation

structure Iso (P Q : FinitePermutation) where
  equiv : P.State ≃ Q.State
  commute : ∀ a, equiv (P.next a) = Q.next (equiv a)

def Iso.refl (P : FinitePermutation) : Iso P P := ⟨Equiv.refl _, fun _ => rfl⟩

def Iso.symm {P Q : FinitePermutation} (e : Iso P Q) : Iso Q P where
  equiv := e.equiv.symm
  commute y := by simpa using congrArg e.equiv.symm (e.commute (e.equiv.symm y)).symm

def Iso.trans {P Q S : FinitePermutation} (e : Iso P Q) (f : Iso Q S) : Iso P S where
  equiv := e.equiv.trans f.equiv
  commute a := by simp [e.commute, f.commute]

def prod (P Q : FinitePermutation) : FinitePermutation :=
  ⟨P.State × Q.State, P.next.prodCongr Q.next⟩

def family {ι : Type} [Finite ι] (l : ι → ℕ) : FinitePermutation :=
  ⟨Σ i, Fin (l i), Equiv.sigmaCongrRight (fun i => finRotate (l i))⟩

def copies (X : CycleSum ℕ) := Σ d : X.support, Fin (X d)

instance (X : CycleSum ℕ) : Finite (copies X) := by unfold copies; infer_instance

/-- Realise each occurrence as a separate finite cycle. -/
def ofCycles (X : CycleSum ℕ) : FinitePermutation := family (fun c : copies X => c.1.val)

def isoSetoid : Setoid FinitePermutation where
  r P Q := Nonempty (Iso P Q)
  iseqv := ⟨fun P => ⟨Iso.refl P⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev IsoClass := Quotient isoSetoid

def classOf (P : FinitePermutation) : IsoClass := Quotient.mk _ P

end FinitePermutation

structure CoprimeGrid (D : ℕ) where
  axisLength : Fin D → ℕ
  axis_gt_one : ∀ j, 1 < axisLength j
  axes_coprime : ∀ ⦃j k⦄, j ≠ k → (axisLength j).Coprime (axisLength k)
  groups : Fin D → Finset ℕ
  groups_nonempty : ∀ j, (groups j).Nonempty
  label_gt_one : ∀ j p, p ∈ groups j → 1 < p
  label_dvd : ∀ j p, p ∈ groups j → p ∣ axisLength j
  marker : ℕ
  marker_gt_one : 1 < marker
  marker_coprime_axis : ∀ j, marker.Coprime (axisLength j)

namespace CoprimeGrid

variable {D : ℕ} (G : CoprimeGrid D)

noncomputable def divisor : CycleSum ℕ :=
  Finsupp.single G.marker 1 + ∑ j, Finsupp.single (G.axisLength j) 1

abbrev Face := ∀ j : Fin D, ↑(insert 1 (G.groups j))
abbrev Site := ∀ j : Fin D, ↑(G.groups j)
abbrev TaggedFace := Bool × G.Face

def siteFace (v : G.Site) : G.Face :=
  fun j => ⟨v j, Finset.mem_insert_of_mem (v j).2⟩

def faceLength (e : G.Face) : ℕ := ∏ j, (e j : ℕ)
def tagFactor (tag : Bool) : ℕ := if tag then G.marker else 1
def period (t : G.TaggedFace) : ℕ := G.tagFactor t.1 * G.faceLength t.2

def divisorLength (i : Option (Fin D)) : ℕ := i.elim G.marker G.axisLength

noncomputable def divisorOver (R : Type*) [Semiring R] : CycleSum R :=
  fromCycles Finset.univ G.divisorLength (fun _ => 1)

noncomputable def assemble (c : G.TaggedFace → ℚ) : CycleSum ℚ :=
  fromCycles Finset.univ G.period c

def localWeight (e : G.Face) (v : G.Site) (j : Fin D) : ℕ :=
  if (e j : ℕ) = 1 then v j else if (e j : ℕ) = (v j : ℕ) then 1 else 0

def faceWeight (e : G.Face) (v : G.Site) : ℕ := ∏ j, G.localWeight e v j

def Extends (v : G.Site) (e : G.Face) : Prop :=
  ∀ j, (e j : ℕ) ≠ 1 → (e j : ℕ) = (v j : ℕ)

noncomputable def faceSum (e : G.Face) (x : G.Site → ℚ) : ℚ :=
  ∑ v : G.Site, (G.faceWeight e v : ℚ) * x v

def freeCount (e : G.Face) : ℕ := (Finset.univ.filter fun j => (e j : ℕ) = 1).card

structure Intervals where
  capacity : G.Site → ℕ
  lower : G.Face → ℕ
  upper : G.Face → ℕ
  ordered : ∀ e, lower e ≤ upper e
  upper_bound : ∀ e, (upper e : ℚ) ≤ G.faceSum e (fun v => capacity v)
  lower_site : ∀ v, lower (G.siteFace v) = 0
  upper_site : ∀ v, upper (G.siteFace v) = capacity v

namespace Intervals

variable {G : CoprimeGrid D} (I : G.Intervals)

def Feasible (x : G.Site → ℚ) : Prop :=
  ∀ e, (I.lower e : ℚ) ≤ G.faceSum e x ∧ G.faceSum e x ≤ (I.upper e : ℚ)

def width (e : G.Face) : ℚ := (I.upper e : ℚ) - I.lower e

noncomputable def slack (x : G.Site → ℚ) (e : G.Face) : ℚ :=
  if Even (G.freeCount e) then G.faceSum e x - I.lower e else I.upper e - G.faceSum e x

noncomputable def coefficients (x : G.Site → ℚ) (t : G.TaggedFace) : ℚ :=
  if t.1 then I.slack x t.2 else (G.marker : ℚ) * (I.width t.2 - I.slack x t.2)

noncomputable def Y (x : G.Site → ℚ) : CycleSum ℚ := G.assemble (I.coefficients x)

noncomputable def faceSumInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  ∑ v : G.Site, (G.faceWeight e v : ℤ) * (x v : ℤ)

noncomputable def slackInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  if Even (G.freeCount e) then faceSumInt x e - I.lower e
  else I.upper e - faceSumInt x e

noncomputable def coefficientsInt (x : G.Site → ℕ) (t : G.TaggedFace) : ℤ :=
  if t.1 then I.slackInt x t.2
  else (G.marker : ℤ) * ((I.upper t.2 : ℤ) - I.lower t.2 - I.slackInt x t.2)

noncomputable def integralY (x : G.Site → ℕ) : CycleSum ℤ :=
  fromCycles Finset.univ G.period (I.coefficientsInt x)

noncomputable def signedTarget : CycleSum ℤ :=
  multiplyCycles (G.divisorOver ℤ) (I.integralY 0)

noncomputable def naturalize (Z : CycleSum ℤ) : CycleSum ℕ :=
  Finsupp.mapRange Int.toNat (by decide) Z

noncomputable def B : CycleSum ℕ := naturalize I.signedTarget

noncomputable def realize (x : G.Site → ℕ) : CycleSum ℕ := naturalize (I.integralY x)

abbrev IntegralArrays :=
  {x : G.Site → ℕ // I.Feasible (fun v => (x v : ℚ))}

end Intervals

open FinitePermutation

noncomputable def divisorPerm : FinitePermutation := ofCycles G.divisor

namespace Intervals

variable {G : CoprimeGrid D} (I : G.Intervals)

noncomputable def targetPerm : FinitePermutation := ofCycles I.B

end Intervals
end CoprimeGrid
end ExplicitDivision

namespace PalomarLemmaTwo

open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.CoprimeGrid

/-- Isomorphism classes represented by a permutation X with A times X
isomorphic to B. The equation here is on actual state maps. -/
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}

variable {D : ℕ} {G : CoprimeGrid D} (I : G.Intervals)

open scoped BigOperators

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
  sorry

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
  sorry

end PalomarLemmaTwo
