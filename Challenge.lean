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

/-!
# Quotients in the prime-square interval construction

The sites choose p or p² at each of D distinct odd primes. A face may leave
coordinates free. Its interval constrains the sum of the entries with weight
given by the product of the labels in the free coordinates. The two cycle
layers at lengths d and 4d encode the two slacks of the interval. The target
is the formal product at the zero array, with its integer coefficients read
in the naturals. The theorem certifies that the cast back is exact when a
rational feasible array exists.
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

structure SquareGrid (D : ℕ) where
  prime : Fin D → ℕ
  isPrime : ∀ j, (prime j).Prime
  distinct : Function.Injective prime
  odd : ∀ j, prime j ≠ 2

namespace SquareGrid

variable {D : ℕ} (G : SquareGrid D)

abbrev Coordinate (D : ℕ) := Option (Fin D)
abbrev Face (D : ℕ) := Fin D → Fin 3
abbrev Site (D : ℕ) := Fin D → Fin 2
abbrev TaggedFace (D : ℕ) := Bool × Face D

def base : Coordinate D → ℕ
  | none => 2
  | some j => G.prime j

def length (e : Coordinate D → ℕ) : ℕ := ∏ j, (G.base j) ^ e j

def layer (b : Bool) : ℕ := if b then 2 else 0

def exponents (t : TaggedFace D) : Coordinate D → ℕ
  | none => layer t.1
  | some j => t.2 j

def period (t : TaggedFace D) : ℕ := G.length (exponents t)

def faceLength (e : Face D) : ℕ := G.period (false,e)

def anchor (i : Coordinate D) : ℕ := (G.base i)^2

noncomputable def assemble {R : Type*} [AddCommMonoid R] (c : TaggedFace D → R) :
    CycleSum R := fromCycles Finset.univ G.period c

noncomputable def divisor {R : Type*} [AddCommMonoid R] [One R] : CycleSum R :=
  fromCycles Finset.univ G.anchor (fun _ => 1)

def siteFace (v : Site D) : Face D := fun j => (v j).succ

def Extends (v : Site D) (e : Face D) : Prop :=
  ∀ j, e j = 0 ∨ e j = siteFace v j

instance (v : Site D) (e : Face D) : Decidable (Extends v e) := by
  unfold Extends
  infer_instance

def labelWeight (j : Fin D) (k : Fin 3) (v : Site D) : ℕ :=
  if k = 0 then (G.prime j)^(siteFace v j).val
  else if k = siteFace v j then 1 else 0

def faceWeight (e : Face D) (v : Site D) : ℕ :=
  ∏ j, G.labelWeight j (e j) v

def faceSum {R : Type*} [Semiring R] (e : Face D) (x : Site D → R) : R :=
  ∑ v, (G.faceWeight e v : R)*x v

def free (e : Face D) : Finset (Fin D) := Finset.univ.filter fun j => e j = 0

def freeCount (e : Face D) : ℕ := (free e).card

structure Intervals (G : SquareGrid D) where
  capacity : Site D → ℕ
  lower : Face D → ℕ
  upper : Face D → ℕ
  ordered : ∀ e, lower e ≤ upper e
  upper_le : ∀ e, upper e ≤ G.faceSum e capacity
  lower_site : ∀ v, lower (siteFace v) = 0
  upper_site : ∀ v, upper (siteFace v) = capacity v

namespace Intervals

variable {G : SquareGrid D} (I : G.Intervals)

def Feasible (x : Site D → ℚ) : Prop :=
  ∀ e, (I.lower e : ℚ) ≤ G.faceSum e x ∧ G.faceSum e x ≤ (I.upper e : ℚ)

def width {R : Type*} [Ring R] (e : Face D) : R := (I.upper e : R) - I.lower e

def slack {R : Type*} [Ring R] (x : Site D → R) (e : Face D) : R :=
  if Even (freeCount e) then G.faceSum e x - I.lower e else (I.upper e : R) - G.faceSum e x

def coeff {R : Type*} [Ring R] (x : Site D → R) (t : TaggedFace D) : R :=
  if t.1 then I.slack x t.2 else 4*(I.width t.2 - I.slack x t.2)

noncomputable def Y {R : Type*} [Ring R] (x : Site D → R) : CycleSum R :=
  G.assemble (I.coeff x)

noncomputable def signedTarget : CycleSum ℤ :=
  multiplyCycles G.divisor (I.Y (fun _ => (0:ℤ)))

noncomputable def asNatural (Z : CycleSum ℤ) : CycleSum ℕ :=
  Finsupp.mapRange Int.toNat (by decide) Z

noncomputable def target : CycleSum ℕ := asNatural I.signedTarget

noncomputable def realize (x : Site D → ℕ) : CycleSum ℕ :=
  asNatural (I.Y (fun v => (x v : ℤ)))

open FinitePermutation

noncomputable def divisorPerm (_ : G.Intervals) : FinitePermutation := ofCycles G.divisor
noncomputable def targetPerm : FinitePermutation := ofCycles I.target

abbrev IntegralArrays :=
  {x : Site D → ℕ // I.Feasible (fun v => (x v : ℚ))}

end Intervals
end SquareGrid
end ExplicitDivision

namespace PalomarLemmaSix

open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.SquareGrid

/-- Isomorphism classes represented by a permutation X with A times X
isomorphic to B. The equation here is on actual state maps. -/
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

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
  sorry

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
  sorry

end PalomarLemmaSix
