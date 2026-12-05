module

public import Mathlib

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


end ExplicitDivision

namespace NPComplete.BitEncoding
abbrev Bits := List Bool
end NPComplete.BitEncoding

namespace ExplicitDivision.Section33
structure SuccessorTable where
  rows : List ℕ
  inRange : ∀ i : Fin rows.length, rows[i.val]'i.isLt < rows.length
deriving Repr
namespace SuccessorTable
abbrev State (T : SuccessorTable) := Fin T.rows.length
def next (T : SuccessorTable) (i : T.State) : T.State := ⟨T.rows[i.val]'i.isLt, T.inRange i⟩
def ProductIso (A X B : SuccessorTable) : Prop :=
  ∃ e : A.State × X.State ≃ B.State,
    ∀ p : A.State × X.State, e (A.next p.1, X.next p.2) = B.next (e p)
abbrev size (T : SuccessorTable) := T.rows.length
def Divides (A B : SuccessorTable) : Prop := ∃ X : SuccessorTable, A.ProductIso X B
end SuccessorTable
def encodeNat (n : ℕ) : List Bool := List.replicate n.size false ++ true :: n.bits
def SuccessorTable.encode (T : SuccessorTable) : List Bool :=
  encodeNat T.size ++ T.rows.flatMap encodeNat
open ExplicitDivision.FinitePermutation
def sumPermutation (P Q : FinitePermutation) : FinitePermutation :=
  ⟨P.State ⊕ Q.State, P.next.sumCongr Q.next⟩
end ExplicitDivision.Section33

namespace ExplicitDivision.FinitePermutation
abbrev Orbit (P : FinitePermutation) := Quotient (Equiv.Perm.SameCycle.setoid P.next)
def orbitOf (P : FinitePermutation) (x : P.State) : P.Orbit := Quotient.mk _ x
noncomputable def orbitStates (P : FinitePermutation) (q : P.Orbit) : Finset P.State := by
  classical
  letI := Fintype.ofFinite P.State
  exact Finset.univ.filter fun x => P.orbitOf x = q
noncomputable def orbitLength (P : FinitePermutation) (q : P.Orbit) : ℕ := (P.orbitStates q).card
noncomputable def familyCycles {ι : Type} [Finite ι] (l : ι → ℕ) : CycleSum ℕ := by
  letI := Fintype.ofFinite ι
  exact fromCycles Finset.univ l (fun _ => 1)
noncomputable def cycles (P : FinitePermutation) : CycleSum ℕ := familyCycles P.orbitLength
end ExplicitDivision.FinitePermutation

namespace ExplicitDivision.Section33
structure CycleRestrictions (A B : CycleSum ℕ) : Prop where
  divisorMultiplicity : ∀ d, A d ≤ 1
  divisorSquarefree : ∀ d, 0 < A d → Squarefree d
  divisorCoprime : ∀ d e, d ≠ e → 0 < A d → 0 < A e → d.Coprime e
  targetSquarefree : ∀ d, 0 < B d → Squarefree d
end ExplicitDivision.Section33

namespace ExplicitDivision.TheoremOne
open ExplicitDivision.Section33
structure Instance where
  A : SuccessorTable
  B : SuccessorTable
  A_pos : 0 < A.size
  B_pos : 0 < B.size
def Instance.encode (p : Instance) : NPComplete.BitEncoding.Bits := p.A.encode ++ p.B.encode
def Instance.language (p : Instance) : Prop := p.A.Divides p.B
end ExplicitDivision.TheoremOne

namespace ExplicitDivision.Counting
open ExplicitDivision.Section33 ExplicitDivision.TheoremOne
def IsPermutation (T : SuccessorTable) : Prop := Function.Bijective T.next
abbrev PermutationInstance := { p : Instance // IsPermutation p.A ∧ IsPermutation p.B }
def PermutationInstance.encode (p : PermutationInstance) : List Bool := p.val.encode
noncomputable def asPermutation (T : SuccessorTable) (h : IsPermutation T) :
    FinitePermutation := ⟨T.State,Equiv.ofBijective T.next h⟩
noncomputable def PermutationInstance.divisor (p : PermutationInstance) : FinitePermutation :=
  asPermutation p.val.A p.property.1
noncomputable def PermutationInstance.target (p : PermutationInstance) : FinitePermutation :=
  asPermutation p.val.B p.property.2
end ExplicitDivision.Counting

namespace NPComplete.CookLevin.TM2to1
universe u_5
def StepsTo {α : Type u_5} (f : α → Option α) (a b : α) (t : ℕ) : Prop :=
  (fun s : Option α => s.bind f)^[t] (some a) = some b
end NPComplete.CookLevin.TM2to1
namespace NPComplete.CookLevin
open Turing TM0
open NPComplete.CookLevin.TM2to1 (StepsTo)
def tapeSymbols {Γ : Type*} (l : List Γ) : List (Option Γ) := l.map some
def MachineOutputsInTime {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : Machine Γ Λ)
    (input output : List Γ) (m : ℕ) : Prop :=
  ∃ (q : Λ) (t : ℕ), t ≤ m ∧ StepsTo (step M) (init input) ⟨q, Tape.mk₁ output⟩ t ∧
    step M ⟨q, Tape.mk₁ output⟩ = none
structure TM0ComputableAux (Γ : Type) [Fintype Γ] where
  Λ : Type
  [ΛInhabited : Inhabited Λ]
  [ΛDecidableEq : DecidableEq Λ]
  M : Machine (Option Γ) Λ
  S : Finset Λ
  supports : Supports M ↑S
attribute [instance] TM0ComputableAux.ΛInhabited TM0ComputableAux.ΛDecidableEq
structure TM0ComputableInPolyTime {α β Γ : Type} [Fintype Γ]
    (ea : α → List Γ) (eb : β → List Γ) (f : α → β) extends TM0ComputableAux Γ where
  time : Polynomial ℕ
  outputsFun : ∀ a,
    MachineOutputsInTime M (tapeSymbols (ea a)) (tapeSymbols (eb (f a))) (time.eval (ea a).length)
def pairBits (x w : List Bool) : List Bool := (x.flatMap fun b => [true, b]) ++ [false] ++ w
def InNP {α : Type} (enc : α → List Bool) (L : α → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α → List Bool → Bool),
    (∀ x, L x ↔ ∃ w, w.length ≤ p.eval (enc x).length ∧ V x w = true) ∧
    Nonempty (TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      Computability.encodeBool (fun xw => V xw.1 xw.2))
structure PolyTimeReduction {α β : Type} (eα : α → List Bool) (eβ : β → List Bool)
    (Lα : α → Prop) (Lβ : β → Prop) where
  map : α → β
  computable : Nonempty (TM0ComputableInPolyTime eα eβ map)
  correct : ∀ x, Lα x ↔ Lβ (map x)
def NPHard {β : Type} (eb : β → List Bool) (L : β → Prop) : Prop :=
  ∀ {α : Type} (ea : α → List Bool) (La : α → Prop),
    InNP ea La → Nonempty (PolyTimeReduction ea eb La L)
def NPComplete {β : Type} (eb : β → List Bool) (L : β → Prop) : Prop := InNP eb L ∧ NPHard eb L
end NPComplete.CookLevin

namespace ExplicitDivision.Counting
open NPComplete.CookLevin
abbrev AcceptedCertificate {α : Type} (e : α → List Bool)
    (p : Polynomial ℕ) (V : α → List Bool → Bool) (x : α) :=
  { w : List Bool // w.length ≤ p.eval (e x).length ∧ V x w = true }
def InSharpP {α : Type} (e : α → List Bool) (C : α → ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α → List Bool → Bool),
    Nonempty (TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (e xw.1) xw.2)
      Computability.encodeBool (fun xw => V xw.1 xw.2)) ∧
    ∀ x, C x = Nat.card (AcceptedCertificate e p V x)
structure ParsimoniousReduction {α β : Type} (eα : α → List Bool) (eβ : β → List Bool)
    (Cα : α → ℕ) (Cβ : β → ℕ) where
  map : α → β
  computable : Nonempty (TM0ComputableInPolyTime eα eβ map)
  count_eq : ∀ x, Cα x = Cβ (map x)
def SharpPHard {β : Type} (eβ : β → List Bool) (Cβ : β → ℕ) : Prop :=
  ∀ (α : Type) (eα : α → List Bool) (Cα : α → ℕ), InSharpP eα Cα →
    Nonempty (ParsimoniousReduction eα eβ Cα Cβ)
def SharpPComplete {β : Type} (eβ : β → List Bool) (Cβ : β → ℕ) : Prop :=
  InSharpP eβ Cβ ∧ SharpPHard eβ Cβ
end ExplicitDivision.Counting

namespace PalomarDivisionCompleteness
open ExplicitDivision ExplicitDivision.FinitePermutation
open ExplicitDivision.Section33 ExplicitDivision.TheoremOne ExplicitDivision.Counting
def ProductQuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // ∃ X : FinitePermutation, classOf X = C ∧ Nonempty (Iso (A.prod X) B)}
noncomputable def countQuotients (p : PermutationInstance) : ℕ :=
  Nat.card (ProductQuotientClasses p.divisor p.target)

theorem theorem_one : NPComplete.CookLevin.NPComplete Instance.encode Instance.language := by
  sorry
theorem corollary_three : SharpPComplete PermutationInstance.encode countQuotients := by
  sorry
theorem restricted_reduction {α : Type} (enc : α → List Bool) (C : α → ℕ)
    (h : InSharpP enc C) :
    ∃ r : ParsimoniousReduction enc PermutationInstance.encode C countQuotients,
      ∀ x, let p := r.map x
        CycleRestrictions p.divisor.cycles p.target.cycles ∧
          Nonempty (ProductQuotientClasses p.divisor (sumPermutation p.target p.target)) := by
  sorry
end PalomarDivisionCompleteness
