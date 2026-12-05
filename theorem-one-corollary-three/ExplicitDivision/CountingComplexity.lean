module

public import Mathlib
public import NPComplete.CookLevin.Classes
public import Mathlib.SetTheory.Cardinal.Finite

/-! Counting certificates for the same paired-input TM0 model as InNP. -/

@[expose] public section

namespace ExplicitDivision.Counting

open NPComplete.CookLevin
open Computability (encodeBool)

abbrev AcceptedCertificate {α : Type} (e : α → List Bool)
    (p : Polynomial ℕ) (V : α → List Bool → Bool) (x : α) :=
  { w : List Bool // w.length ≤ p.eval (e x).length ∧ V x w = true }

def InSharpP {α : Type} (e : α → List Bool) (C : α → ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α → List Bool → Bool),
    Nonempty
      (TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (e xw.1) xw.2)
        encodeBool (fun xw => V xw.1 xw.2)) ∧
    ∀ x, C x = Nat.card (AcceptedCertificate e p V x)

structure ParsimoniousReduction {α β : Type} (eα : α → List Bool) (eβ : β → List Bool)
    (Cα : α → ℕ) (Cβ : β → ℕ) where
  map : α → β
  computable : Nonempty (TM0ComputableInPolyTime eα eβ map)
  count_eq : ∀ x, Cα x = Cβ (map x)

def ParsimoniousReduction.trans {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {Cα : α → ℕ} {Cβ : β → ℕ} {Cγ : γ → ℕ}
    (r : ParsimoniousReduction eα eβ Cα Cβ) (s : ParsimoniousReduction eβ eγ Cβ Cγ) :
    ParsimoniousReduction eα eγ Cα Cγ where
  map := s.map ∘ r.map
  computable := match r.computable,s.computable with
    | ⟨f⟩,⟨g⟩ => ⟨f.comp g⟩
  count_eq x := (r.count_eq x).trans (s.count_eq (r.map x))

def SharpPHard {β : Type} (eβ : β → List Bool) (Cβ : β → ℕ) : Prop :=
  ∀ (α : Type) (eα : α → List Bool) (Cα : α → ℕ), InSharpP eα Cα →
    Nonempty (ParsimoniousReduction eα eβ Cα Cβ)

def SharpPComplete {β : Type} (eβ : β → List Bool) (Cβ : β → ℕ) : Prop :=
  InSharpP eβ Cβ ∧ SharpPHard eβ Cβ

theorem SharpPHard.transfer {α β : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {Cα : α → ℕ} {Cβ : β → ℕ} (h : SharpPHard eα Cα)
    (r : ParsimoniousReduction eα eβ Cα Cβ) : SharpPHard eβ Cβ := by
  intro γ eγ Cγ hγ
  obtain ⟨s⟩ := h γ eγ Cγ hγ
  exact ⟨s.trans r⟩

end ExplicitDivision.Counting
