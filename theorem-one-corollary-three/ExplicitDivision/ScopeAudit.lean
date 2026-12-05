module

public import Mathlib
public import ExplicitDivision.LemmaTwo

/-! Relabel an arbitrary finite quotient map and prove uniqueness of its array.
This closes the gap between the universe of the bundled classes and the state
type of an arbitrary candidate quotient. -/

@[expose] public section

namespace ExplicitDivision.PrimeGrid.Intervals

open FinitePermutation

variable {D : ℕ} {G : PrimeGrid D} (I : G.Intervals)

theorem arrayQuotientClassEquiv_class (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x)
    (x : {x : G.Site → ℕ // I.Feasible (fun v => x v)}) :
    ((I.arrayQuotientClassEquiv hD hf) x).val = classOf (ofCycles (I.realize x.val)) := rfl

/-- Every finite quotient map, in any universe, is isomorphic to the
realisation of exactly one feasible integral array. -/
theorem unique_array_for_quotient_map (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x)
    {S : Type*} [Finite S] (g : S → S)
    (e : G.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : G.divisorPerm.State × S,
      e (G.divisorPerm.next p.1, g p.2) = I.targetPerm.next (e p)) :
    ∃! x : {x : G.Site → ℕ // I.Feasible (fun v => x v)},
      ∃ k : S ≃ (ofCycles (I.realize x.val)).State,
        ∀ s, k (g s) = (ofCycles (I.realize x.val)).next (k s) := by
  letI := Fintype.ofFinite S
  let r := Fintype.equivFin S
  let gPerm := Equiv.ofBijective g (I.quotient_map_bijective g e he)
  let Q : FinitePermutation := ⟨_, (r.symm.trans gPerm).trans r⟩
  have hr (q : Q.State) : r.symm (Q.next q) = g (r.symm q) := by
    change r.symm (r (g (r.symm q))) = _
    rw [r.symm_apply_apply]
  have hQr (s : S) : Q.next (r s) = r (g s) := by
    apply r.symm.injective
    rw [hr, r.symm_apply_apply, r.symm_apply_apply]
  let prodIso : Iso (G.divisorPerm.prod Q) I.targetPerm :=
    ⟨((Equiv.refl G.divisorPerm.State).prodCongr r.symm).trans e, fun p => by
      change e (G.divisorPerm.next p.1, r.symm (Q.next p.2)) =
        I.targetPerm.next (e (p.1, r.symm p.2))
      rw [hr]
      exact he (p.1, r.symm p.2)⟩
  let C : {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} :=
    ⟨classOf Q, (I.quotient_perm_iff Q).mpr ⟨prodIso⟩⟩
  let F := I.arrayQuotientClassEquiv hD hf
  have hMatches (x : {x : G.Site → ℕ // I.Feasible (fun v => x v)}) :
      (∃ k : S ≃ (ofCycles (I.realize x.val)).State,
        ∀ s, k (g s) = (ofCycles (I.realize x.val)).next (k s)) ↔ F x = C := by
    let R := ofCycles (I.realize x.val)
    constructor
    · rintro ⟨k, hk⟩
      let a : Iso Q R := ⟨r.symm.trans k, fun q => by
        change k (r.symm (Q.next q)) = R.next (k (r.symm q))
        rw [hr]
        exact hk _⟩
      apply Subtype.ext
      exact (classOf_eq_iff Q R).mpr ⟨a⟩ |>.symm
    · intro h
      have hclass : classOf R = classOf Q := congrArg Subtype.val h
      obtain ⟨a⟩ := (classOf_eq_iff Q R).mp hclass.symm
      refine ⟨r.trans a.equiv, fun s => ?_⟩
      change a.equiv (r (g s)) = R.next (a.equiv (r s))
      rw [← hQr]
      exact a.commute _
  refine ⟨F.symm C, (hMatches _).mpr (F.apply_symm_apply C), ?_⟩
  intro x hx
  apply F.injective
  rw [(hMatches x).mp hx, F.apply_symm_apply]

end ExplicitDivision.PrimeGrid.Intervals
