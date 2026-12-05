module

public import ExplicitDivision.PrimeSquareDivision

@[expose] public section

namespace ExplicitDivision.SquareGrid.Intervals

open FinitePermutation

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

abbrev IntegralArrays :=
  {x : Site D → ℕ // I.Feasible (fun v => (x v : ℚ))}

/-- The assertions of Lemma 6, including the two maps of the equivalence.
The source is exactly the integral arrays in the prescribed intervals. -/
theorem lemmaSix (hD : 0 < D) (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    let E := I.arrayQuotientEquiv hD hf
    I.divisorPerm.cycles = G.divisor ∧
      Nonempty I.targetPerm.State ∧
      mapCoeffs (Nat.castRingHom ℚ) I.targetPerm.cycles =
        multiplyCycles G.divisor (I.Y (fun _ => (0:ℚ))) ∧
      (∀ x : I.IntegralArrays,
        (E x).val = classOf (ofCycles (I.realize x.val)) ∧
        mapCoeffs (Nat.castRingHom ℚ) (ofCycles (I.realize x.val)).cycles =
          I.Y (fun v => (x.val v : ℚ))) ∧
      (∀ C v, (E.symm C).val v = (classEquiv C.val).val (G.period (true,siteFace v))) := by
  have htarget := I.lemmaSix_target hf hc
  refine ⟨cycles_ofCycles _ G.divisor_zero,htarget.1,htarget.2,?_,I.arrayQuotientEquiv_symm_read hD hf⟩
  intro x
  refine ⟨I.arrayQuotientEquiv_class hD hf x,?_⟩
  rw [cycles_ofCycles _ (I.realize_zero x.val),I.realize_cast x.val x.property]

/-- The state type of a candidate quotient can be arbitrary. The product
isomorphism forces finiteness and bijectivity, and the quotient map is
conjugate to the realization of exactly one feasible integral array. -/
theorem unique_array_for_quotient_map (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {S : Type*} (f : S → S)
    (e : I.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : I.divisorPerm.State × S,
      e (I.divisorPerm.next p.1,f p.2) = I.targetPerm.next (e p)) :
    ∃! x : I.IntegralArrays, ∃ k : S ≃ (ofCycles (I.realize x.val)).State,
      ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s) := by
  obtain ⟨a⟩ := I.divisorPerm_nonempty
  letI : Finite S := Finite.of_injective (fun s : S => e (a,s))
    (fun _ _ h => congrArg Prod.snd (e.injective h))
  letI := Fintype.ofFinite S
  let r := Fintype.equivFin S
  let fPerm := Equiv.ofBijective f (I.quotient_map_bijective S f e he)
  let Q : FinitePermutation := ⟨_,(r.symm.trans fPerm).trans r⟩
  have hr (q : Q.State) : r.symm (Q.next q) = f (r.symm q) := r.symm_apply_apply _
  have hQr (s : S) : Q.next (r s) = r (f s) := by
    apply r.symm.injective
    rw [hr,r.symm_apply_apply,r.symm_apply_apply]
  let prodIso : Iso (I.divisorPerm.prod Q) I.targetPerm :=
    ⟨((Equiv.refl I.divisorPerm.State).prodCongr r.symm).trans e,fun p => by
      change e (I.divisorPerm.next p.1,r.symm (Q.next p.2)) = I.targetPerm.next (e (p.1,r.symm p.2))
      rw [hr]
      exact he (p.1,r.symm p.2)⟩
  let C : ExplicitDivision.Section3.QuotientClasses I.divisorPerm I.targetPerm :=
    ⟨classOf Q,(classProduct_classOf _ _).trans ((classOf_eq_iff _ _).mpr ⟨prodIso⟩)⟩
  let F := I.arrayQuotientEquiv hD hf
  have hMatches (x : I.IntegralArrays) :
      (∃ k : S ≃ (ofCycles (I.realize x.val)).State,
        ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s)) ↔ F x = C := by
    let R := ofCycles (I.realize x.val)
    have hR : (F x).val = classOf R := I.arrayQuotientEquiv_class hD hf x
    constructor
    · rintro ⟨k,hk⟩
      let a : Iso Q R := ⟨r.symm.trans k,fun q => by
        change k (r.symm (Q.next q)) = R.next (k (r.symm q))
        rw [hr]
        exact hk _⟩
      apply Subtype.ext
      rw [hR]
      exact ((classOf_eq_iff _ _).mpr ⟨a⟩).symm
    · intro h
      have hclass : classOf R = classOf Q := hR.symm.trans (congrArg Subtype.val h)
      obtain ⟨a⟩ := (classOf_eq_iff Q R).mp hclass.symm
      refine ⟨r.trans a.equiv,fun s => ?_⟩
      change a.equiv (r (f s)) = R.next (a.equiv (r s))
      rw [← hQr]
      exact a.commute _
  refine ⟨F.symm C,(hMatches _).mpr (F.apply_symm_apply C),?_⟩
  intro x hx
  apply F.injective
  rw [(hMatches x).mp hx,F.apply_symm_apply]

end ExplicitDivision.SquareGrid.Intervals
