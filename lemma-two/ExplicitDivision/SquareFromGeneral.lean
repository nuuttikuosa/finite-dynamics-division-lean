module

public import ExplicitDivision.GeneralLemmaTwo
public import ExplicitDivision.SquareScopeAudit
public import ExplicitDivision.SquareFromGeneralGrid

/-! Lemma 6 as the specialization of Lemma 2 to the guard 4 and
the two labels p and p² on an axis of length p². -/

@[expose] public section

namespace ExplicitDivision.SquareGrid.Intervals

open FinitePermutation

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

theorem coprime_Y_zero : I.coprimeIntervals.Y 0 = I.Y 0 :=
  I.coprime_Y (fun _ => 0)

theorem coprime_hasFeasible (hf : ∃ x, I.Feasible x) : ∃ x, I.coprimeIntervals.Feasible x := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨_,(I.coprime_feasible x).mpr hx⟩

theorem coprime_hasCapacity (hc : ∃ v, 0 < I.capacity v) : ∃ v, 0 < I.coprimeIntervals.capacity v := by
  obtain ⟨v,hv⟩ := hc
  refine ⟨G.coprimeSites v,?_⟩
  simpa only [coprimeIntervals, Equiv.symm_apply_apply] using hv

set_option maxHeartbeats 1000000 in
noncomputable def coprimeArrays : I.IntegralArrays ≃ I.coprimeIntervals.IntegralArrays where
  toFun x := ⟨fun v => x.val (G.coprimeSites.symm v),
    (I.coprime_feasible (fun v => (x.val v : ℚ))).mpr x.property⟩
  invFun x := ⟨fun v => x.val (G.coprimeSites v), by
    apply (I.coprime_feasible (fun v => (x.val (G.coprimeSites v) : ℚ))).mp
    simpa only [Equiv.apply_symm_apply] using x.property⟩
  left_inv x := Subtype.ext (funext fun v => by simp)
  right_inv x := Subtype.ext (funext fun v => by simp)

theorem coprime_B (hf : ∃ x, I.Feasible x) : I.coprimeIntervals.B = I.target := by
  ext n
  apply (Nat.cast_injective (R := ℚ))
  rw [I.coprimeIntervals.cast_B (I.coprime_hasFeasible hf), CoprimeGrid.Intervals.target,
    G.coprime_divisorOver, I.coprime_Y_zero]
  have h := congrArg (fun Z : CycleSum ℚ => Z n) (I.target_cast hf)
  rw [mapCoeffs_apply, multiplyCycles_apply] at h
  exact h.symm

theorem coprime_divisorPerm : G.coprimeGrid.divisorPerm = I.divisorPerm := by
  unfold CoprimeGrid.divisorPerm divisorPerm
  rw [← G.coprimeGrid.divisorOver_nat, G.coprime_divisorOver]

theorem coprime_targetPerm (hf : ∃ x, I.Feasible x) :
    I.coprimeIntervals.targetPerm = I.targetPerm := by
  unfold CoprimeGrid.Intervals.targetPerm targetPerm
  rw [I.coprime_B hf]

set_option maxHeartbeats 1000000 in
theorem coprime_realize (x : I.IntegralArrays) :
    I.coprimeIntervals.realize (I.coprimeArrays x).val = I.realize x.val := by
  have h := I.coprimeIntervals.cast_realize (I.coprimeArrays x).property
  change mapCoeffs (Nat.castRingHom ℚ) (I.coprimeIntervals.realize (I.coprimeArrays x).val) =
    I.coprimeIntervals.Y (fun v => (x.val (G.coprimeSites.symm v) : ℚ)) at h
  rw [I.coprime_Y (fun v => (x.val v : ℚ))] at h
  have he := h.trans (I.realize_cast x.val x.property).symm
  ext n
  exact (Nat.cast_injective (R := ℚ)) (congrArg (fun Z : CycleSum ℚ => Z n) he)

noncomputable def coprimeQuotients (hf : ∃ x, I.Feasible x) :
    Section3.QuotientClasses G.coprimeGrid.divisorPerm I.coprimeIntervals.targetPerm ≃
    Section3.QuotientClasses I.divisorPerm I.targetPerm where
  toFun C := ⟨C.val, by simpa only [I.coprime_divisorPerm, I.coprime_targetPerm hf] using C.property⟩
  invFun C := ⟨C.val, by simpa only [I.coprime_divisorPerm, I.coprime_targetPerm hf] using C.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Transport the general bijection along the equivalences of the sites
and faces. The target and divisor are exactly the original permutations. -/
noncomputable def arrayQuotientEquivFromLemmaTwo (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
    I.IntegralArrays ≃ Section3.QuotientClasses I.divisorPerm I.targetPerm :=
  I.coprimeArrays.trans ((I.coprimeIntervals.arrayQuotientClassEquiv hD (I.coprime_hasFeasible hf)).trans
    (I.coprimeQuotients hf))

set_option maxHeartbeats 1000000 in
theorem arrayQuotientEquivFromLemmaTwo_eq (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
    I.arrayQuotientEquivFromLemmaTwo hD hf = I.arrayQuotientEquiv hD hf := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change (I.coprimeIntervals.arrayQuotientClassEquiv hD (I.coprime_hasFeasible hf)
    (I.coprimeArrays x)).val = _
  rw [I.coprimeIntervals.arrayQuotientClassEquiv_apply, I.coprime_realize,
    I.arrayQuotientEquiv_class hD hf]

set_option maxHeartbeats 2000000 in
/-- The exact statement of the existing lemmaSix, derived from the
general lemma with the same forward and inverse maps. -/
theorem lemmaSix_from_general (hD : 0 < D) (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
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
  let J := I.coprimeIntervals
  have hF := I.coprime_hasFeasible hf
  have hC := I.coprime_hasCapacity hc
  obtain ⟨ha,hb,_,hprod,hforward,hinverse,_⟩ := J.lemmaTwo hD hF hC
  dsimp only
  rw [← I.arrayQuotientEquivFromLemmaTwo_eq hD hf]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← I.coprime_divisorPerm, ha, ← G.coprimeGrid.divisorOver_nat, G.coprime_divisorOver]
  · rw [← I.coprime_targetPerm hf]
    exact hb
  · have h := (hprod 0).symm
    rwa [I.coprime_targetPerm hf, G.coprime_divisorOver, I.coprime_Y_zero] at h
  · intro x
    have h := hforward (I.coprimeArrays x)
    constructor
    · change (J.arrayQuotientClassEquiv hD hF (I.coprimeArrays x)).val = _
      exact h.1.trans (congrArg (fun Z => classOf (ofCycles Z)) (I.coprime_realize x))
    · rw [cycles_ofCycles _ (I.realize_zero x.val)]
      have hY := h.2
      change mapCoeffs (Nat.castRingHom ℚ) (I.coprimeIntervals.realize (I.coprimeArrays x).val) =
        I.coprimeIntervals.Y (fun v => (x.val (G.coprimeSites.symm v) : ℚ)) at hY
      rwa [I.coprime_realize x, I.coprime_Y (fun v => (x.val v : ℚ))] at hY
  · intro C v
    have h := hinverse ((I.coprimeQuotients hf).symm C) (G.coprimeSites v)
    change ((J.arrayQuotientClassEquiv hD hF).symm ((I.coprimeQuotients hf).symm C)).val
      (G.coprimeSites v) = (classEquiv C.val).val (G.coprimeGrid.period
        (true,G.coprimeGrid.siteFace (G.coprimeSites v))) at h
    rw [← G.coprime_siteFace, G.coprime_period] at h
    exact h

end ExplicitDivision.SquareGrid.Intervals
