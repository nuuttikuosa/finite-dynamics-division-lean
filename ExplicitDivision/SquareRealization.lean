module

public import ExplicitDivision.SquareInvariance
public import ExplicitDivision.QuotientInterface

@[expose] public section

namespace ExplicitDivision.SquareGrid.Intervals

open scoped BigOperators
open FinitePermutation

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

theorem support_of_quotient (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {X : CycleSum ℕ} (hX : X 0 = 0)
    (hprod : multiplyCycles G.divisor X = I.target)
    {b : ℕ} (hb : X b ≠ 0) : ∃ t, G.period t = b := by
  have hb₀ : b ≠ 0 := by rintro rfl; exact hb hX
  have htarget (i : Coordinate D) : I.target ((G.anchor i).lcm b) ≠ 0 := by
    rw [← hprod,multiplyCycles_apply]
    exact (productCoeff_pos_of_pair (G.anchor_pos i) (G.divisor_pos i) (Nat.pos_of_ne_zero hb)).ne'
  obtain ⟨t,ht⟩ := I.target_support hf (htarget none)
  have hdvd : b ∣ G.limit := by
    apply dvd_trans (Nat.dvd_lcm_right (G.anchor none) b)
    rw [← ht]
    exact G.period_dvd_limit t
  apply G.period_of_dvd_limit b hb₀ hdvd
  intro hv
  let j : Fin D := ⟨0,hD⟩
  obtain ⟨u,hu⟩ := I.target_support hf (htarget (some j))
  have ha := congrArg (fun r : ℕ => r.factorization 2) hu
  rw [G.period_factorization_guard, Nat.factorization_lcm (G.anchor_pos _).ne' hb₀] at ha
  change layer u.1 = max ((G.anchor (some j)).factorization 2) (b.factorization 2) at ha
  rw [G.anchor_factorization_guard,hv] at ha
  unfold layer at ha
  split at ha <;> omega

theorem cast_quotient_assembled (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {X : CycleSum ℕ} (hX : X 0 = 0)
    (hprod : multiplyCycles G.divisor X = I.target) :
    mapCoeffs (Nat.castRingHom ℚ) X = G.assemble (fun t => (X (G.period t) : ℚ)) := by
  ext k
  by_cases hk : ∃ t, G.period t = k
  · obtain ⟨t,rfl⟩ := hk
    simp only [mapCoeffs_apply,G.assemble_at]
    rfl
  · have hx : X k = 0 := by
      by_contra hn
      exact hk (I.support_of_quotient hD hf hX hprod hn)
    have hy : G.assemble (fun t => (X (G.period t) : ℚ)) k = 0 := by
      by_contra hn
      obtain ⟨t,_,ht⟩ := fromCycles_support _ _ _ (Finsupp.mem_support_iff.mpr hn)
      exact hk ⟨t,ht⟩
    simp [hx,hy]

/-- Equality of axis projections and equality of the marked full-site
coefficients force both coefficients of every face. -/
theorem coefficients_of_projections (c d : TaggedFace D → ℚ)
    (hsite : ∀ v, c (true,siteFace v) = d (true,siteFace v))
    (hproj : ∀ i, G.projection i (G.assemble c) = G.projection i (G.assemble d)) :
    c = d := by
  have marked (e : Face D) : c (true,e) = d (true,e) := by
    induction he : freeCount e using Nat.strong_induction_on generalizing e with
    | h n ih =>
      by_cases h : ∃ j, e j = 0
      · obtain ⟨j,hj⟩ := h
        have h₀ : update e j 0 = e := by rw [← hj,update_same]
        have hcoeff := congrArg (fun Z : CycleSum ℚ => Z (G.period (true,update e j 2))) (hproj (some j))
        change G.projection (some j) (G.assemble c) _ = G.projection (some j) (G.assemble d) _ at hcoeff
        rw [G.project_axis,G.project_axis] at hcoeff
        rw [Fin.sum_univ_succ (fun k : Fin 3 => ((G.prime j)^k.val : ℕ)*c (true,update e j k)),
          Fin.sum_univ_succ (fun k : Fin 3 => ((G.prime j)^k.val : ℕ)*d (true,update e j k))] at hcoeff
        have ht : (∑ k : Fin 2, ((G.prime j)^k.succ.val : ℕ)*c (true,update e j k.succ)) =
            ∑ k : Fin 2, ((G.prime j)^k.succ.val : ℕ)*d (true,update e j k.succ) := by
          apply Finset.sum_congr rfl
          intro k _
          have hk := free_fill e j k hj
          rw [ih _ (by omega) _ rfl]
        simp only [Fin.val_zero,pow_zero,Nat.cast_one,one_mul,h₀] at hcoeff
        rw [ht] at hcoeff
        exact add_right_cancel hcoeff
      · push_neg at h
        obtain ⟨v,rfl⟩ := full_of_no_free e h
        exact hsite v
  funext t
  rcases t with ⟨b,e⟩
  cases b
  · have hcoeff := congrArg (fun Z : CycleSum ℚ => Z (G.period (true,e))) (hproj none)
    change G.projection none (G.assemble c) _ = G.projection none (G.assemble d) _ at hcoeff
    rw [G.project_guard,G.project_guard] at hcoeff
    simp only [if_true] at hcoeff
    rw [marked e] at hcoeff
    exact add_right_cancel hcoeff
  · exact marked e

def recover (X : CycleSum ℕ) (v : Site D) : ℕ := X (G.period (true,siteFace v))

theorem recover_quotient (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {X : CycleSum ℕ} (hX : X 0 = 0)
    (hprod : multiplyCycles G.divisor X = I.target) :
    I.Feasible (fun v => (recover (G := G) X v : ℚ)) ∧
      mapCoeffs (Nat.castRingHom ℚ) X = I.Y (fun v => (recover (G := G) X v : ℚ)) := by
  let x := fun v => (recover (G := G) X v : ℚ)
  let c := fun t => (X (G.period t) : ℚ)
  have hc : mapCoeffs (Nat.castRingHom ℚ) X = G.assemble c :=
    I.cast_quotient_assembled hD hf hX hprod
  have hm := congrArg (mapCoeffs (Nat.castRingHom ℚ)) hprod
  rw [multiply_map _ Nat.cast_injective,divisor_map,hc,← I.target_invariant hf x] at hm
  have hp (i : Coordinate D) :
      G.projection i (G.assemble c) = G.projection i (I.Y x) :=
    projection_eq_of_product_eq G.anchor G.anchor_pos (G.assemble_zero c) (I.Y_zero_coeff x) hm i
  have he : c = I.coeff x := coefficients_of_projections (G := G) _ _ (fun v => by
    change x v = I.slack x (siteFace v)
    rw [I.slack_site]) hp
  have hy : mapCoeffs (Nat.castRingHom ℚ) X = I.Y x := by rw [hc,he,Y]
  refine ⟨(I.feasible_iff_nonnegative_Y x).mpr ?_,hy⟩
  intro d
  rw [← hy]
  change 0 ≤ (X d : ℚ)
  exact Nat.cast_nonneg _

noncomputable def realize (x : Site D → ℕ) : CycleSum ℕ :=
  asNatural (I.Y (fun v => (x v : ℤ)))

theorem realize_cast (x : Site D → ℕ) (hx : I.Feasible (fun v => (x v : ℚ))) :
    mapCoeffs (Nat.castRingHom ℚ) (I.realize x) = I.Y (fun v => (x v : ℚ)) := by
  have hcast : mapCoeffs (Int.castRingHom ℚ) (I.Y (fun v => (x v : ℤ))) =
      I.Y (fun v => (x v : ℚ)) := by rw [I.Y_map]; simp
  rw [realize, asNatural_cast, hcast]
  intro d
  have h := (I.feasible_iff_nonnegative_Y _).mp hx d
  rw [← hcast,mapCoeffs_apply] at h
  change (0 : ℚ) ≤ ((I.Y (fun v => (x v : ℤ)) d : ℤ) : ℚ) at h
  exact_mod_cast h

theorem realize_zero (x : Site D → ℕ) : I.realize x 0 = 0 := by
  rw [realize,asNatural_apply,I.Y_zero_coeff]
  rfl

theorem realize_product (hf : ∃ x, I.Feasible x) (x : Site D → ℕ)
    (hx : I.Feasible (fun v => (x v : ℚ))) :
    multiplyCycles G.divisor (I.realize x) = I.target := by
  ext d
  have hh : mapCoeffs (Nat.castRingHom ℚ) (multiplyCycles G.divisor (I.realize x)) =
      mapCoeffs (Nat.castRingHom ℚ) I.target := by
    rw [multiply_map _ Nat.cast_injective,divisor_map,I.realize_cast x hx,I.target_invariant hf]
  exact Nat.cast_injective (congrArg (fun z : CycleSum ℚ => z d) hh)

theorem recover_realize (x : Site D → ℕ) (hx : I.Feasible (fun v => (x v : ℚ))) (v : Site D) :
    recover (G := G) (I.realize x) v = x v := by
  apply @Nat.cast_injective ℚ
  change mapCoeffs (Nat.castRingHom ℚ) (I.realize x) (G.period (true,siteFace v)) = _
  rw [I.realize_cast x hx,Y,G.assemble_at]
  exact I.slack_site _ v

abbrev QuotientCycles :=
  {X : CycleSum ℕ // X 0 = 0 ∧ multiplyCycles G.divisor X = I.target}

noncomputable def arrayCycleEquiv (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
    {x : Site D → ℕ // I.Feasible (fun v => (x v : ℚ))} ≃ I.QuotientCycles where
  toFun x := ⟨I.realize x.val,I.realize_zero x.val,I.realize_product hf x.val x.property⟩
  invFun X := ⟨recover X.val,(I.recover_quotient hD hf X.property.1 X.property.2).1⟩
  left_inv x := Subtype.ext (funext (I.recover_realize x.val x.property))
  right_inv X := by
    apply Subtype.ext
    have hr := I.recover_quotient hD hf X.property.1 X.property.2
    have hh := (I.realize_cast (recover X.val) hr.1).trans hr.2.symm
    ext d
    exact Nat.cast_injective (congrArg (fun Z : CycleSum ℚ => Z d) hh)

noncomputable def divisorPerm (_ : G.Intervals) : FinitePermutation := ofCycles G.divisor
noncomputable def targetPerm : FinitePermutation := ofCycles I.target

theorem divisorPerm_nonempty : Nonempty I.divisorPerm.State :=
  ofCycles_nonempty _ (G.anchor_pos none) (G.divisor_pos none)

theorem target_pos (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    ∃ k, 0 < I.target k := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨v,hv⟩ := hc
  let k := G.period (true,siteFace v)
  have h (i : Coordinate D) : 0 ≤ G.projection i (I.Y x) k := by
    rw [projection,multiplyCycles_apply]
    apply productCoeff_nonnegative
    · intro a
      simp only [Finsupp.single_apply]
      split <;> positivity
    · exact (I.feasible_iff_nonnegative_Y x).mp hx
  have hg : 0 < G.projection none (I.Y x) k := by
    rw [I.guard_Y]
    simp only [if_true,width,I.lower_site,I.upper_site,Nat.cast_zero,sub_zero]
    positivity
  refine ⟨k, ?_⟩
  have hh : 0 < mapCoeffs (Nat.castRingHom ℚ) I.target k := by
    rw [← I.target_invariant ⟨x,hx⟩ x,Y,G.divisor_assemble_at]
    exact lt_of_lt_of_le hg (Finset.single_le_sum (f := fun i =>
      G.projection i (I.Y x) k) (fun i _ => h i) (Finset.mem_univ none))
  change 0 < (I.target k : ℚ) at hh
  exact_mod_cast hh

theorem targetPerm_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    Nonempty I.targetPerm.State := by
  obtain ⟨k,hk⟩ := I.target_pos hf hc
  have hk₀ : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    rw [I.target_zero hf] at hk
    omega
  exact ofCycles_nonempty _ hk₀ hk

noncomputable def cycleClassEquiv (hf : ∃ x, I.Feasible x) :
    I.QuotientCycles ≃ ExplicitDivision.Section3.QuotientClasses I.divisorPerm I.targetPerm where
  toFun X := ⟨classEquiv.symm ⟨X.val,X.property.1⟩, by
    apply (ExplicitDivision.Section3.classEquation_iff _ _ G.divisor_zero (I.target_zero hf) _).mpr
    simpa only [Equiv.apply_symm_apply] using X.property.2⟩
  invFun C := ⟨(classEquiv C.val).val,(classEquiv C.val).property,by
    exact (ExplicitDivision.Section3.classEquation_iff _ _ G.divisor_zero (I.target_zero hf) _).mp
      C.property⟩
  left_inv X := by apply Subtype.ext; simp
  right_inv C := by apply Subtype.ext; simp

/-- Lemma 6, including every quotient isomorphism class. -/
noncomputable def arrayQuotientEquiv (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
    {x : Site D → ℕ // I.Feasible (fun v => (x v : ℚ))} ≃
      ExplicitDivision.Section3.QuotientClasses I.divisorPerm I.targetPerm :=
  (I.arrayCycleEquiv hD hf).trans (I.cycleClassEquiv hf)

end ExplicitDivision.SquareGrid.Intervals
