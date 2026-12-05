module

public import ExplicitDivision.SquareIntervals

@[expose] public section

namespace ExplicitDivision.SquareGrid.Intervals

open scoped BigOperators

variable {D : ℕ} {G : SquareGrid D} (I : G.Intervals)

theorem slack_difference (x : Site D → ℚ) (e : Face D) :
    I.slack x e - I.slack (fun _ => (0:ℚ)) e =
      if Even (freeCount e) then G.faceSum e x else -(G.faceSum e x) := by
  unfold slack
  rw [G.faceSum_zero]
  split <;> ring

theorem signed_axis_difference (x : Site D → ℚ) (e : Face D) (j : Fin D) :
    (∑ k : Fin 3, ((G.prime j)^k.val : ℕ) *
      (I.slack x (update e j k) - I.slack (fun _ => (0:ℚ)) (update e j k))) = 0 := by
  let e₀ := update e j 0
  have hf (k : Fin 2) : freeCount e₀ = freeCount (update e j k.succ) + 1 := by
    have hh := free_fill e₀ j k (update_at e j 0)
    simpa only [e₀,update_twice] using hh
  have hpart := G.faceSum_split e j x
  change G.faceSum e₀ x = _ at hpart
  rw [Fin.sum_univ_succ]
  change ((G.prime j)^0 : ℕ) * (I.slack x e₀ - I.slack (fun _ => (0:ℚ)) e₀) + _ = 0
  simp only [pow_zero,Nat.cast_one,one_mul,slack_difference]
  by_cases he : Even (freeCount e₀)
  · rw [if_pos he]
    have hn (k : Fin 2) : ¬ Even (freeCount (update e j k.succ)) := by
      simpa only [hf k, Nat.even_add_one] using he
    simp only [if_neg (hn _),mul_neg,Finset.sum_neg_distrib]
    linarith
  · rw [if_neg he]
    have hn (k : Fin 2) : Even (freeCount (update e j k.succ)) := by
      simpa only [hf k, Nat.even_add_one, not_not] using he
    simp only [if_pos (hn _)]
    linarith

theorem signed_axis_const (x : Site D → ℚ) (e : Face D) (j : Fin D) :
    (∑ k : Fin 3, ((G.prime j)^k.val : ℕ) * I.slack x (update e j k)) =
      ∑ k : Fin 3, ((G.prime j)^k.val : ℕ) * I.slack (fun _ => (0:ℚ)) (update e j k) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [mul_sub] using I.signed_axis_difference x e j

theorem guard_Y (x : Site D → ℚ) (b : Bool) (e : Face D) :
    G.projection none (I.Y x) (G.period (b,e)) =
      if b then 4*I.width e else 0 := by
  rw [Y,G.project_guard]
  cases b <;> simp [coeff] <;> ring

theorem axis_Y (x : Site D → ℚ) (j : Fin D) (b : Bool) (e : Face D) :
    G.projection (some j) (I.Y x) (G.period (b,update e j 2)) =
      G.projection (some j) (I.Y (fun _ => (0:ℚ))) (G.period (b,update e j 2)) := by
  simp only [Y,G.project_axis,coeff]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    have split_sum (y : Site D → ℚ) :
        (∑ k : Fin 3, ((G.prime j)^k.val : ℕ) *
            (4*(I.width (update e j k)-I.slack y (update e j k)))) =
          (4:ℚ)*((∑ k : Fin 3, ((G.prime j)^k.val : ℕ) * (I.width (update e j k) : ℚ)) -
            ∑ k : Fin 3, ((G.prime j)^k.val : ℕ) * I.slack y (update e j k)) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [split_sum, split_sum, I.signed_axis_const]
  · simpa only [if_true] using I.signed_axis_const x e j

theorem projection_invariant (x : Site D → ℚ) (i : Coordinate D) :
    G.projection i (I.Y x) = G.projection i (I.Y (fun _ => (0:ℚ))) := by
  ext d
  by_cases h : ∃ t, G.period t = d
  · obtain ⟨⟨b,e⟩,rfl⟩ := h
    cases i with
    | none => rw [I.guard_Y,I.guard_Y]
    | some j =>
      by_cases hj : e j = 2
      · have he : update e j 2 = e := by rw [← hj,update_same]
        simpa only [he] using I.axis_Y x j b e
      · simpa only [Y,G.project_axis_other _ j (b,e) hj]
  · have hz (x : Site D → ℚ) : G.projection i (I.Y x) d = 0 := by
      by_contra hn
      exact h (G.project_support i _ _ hn)
    rw [hz,hz]

theorem square_product_invariant (x : Site D → ℚ) :
    multiplyCycles G.divisor (I.Y x) =
      multiplyCycles G.divisor (I.Y (fun _ => (0:ℚ))) := by
  ext d
  simp only [Y,G.divisor_assemble_at]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun Z : CycleSum ℚ => Z d) (I.projection_invariant x i)

theorem Y_zero_coeff {R : Type*} [Ring R] (x : Site D → R) :
    I.Y x 0 = 0 := G.assemble_zero _

theorem faceSum_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (e : Face D) (x : Site D → R) :
    f (G.faceSum e x) = G.faceSum e (fun v => f (x v)) := by
  simp [faceSum,map_sum]

theorem Y_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : Site D → R) :
    mapCoeffs f (I.Y x) = I.Y (fun v => f (x v)) := by
  classical
  unfold Y assemble
  rw [mapCoeffs_fromCycles]
  congr 1
  funext t
  rcases t with ⟨b,e⟩
  cases b <;> simp [coeff,width,slack] <;> split <;>
    simp [faceSum_map (G := G) f, show f (4:R) = 4 by exact map_ofNat f 4]

theorem divisor_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    mapCoeffs f (G.divisor (R := R)) = G.divisor := by
  simp [divisor,mapCoeffs_fromCycles]

theorem multiply_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (X Y : CycleSum R) :
    mapCoeffs f (multiplyCycles X Y) =
      multiplyCycles (mapCoeffs f X) (mapCoeffs f Y) := by
  ext d
  rw [mapCoeffs_apply,multiplyCycles_apply,multiplyCycles_apply,productCoeff_mapCoeffs f hf]

noncomputable def signedTarget : CycleSum ℤ :=
  multiplyCycles G.divisor (I.Y (fun _ => (0:ℤ)))

noncomputable def asNatural (Z : CycleSum ℤ) : CycleSum ℕ :=
  Finsupp.mapRange Int.toNat (by decide) Z

theorem asNatural_apply (Z : CycleSum ℤ) (k : ℕ) : asNatural Z k = (Z k).toNat := rfl

theorem asNatural_cast (Z : CycleSum ℤ) (h : ∀ k, 0 ≤ Z k) :
    mapCoeffs (Nat.castRingHom ℚ) (asNatural Z) = mapCoeffs (Int.castRingHom ℚ) Z := by
  ext k
  simp only [mapCoeffs_apply,asNatural_apply]
  change ((Z k).toNat : ℚ) = (Z k : ℚ)
  exact_mod_cast Int.toNat_of_nonneg (h k)

noncomputable def target : CycleSum ℕ := asNatural I.signedTarget

theorem signedTarget_cast :
    mapCoeffs (Int.castRingHom ℚ) I.signedTarget =
      multiplyCycles G.divisor (I.Y (fun _ => (0:ℚ))) := by
  rw [signedTarget,multiply_map _ Int.cast_injective,divisor_map,I.Y_map]
  simp

theorem target_cast (hf : ∃ x, I.Feasible x) :
    mapCoeffs (Nat.castRingHom ℚ) I.target =
      multiplyCycles G.divisor (I.Y (fun _ => (0:ℚ))) := by
  rw [target,asNatural_cast,I.signedTarget_cast]
  intro k
  obtain ⟨x,hx⟩ := hf
  have h : 0 ≤ (I.signedTarget k : ℚ) := by
    change 0 ≤ mapCoeffs (Int.castRingHom ℚ) I.signedTarget k
    rw [I.signedTarget_cast,← I.square_product_invariant x,multiplyCycles_apply]
    apply productCoeff_nonnegative
    · intro a
      rw [divisor,fromCycles_apply]
      exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact (I.feasible_iff_nonnegative_Y x).mp hx
  exact_mod_cast h

theorem target_invariant (hf : ∃ x, I.Feasible x) (x : Site D → ℚ) :
    multiplyCycles G.divisor (I.Y x) = mapCoeffs (Nat.castRingHom ℚ) I.target :=
  (I.square_product_invariant x).trans (I.target_cast hf).symm

theorem target_support (hf : ∃ x, I.Feasible x) {d : ℕ} (h : I.target d ≠ 0) :
    ∃ t, G.period t = d := by
  have hq : (I.target d : ℚ) ≠ 0 := by exact_mod_cast h
  change mapCoeffs (Nat.castRingHom ℚ) I.target d ≠ 0 at hq
  rw [I.target_cast hf,Y] at hq
  exact G.divisor_assemble_support _ _ hq

theorem target_zero (hf : ∃ x, I.Feasible x) : I.target 0 = 0 := by
  by_contra h
  obtain ⟨t,ht⟩ := I.target_support hf h
  exact (G.period_pos t).ne' ht

end ExplicitDivision.SquareGrid.Intervals
