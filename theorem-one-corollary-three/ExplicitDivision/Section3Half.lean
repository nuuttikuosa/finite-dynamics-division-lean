module

public import Mathlib
public import ExplicitDivision.Section3Reduction

@[expose] public section

namespace ExplicitDivision.Section3.Addresses

open scoped BigOperators

variable {n u g : ℕ} (a : Addresses n u g)

theorem half_faceSum (e : a.primeGrid.Face) :
    a.primeGrid.faceSum e a.halfArray = (a.fullWeight e : ℚ) / 2 := by
  rw [a.fullWeight_eq, PrimeGrid.faceSum, PrimeGrid.faceSum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by simp [halfArray, div_eq_mul_inv, mul_assoc]

noncomputable def twiceSlack (F : List (Triple n)) (e : a.primeGrid.Face) : ℤ :=
  if Even (a.primeGrid.freeCount e) then (a.fullWeight e : ℤ) - 2 * (a.intervals F).lower e
  else 2 * ((a.intervals F).upper e : ℤ) - a.fullWeight e

theorem cast_twiceSlack (F : List (Triple n)) (e : a.primeGrid.Face) :
    (a.twiceSlack F e : ℚ) = 2 * (a.intervals F).slack a.halfArray e := by
  unfold twiceSlack PrimeGrid.Intervals.slack
  rw [a.half_faceSum]
  split <;> push_cast <;> ring

noncomputable def twiceCoefficient (F : List (Triple n)) (t : a.primeGrid.TaggedFace) : ℤ :=
  if t.1 then a.twiceSlack F t.2 else
  (a.primeGrid.marker : ℤ) * (2 * ((a.intervals F).upper t.2 - ((a.intervals F).lower t.2 : ℤ)) -
    a.twiceSlack F t.2)

theorem cast_twiceCoefficient (F : List (Triple n)) (t : a.primeGrid.TaggedFace) :
    (a.twiceCoefficient F t : ℚ) = 2 * (a.intervals F).coefficients a.halfArray t := by
  unfold twiceCoefficient PrimeGrid.Intervals.coefficients PrimeGrid.Intervals.width
  split
  · exact a.cast_twiceSlack F t.2
  · push_cast
    rw [a.cast_twiceSlack]
    ring

theorem twiceCoefficient_nonnegative (F : List (Triple n)) (t : a.primeGrid.TaggedFace) :
    0 ≤ a.twiceCoefficient F t := by
  have hc := ((a.intervals F).coefficients_nonnegative_iff _).mpr (a.half_feasible F) t
  have h : (0 : ℚ) ≤ (a.twiceCoefficient F t : ℚ) := by
    rw [a.cast_twiceCoefficient]
    positivity
  exact_mod_cast h

/-- Twice the rational cycle multiplicities at the half assignment. -/
noncomputable def halfQuotient (F : List (Triple n)) : CycleSum ℕ :=
  fromCycles Finset.univ a.primeGrid.period fun t => (a.twiceCoefficient F t).toNat

theorem halfQuotient_apply (F : List (Triple n)) (d : ℕ) :
    (a.halfQuotient F d : ℚ) = 2 * (a.intervals F).Y a.halfArray d := by
  unfold halfQuotient PrimeGrid.Intervals.Y PrimeGrid.assemble
  rw [fromCycles_apply, fromCycles_apply, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split
  · have h : ((a.twiceCoefficient F t).toNat : ℤ) = a.twiceCoefficient F t :=
      Int.toNat_of_nonneg (a.twiceCoefficient_nonnegative F t)
    exact (by exact_mod_cast h : ((a.twiceCoefficient F t).toNat : ℚ) =
      (a.twiceCoefficient F t : ℚ)).trans (a.cast_twiceCoefficient F t)
  · simp

theorem halfQuotient_zero (F : List (Triple n)) : a.halfQuotient F 0 = 0 := by
  unfold halfQuotient
  rw [fromCycles_apply]
  exact Finset.sum_eq_zero fun t _ => if_neg (a.primeGrid.period_pos t).ne'

theorem halfQuotient_double (F : List (Triple n)) :
    multiplyCycles a.primeGrid.divisor (a.halfQuotient F) =
      (a.intervals F).B + (a.intervals F).B := by
  let G := a.primeGrid
  let I := a.intervals F
  let X := a.halfQuotient F
  let Y := I.Y a.halfArray
  have hf : ∃ x, I.Feasible x := ⟨_, a.half_feasible F⟩
  have hA : mapCoeffs (Nat.castRingHom ℚ) G.divisor = G.divisorOver ℚ := by
    rw [← G.divisorOver_nat]
    simp [PrimeGrid.divisorOver, mapCoeffs_fromCycles]
  have hcast d : mapCoeffs (Nat.castRingHom ℚ) X d = 2 * Y d := a.halfQuotient_apply F d
  have hs : (mapCoeffs (Nat.castRingHom ℚ) X).support = Y.support := by
    ext d
    simp [Finsupp.mem_support_iff, hcast]
  have hp d : productCoeff (G.divisorOver ℚ) (mapCoeffs (Nat.castRingHom ℚ) X) d =
      2 * productCoeff (G.divisorOver ℚ) Y d := by
    unfold productCoeff
    rw [hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hcast]
    split <;> ring
  ext d
  have h := productCoeff_mapCoeffs (Nat.castRingHom ℚ) Nat.cast_injective G.divisor X d
  rw [hA, hp, I.product_independent, ← I.cast_B hf] at h
  simp only [multiplyCycles_apply, Finsupp.add_apply]
  have he : ((productCoeff G.divisor X d : ℕ) : ℚ) = (I.B d : ℚ) + I.B d := by
    change 2 * (I.B d : ℚ) = ((productCoeff G.divisor X d : ℕ) : ℚ) at h
    linarith
  exact_mod_cast he

end ExplicitDivision.Section3.Addresses
