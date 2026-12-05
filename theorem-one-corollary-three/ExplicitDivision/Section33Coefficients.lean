module

public import Mathlib
public import ExplicitDivision.Section33Bounds

@[expose] public section

namespace ExplicitDivision.Section33

open Section3
open scoped BigOperators

set_option maxHeartbeats 600000

/-- The signed input coefficients at the zero array, with executable parity. -/
def zeroMultiplier (marker free lo hi : ℕ) (tag : Bool) : ℤ :=
  if Even free then
    if tag then -(lo : ℤ) else (marker : ℤ) * hi
  else
    if tag then (hi : ℤ) else -(marker : ℤ) * lo

theorem cast_zeroMultiplier {D : ℕ} {G : PrimeGrid D} (I : G.Intervals) (t : G.TaggedFace) :
    (zeroMultiplier G.marker (G.freeCount t.2) (I.lower t.2) (I.upper t.2) t.1 : ℚ) =
      I.coefficients 0 t := by
  rcases t with ⟨b, e⟩
  have hz : G.faceSum e (0 : G.Site → ℚ) = 0 := by simp [PrimeGrid.faceSum]
  by_cases he : Even (G.freeCount e) <;> cases b <;>
    simp [zeroMultiplier, PrimeGrid.Intervals.coefficients, PrimeGrid.Intervals.slack,
      PrimeGrid.Intervals.width, hz, he]

theorem zero_coefficient_le (n : ℕ) (F : List (Triple n)) (t : (standardGrid n).TaggedFace) :
    |(standardIntervals F).coefficients 0 t| ≤ (scale n : ℚ) ^ 99 := by
  let G := standardGrid n
  let I := standardIntervals F
  have hlo : (I.lower t.2 : ℚ) ≤ (scale n : ℚ) ^ 98 := by
    exact_mod_cast (bound_intervals n F t.2).1
  have hhi : (I.upper t.2 : ℚ) ≤ (scale n : ℚ) ^ 98 := by
    exact_mod_cast (bound_intervals n F t.2).2
  have hs : (2 : ℚ) ≤ scale n := by exact_mod_cast scale_ge_two n
  have hmul (x : ℕ) (h : (x : ℚ) ≤ (scale n : ℚ) ^ 98) :
      2 * (x : ℚ) ≤ (scale n : ℚ) ^ 99 := by
    calc
      _ ≤ (scale n : ℚ) * (scale n : ℚ) ^ 98 :=
        mul_le_mul hs h (Nat.cast_nonneg x) ((by norm_num : (0 : ℚ) ≤ 2).trans hs)
      _ = _ := (pow_succ' (scale n : ℚ) 98).symm
  have hsingle (x : ℕ) (h : (x : ℚ) ≤ (scale n : ℚ) ^ 98) :
      (x : ℚ) ≤ (scale n : ℚ) ^ 99 := by
    have hz : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    exact (by linarith : (x : ℚ) ≤ 2 * (x : ℚ)).trans (hmul x h)
  change |I.coefficients 0 t| ≤ _
  rw [← cast_zeroMultiplier]
  rcases t with ⟨b, e⟩
  change (I.lower e : ℚ) ≤ _ at hlo
  change (I.upper e : ℚ) ≤ _ at hhi
  have hmark : G.marker = 2 := rfl
  have hL : |(I.lower e : ℚ)| = (I.lower e : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hH : |(I.upper e : ℚ)| = (I.upper e : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  change |(zeroMultiplier G.marker (G.freeCount e) (I.lower e) (I.upper e) b : ℚ)| ≤ _
  rw [hmark]
  by_cases he : Even (G.freeCount e) <;> cases b <;>
    simp only [zeroMultiplier, he, if_true, if_false, Bool.false_eq_true, Int.cast_neg,
      Int.cast_mul, Int.cast_natCast, abs_neg, abs_mul, hL, hH]
  · exact hmul _ hhi
  · exact hsingle _ hlo
  · exact hmul _ hlo
  · exact hsingle _ hhi

theorem tagged_period_le (n : ℕ) (t : (standardGrid n).TaggedFace) :
    (standardGrid n).period t ≤ scale n ^ 85 := by
  let G := standardGrid n
  have ht : G.tagFactor t.1 ≤ scale n := by
    cases t.1 <;> simp only [PrimeGrid.tagFactor, Bool.false_eq_true, if_false, if_true]
    · have := scale_ge_two n
      omega
    · exact scale_ge_two n
  calc
    G.period t ≤ scale n * scale n ^ 84 := Nat.mul_le_mul ht (face_length_le n t.2)
    _ = _ :=
      (pow_succ' (scale n) _).symm

theorem output_period_le (n : ℕ) (i : Option (Fin (Dimension (digitCount n))))
    (t : (standardGrid n).TaggedFace) :
    ((standardGrid n).divisorLength i).lcm ((standardGrid n).period t) ≤ scale n ^ 97 := by
  calc
    _ ≤ (standardGrid n).divisorLength i * (standardGrid n).period t :=
      Nat.le_of_dvd (Nat.mul_pos (by
        cases i
        · exact Nat.prime_two.pos
        · exact (standardGrid n).axisLength_pos _) ((standardGrid n).period_pos t))
        (Nat.lcm_dvd_mul _ _)
    _ ≤ scale n ^ 12 * scale n ^ 85 :=
      Nat.mul_le_mul (divisor_length_le n i) (tagged_period_le n t)
    _ = _ := by rw [← pow_add]

abbrev TermIndex (n : ℕ) :=
  Option (Fin (Dimension (digitCount n))) × (standardGrid n).TaggedFace

noncomputable def targetTerm (n : ℕ) (F : List (Triple n)) (d : ℕ) (t : TermIndex n) : ℚ :=
  (pairCoeff ((standardGrid n).divisorLength t.1) ((standardGrid n).period t.2) d : ℚ) *
    (standardIntervals F).coefficients 0 t.2

theorem Section33Coefficients_private_targetTerm_le (n : ℕ) (F : List (Triple n)) (d : ℕ) (t : TermIndex n) :
    |targetTerm n F d t| ≤ (scale n : ℚ) ^ 111 := by
  have hg : pairCoeff ((standardGrid n).divisorLength t.1)
      ((standardGrid n).period t.2) d ≤ scale n ^ 12 := by
    unfold pairCoeff
    split
    · exact (Nat.gcd_le_left _ (divisor_length_pos n t.1)).trans (divisor_length_le n _)
    · exact Nat.zero_le _
  rw [targetTerm, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [show (111 : ℕ) = 12 + 99 by decide, pow_add]
  have hgQ := (Nat.cast_le (α := ℚ)).mpr hg
  rw [Nat.cast_pow] at hgQ
  exact mul_le_mul hgQ (zero_coefficient_le n F t.2) (abs_nonneg _) (Nat.cast_nonneg _)

/-- Bounds every partial signed accumulation, as well as the final coefficient. -/
theorem partial_target_coefficient_le (n : ℕ) (F : List (Triple n)) (d : ℕ)
    (s : Finset (TermIndex n)) :
    |∑ t ∈ s, targetTerm n F d t| ≤ (scale n : ℚ) ^ 129 := by
  have hc : s.card ≤ scale n ^ 18 := by
    refine (Finset.card_le_univ _).trans ?_
    have hT : Fintype.card (standardGrid n).TaggedFace ≤ scale n ^ 15 := by
      calc
        Fintype.card (standardGrid n).TaggedFace = 2 * Fintype.card (standardGrid n).Face := by
          simp [PrimeGrid.TaggedFace]
        _ ≤ scale n * scale n ^ 14 := Nat.mul_le_mul (scale_ge_two n) (card_faces_le n)
        _ = _ := (pow_succ' (scale n) 14).symm
    change Fintype.card (Option (Fin (Dimension (digitCount n))) × (standardGrid n).TaggedFace) ≤ _
    rw [Fintype.card_prod]
    have hO : Fintype.card (Option (Fin (Dimension (digitCount n)))) ≤ scale n ^ 3 := by
      simp only [Fintype.card_option, Fintype.card_fin]
      exact coordinate_count_le n
    exact (Nat.mul_le_mul hO hT).trans (by rw [← pow_add])
  calc
    _ ≤ ∑ t ∈ s, |targetTerm n F d t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s, (scale n : ℚ) ^ 111 :=
      Finset.sum_le_sum (fun t _ => Section33Coefficients_private_targetTerm_le n F d t)
    _ = (s.card : ℚ) * (scale n : ℚ) ^ 111 := by simp
    _ ≤ (scale n : ℚ) ^ 18 * (scale n : ℚ) ^ 111 :=
      mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℚ)).mpr hc)
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [← pow_add]

theorem signed_target_coefficient_le (n : ℕ) (F : List (Triple n)) (d : ℕ) :
    |((standardIntervals F).signedTarget d : ℚ)| ≤ (scale n : ℚ) ^ 129 := by
  let I := standardIntervals F
  rw [I.cast_signedTarget, PrimeGrid.Intervals.target, PrimeGrid.Intervals.Y,
    PrimeGrid.assemble, PrimeGrid.divisorOver, productCoeff_fromCycles]
  simp only [mul_one]
  simpa only [targetTerm, Fintype.sum_prod_type] using
    partial_target_coefficient_le n F d Finset.univ

end ExplicitDivision.Section33
