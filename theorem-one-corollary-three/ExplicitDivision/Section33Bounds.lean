module

public import Mathlib
public import ExplicitDivision.Section33Primes
public import ExplicitDivision.Section3Reduction

@[expose] public section

namespace ExplicitDivision.Section33

open Section3
open scoped BigOperators

/-- A fixed polynomial that absorbs the balanced address search. -/
def scale (n : ℕ) : ℕ := (identifierCount n + 3) ^ 4

theorem scale_ge_two (n : ℕ) : 2 ≤ scale n := by
  unfold scale identifierCount
  calc
    2 ≤ 4 ^ 4 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- The balancing choice bounds the full alphabet power, before counting faces. -/
theorem alphabet_pow_self_le (n : ℕ) : alphabetSize n ^ alphabetSize n ≤ scale n := by
  let u := alphabetSize n
  let t := identifierCount n
  have hu : 3 ≤ u := (alphabetSize_spec n).1
  change u ^ u ≤ (t + 3) ^ 4
  by_cases h : u = 3
  · rw [h]
    exact (by decide : 3 ^ 3 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega) _)
  · have hsmall : (u - 1) ^ (u - 1) < t := by
      by_contra ht
      have hh := alphabetSize_min n (u - 1) (by omega) (by dsimp [t] at *; omega)
      change u ≤ u - 1 at hh
      omega
    have hu' : u ≤ (u - 1) ^ 2 := by
      have he : u - 1 + 1 = u := by omega
      nlinarith
    calc
      u ^ u ≤ ((u - 1) ^ 2) ^ u := Nat.pow_le_pow_left hu' _
      _ = (u - 1) ^ (2 * u) := by rw [pow_mul]
      _ ≤ (u - 1) ^ ((u - 1) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((u - 1) ^ (u - 1)) ^ 4 := by rw [pow_mul]
      _ ≤ (t + 3) ^ 4 := Nat.pow_le_pow_left (by omega) _

theorem Section33Bounds_private_scale_base (n : ℕ) : alphabetSize n ≤ scale n := by
  have hu := (alphabetSize_spec n).1
  calc
    alphabetSize n = alphabetSize n ^ 1 := by simp
    _ ≤ alphabetSize n ^ alphabetSize n := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ scale n := alphabet_pow_self_le n

theorem Section33Bounds_private_pow_bound (n a b : ℕ) (hb : b ≤ alphabetSize n * a) :
    alphabetSize n ^ b ≤ scale n ^ a := by
  have hp := (alphabetSize_spec n).1
  calc
    alphabetSize n ^ b ≤ alphabetSize n ^ (alphabetSize n * a) :=
      Nat.pow_le_pow_right (by omega) hb
    _ = (alphabetSize n ^ alphabetSize n) ^ a := by rw [pow_mul]
    _ ≤ (scale n) ^ a := Nat.pow_le_pow_left (alphabet_pow_self_le _) _

theorem Section33Bounds_private_dimension_le (n : ℕ) : Dimension (digitCount n) ≤ 7 * alphabetSize n := by
  have h := digitCount_le_alphabetSize n
  have hu := (alphabetSize_spec n).1
  unfold Dimension
  omega

theorem prime_label_le (n : ℕ) (i : Axis (digitCount n)) (p : Fin (arity (alphabetSize n) i)) :
    labelPrime i p ≤ alphabetSize n ^ 12 := by
  let u := alphabetSize n
  let g := digitCount n
  have hu : 3 ≤ u := (alphabetSize_spec n).1
  have hg : g ≤ u := digitCount_le_alphabetSize n
  let k := (labelIndex i p : ℕ) + 1
  have hk : k + 1 ≤ 8 * u ^ 2 := by
    have hi := (labelIndex i p).isLt
    change (labelIndex i p : ℕ) < 6 * g * u + 3 at hi
    have hh := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 6 hg)
    dsimp [k]
    nlinarith
  change Nat.nth Nat.Prime k ≤ u ^ 12
  calc
    _ ≤ 16 * (k + 1)^2 := nth_prime_le k
    _ ≤ 16 * (8 * u ^ 2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = 1024 * u ^ 4 := by ring
    _ ≤ u ^ 8 * u ^ 4 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 1024 ≤ 3^8).trans (Nat.pow_le_pow_left hu _)
    _ = u ^ 12 := by rw [← pow_add]

theorem group_card_le (n : ℕ) (j : Fin (Dimension (digitCount n))) :
    ((standardGrid n).groups j).card ≤ alphabetSize n := by
  change (primeGroup _ ((axisNumber _).symm j)).card ≤ _
  rw [primeGroup, Finset.card_image_of_injective _ (labelPrime_injective _),
    Finset.card_univ, Fintype.card_fin]
  cases (axisNumber _).symm j
  · exact (alphabetSize_spec n).1
  · rfl

theorem group_prime_le (n : ℕ) (j : Fin (Dimension (digitCount n))) {p : ℕ}
    (h : p ∈ (standardGrid n).groups j) : p ≤ alphabetSize n ^ 12 := by
  change p ∈ primeGroup _ ((axisNumber _).symm j) at h
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
  exact prime_label_le n _ d

theorem coordinate_product_le (n : ℕ) (j : Fin (Dimension (digitCount n))) :
    (standardGrid n).axisLength j ≤ scale n ^ 12 := by
  let G := standardGrid n
  calc
    G.axisLength j ≤ ∏ _p ∈ G.groups j, alphabetSize n ^ 12 :=
      Finset.prod_le_prod' (fun p hp => group_prime_le _ j hp)
    _ = (alphabetSize n ^ 12) ^ (G.groups j).card := by simp
    _ ≤ scale n ^ 12 := by
      rw [← pow_mul]
      apply Section33Bounds_private_pow_bound
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left 12 (group_card_le n j)

theorem face_length_le (n : ℕ) (e : (standardGrid n).Face) :
    (standardGrid n).faceLength e ≤ scale n ^ 84 := by
  let G := standardGrid n
  calc
    G.faceLength e ≤ ∏ _j : Fin (Dimension (digitCount n)), alphabetSize n ^ 12 := by
      apply Finset.prod_le_prod'
      intro j _
      rcases G.label_one_or_mem e j with h | h
      · rw [h]
        exact Nat.succ_le_of_lt (pow_pos (by have := (alphabetSize_spec n).1; omega) _)
      · exact group_prime_le n j h
    _ = (alphabetSize n ^ 12) ^ Dimension (digitCount n) := by simp
    _ ≤ scale n ^ 84 := by
      rw [← pow_mul]
      apply Section33Bounds_private_pow_bound
      have := Nat.mul_le_mul_left 12 (Section33Bounds_private_dimension_le n)
      omega

theorem card_faces_le (n : ℕ) :
    Fintype.card (standardGrid n).Face ≤ scale n ^ 14 := by
  let G := standardGrid n
  let u := alphabetSize n
  have hu : 3 ≤ u := (alphabetSize_spec n).1
  have hU : u + 1 ≤ u ^ 2 := by nlinarith
  calc
    Fintype.card G.Face = ∏ j : Fin (Dimension (digitCount n)),
        (insert 1 (G.groups j)).card := by simp [PrimeGrid.Face, Fintype.card_pi]
    _ ≤ ∏ _j : Fin (Dimension (digitCount n)), (u + 1) := by
      apply Finset.prod_le_prod'
      intro j _
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (group_card_le n j) 1)
    _ = (u + 1) ^ Dimension (digitCount n) := by simp
    _ ≤ (u ^ 2) ^ Dimension (digitCount n) := Nat.pow_le_pow_left hU _
    _ ≤ scale n ^ 14 := by
      rw [← pow_mul]
      exact Section33Bounds_private_pow_bound n _ _ (by have := Section33Bounds_private_dimension_le n; change _ ≤ 7 * u at this; omega)

theorem card_sites_le (n : ℕ) :
    Fintype.card (standardGrid n).Site ≤ scale n ^ 14 := by
  let G := standardGrid n
  have hi : Function.Injective G.siteFace := by
    intro v w h
    funext j
    apply Subtype.ext
    exact congrArg (fun e : G.Face => (e j : ℕ)) h
  exact (Fintype.card_le_of_injective _ hi).trans (card_faces_le n)

theorem Section33Bounds_private_faceWeight_le (n : ℕ) (e : (standardGrid n).Face) (v : (standardGrid n).Site) :
    (standardGrid n).faceWeight e v ≤ scale n ^ 84 := by
  let G := standardGrid n
  calc
    G.faceWeight e v ≤ ∏ _j : Fin (Dimension (digitCount n)), alphabetSize n ^ 12 := by
      apply Finset.prod_le_prod'
      intro j _
      unfold PrimeGrid.localWeight
      split
      · exact group_prime_le n j (v j).2
      · split
        · exact Nat.succ_le_of_lt (pow_pos (by have := (alphabetSize_spec n).1; omega) _)
        · exact Nat.zero_le _
    _ = (alphabetSize n ^ 12) ^ Dimension (digitCount n) := by simp
    _ ≤ scale n ^ 84 := by
      rw [← pow_mul]
      exact Section33Bounds_private_pow_bound n _ _ (by have := Nat.mul_le_mul_left 12 (Section33Bounds_private_dimension_le n); omega)

theorem Section33Bounds_private_capacity_le_one (n : ℕ) (F : List (Triple n)) (v : (standardGrid n).Site) :
    (standardIntervals F).capacity v ≤ 1 := by
  change (standardAddresses n).capacity _ ≤ _
  unfold Addresses.capacity
  split <;> decide

theorem fullWeight_le (n : ℕ) (e : (standardGrid n).Face) :
    (standardAddresses n).fullWeight e ≤ scale n ^ 98 := by
  let a := standardAddresses n
  let G := standardGrid n
  calc
    a.fullWeight e ≤ ∑ _v : G.Site, scale n ^ 84 := by
      apply Finset.sum_le_sum
      intro v _
      exact (Nat.mul_le_mul_left _ (Section33Bounds_private_capacity_le_one n [] v)).trans
        (by simpa using Section33Bounds_private_faceWeight_le n e v)
    _ = Fintype.card G.Site * scale n ^ 84 := by simp
    _ ≤ scale n ^ 14 * scale n ^ 84 := Nat.mul_le_mul_right _ (card_sites_le n)
    _ = scale n ^ 98 := by rw [← pow_add]

theorem bound_intervals (n : ℕ) (F : List (Triple n)) (e : (standardGrid n).Face) :
    (standardIntervals F).lower e ≤ scale n ^ 98 ∧
      (standardIntervals F).upper e ≤ scale n ^ 98 := by
  let I := standardIntervals F
  have h := I.upper_bound e
  change (I.upper e : ℚ) ≤ (standardAddresses n).primeGrid.faceSum e
    (fun v => ((standardAddresses n).capacity ((standardAddresses n).site.symm v) : ℚ)) at h
  rw [← (standardAddresses n).fullWeight_eq] at h
  have hu : I.upper e ≤ (standardAddresses n).fullWeight e := by exact_mod_cast h
  exact ⟨(I.ordered e).trans (hu.trans (fullWeight_le n e)), hu.trans (fullWeight_le n e)⟩

theorem divisor_length_le (n : ℕ) (i : Option (Fin (Dimension (digitCount n)))) :
    (standardGrid n).divisorLength i ≤ scale n ^ 12 := by
  cases i
  · change 2 ≤ scale n ^ 12
    exact (scale_ge_two n).trans
      (by nth_rw 1 [← pow_one (scale n)]; exact Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide))
  · exact coordinate_product_le n _

theorem divisor_length_pos (n : ℕ) (i : Option (Fin (Dimension (digitCount n)))) :
    0 < (standardGrid n).divisorLength i := by
  cases i
  · exact Nat.prime_two.pos
  · exact (standardGrid n).axisLength_pos _

theorem coordinate_count_le (n : ℕ) : Dimension (digitCount n) + 1 ≤ scale n ^ 3 := by
  have hu := (alphabetSize_spec n).1
  have h := Section33Bounds_private_dimension_le n
  have hU := Section33Bounds_private_scale_base n
  have hn' : 7 * alphabetSize n + 1 ≤ alphabetSize n ^ 3 := by
    have hp : 9 ≤ alphabetSize n ^ 2 :=
      (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hu _)
    have hmul := Nat.mul_le_mul_right (alphabetSize n) hp
    rw [← pow_succ] at hmul
    change 9 * alphabetSize n ≤ alphabetSize n ^ 3 at hmul
    omega
  exact (by omega : Dimension (digitCount n) + 1 ≤ 7 * alphabetSize n + 1).trans
    (hn'.trans (Nat.pow_le_pow_left hU _))

theorem divisor_state_count_le (n : ℕ) :
    stateCount (standardGrid n).divisor ≤ scale n ^ 15 := by
  let G := standardGrid n
  have hc := coordinate_count_le n
  rw [← G.divisorOver_nat, PrimeGrid.divisorOver, stateCount_fromCycles]
  simp only [Nat.cast_id, mul_one]
  calc
    _ ≤ ∑ _i : Option (Fin (Dimension (digitCount n))), scale n ^ 12 :=
      Finset.sum_le_sum (fun i _ => divisor_length_le n i)
    _ = (Dimension (digitCount n) + 1) * scale n ^ 12 := by simp
    _ ≤ scale n ^ 3 * scale n ^ 12 := Nat.mul_le_mul_right _ hc
    _ = scale n ^ 15 := by rw [← pow_add]

set_option maxHeartbeats 1000000 in
theorem target_state_count_le (n : ℕ) (F : List (Triple n)) :
    stateCount (standardIntervals F).B ≤ scale n ^ 212 := by
  let G := standardGrid n
  let I := standardIntervals F
  change stateCount I.B ≤ _
  rw [I.stateCount_B_eq ⟨(standardAddresses n).halfArray, standard_half_feasible F⟩]
  have hsum : ∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e) ≤ scale n ^ 196 := by
    calc
      _ ≤ ∑ _e : G.Face, scale n ^ 182 := by
        apply Finset.sum_le_sum
        intro e _
        rw [show (182 : ℕ) = 84 + 98 by decide, pow_add]
        exact Nat.mul_le_mul (face_length_le n e)
          ((Nat.sub_le _ _).trans (bound_intervals n F e).2)
      _ = Fintype.card G.Face * scale n ^ 182 := by simp
      _ ≤ scale n ^ 14 * scale n ^ 182 := Nat.mul_le_mul_right _ (card_faces_le n)
      _ = scale n ^ 196 := by rw [← pow_add]
  change stateCount G.divisor * 2 * _ ≤ _
  calc
    _ ≤ scale n ^ 15 * scale n * scale n ^ 196 :=
      Nat.mul_le_mul (Nat.mul_le_mul (divisor_state_count_le n) (scale_ge_two n)) hsum
    _ = scale n ^ (15 + 1 + 196) := by simp only [pow_add, pow_one]
    _ = scale n ^ 212 := rfl

end ExplicitDivision.Section33
