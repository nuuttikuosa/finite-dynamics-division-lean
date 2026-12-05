module

public import Mathlib
public import ExplicitDivision.Recovery

/-! The exact state count and the upper bound in Lemma 2(c). -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

def stateCount {R : Type*} [Semiring R] (X : CycleSum R) : R :=
  X.sum fun d k => (d : R) * k

theorem stateCount_fromCycles {R I : Type*} [Semiring R]
    (s : Finset I) (len : I → ℕ) (coef : I → R) :
    stateCount (fromCycles s len coef) = ∑ i ∈ s, (len i : R) * coef i := by
  unfold stateCount fromCycles
  rw [← Finsupp.sum_finset_sum_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add])]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.sum_single_index (by simp)

theorem stateCount_mapCoeffs {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (X : CycleSum R) :
    stateCount (mapCoeffs f X) = f (stateCount X) := by
  have hs : (mapCoeffs f X).support = X.support := by
    ext t
    simp only [Finsupp.mem_support_iff, mapCoeffs_apply, ← f.map_zero]
    exact not_congr ⟨fun h => hf h, fun h => congrArg f h⟩
  simp [stateCount, Finsupp.sum, hs]

theorem stateCount_multiply {R : Type*} [CommSemiring R] (A X : CycleSum R) :
    stateCount (multiplyCycles A X) = stateCount A * stateCount X := by
  rw [multiplyCycles, stateCount_fromCycles, Finset.sum_product]
  unfold stateCount Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (a.lcm b : R) * ((a.gcd b : R) * A a * X b) = (a : R) * A a * ((b : R) * X b)
  calc
    _ = ((a.gcd b * a.lcm b : ℕ) : R) * (A a * X b) := by push_cast; ring
    _ = _ := by rw [Nat.gcd_mul_lcm, Nat.cast_mul]; ring

namespace PrimeGrid

variable {D : ℕ} (G : PrimeGrid D)

/-- Each coordinate independently keeps its site label or becomes free. -/
noncomputable def facesAboveEquiv (v : G.Site) :
    (Fin D → Bool) ≃ {e : G.Face // G.Extends v e} where
  toFun b := ⟨fun j => if b j then G.siteFace v j else G.unspecified j, by
    intro j h
    cases hb : b j
    · exact (h (by simp [hb, unspecified])).elim
    · simp [hb, siteFace]⟩
  invFun e := fun j => decide ((e.1 j : ℕ) ≠ 1)
  left_inv b := by
    funext j
    cases hb : b j <;> simp [hb, unspecified, siteFace, G.group_label_ne_one (v j)]
  right_inv e := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    by_cases h : (e.1 j : ℕ) = 1
    · simp [h, unspecified]
    · simp [siteFace, e.2 j h, G.group_label_ne_one (v j)]

open scoped Classical in
theorem card_facesAbove (v : G.Site) :
    Fintype.card {e : G.Face // G.Extends v e} = 2 ^ D := by
  classical
  rw [← Fintype.card_congr (G.facesAboveEquiv v)]
  simp [Fintype.card_pi]

theorem sum_weighted_capacities (κ : G.Site → ℕ) :
    (∑ e : G.Face, (G.faceLength e : ℚ) * G.faceSum e (fun v => κ v)) =
      (2 ^ D : ℚ) * ∑ v : G.Site, (G.faceLength (G.siteFace v) : ℚ) * (κ v : ℚ) := by
  classical
  simp only [faceSum, Finset.mul_sum, ← mul_assoc, ← Nat.cast_mul, G.length_mul_faceWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, Nat.cast_ite, Nat.cast_zero, zero_mul]
  rw [← Finset.sum_filter]
  have hc : (Finset.univ.filter fun e : G.Face => G.Extends v e).card = 2 ^ D := by
    simpa only [Fintype.card_subtype] using G.card_facesAbove v
  rw [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat]

namespace Intervals

variable {G : PrimeGrid D} (I : G.Intervals)

theorem stateCount_Y (x : G.Site → ℚ) :
    stateCount (I.Y x) = (G.marker : ℚ) *
      ∑ e : G.Face, (G.faceLength e : ℚ) * I.width e := by
  rw [Y, assemble, stateCount_fromCycles, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [period, tagFactor, coefficients]
  ring

/-- The exact identity from Lemma 2(c), in natural numbers. -/
theorem stateCount_B_eq (hf : ∃ x, I.Feasible x) :
    stateCount I.B = stateCount G.divisor * G.marker *
      ∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e) := by
  have hB : mapCoeffs (Nat.castRingHom ℚ) I.B =
      multiplyCycles (G.divisorOver ℚ) (I.Y 0) := by
    ext n
    exact (I.cast_B hf n).trans (multiplyCycles_apply _ _ _).symm
  have hA : mapCoeffs (Nat.castRingHom ℚ) G.divisor = G.divisorOver ℚ := by
    rw [← G.divisorOver_nat]
    simp [divisorOver, mapCoeffs_fromCycles]
  have h := congrArg stateCount hB
  rw [stateCount_mapCoeffs _ Nat.cast_injective, stateCount_multiply, I.stateCount_Y,
    ← hA, stateCount_mapCoeffs _ Nat.cast_injective, ← mul_assoc] at h
  have hsum : (∑ e : G.Face, (G.faceLength e : ℚ) * I.width e) =
      ((∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (I.ordered _)]
    rfl
  rw [hsum] at h
  apply (Nat.cast_injective (R := ℚ))
  push_cast at h ⊢
  exact h

/-- The upper bound from Lemma 2(c). Each site is counted in 2^D faces. -/
theorem stateCount_B_le (hf : ∃ x, I.Feasible x) :
    stateCount I.B ≤ stateCount G.divisor * G.marker * 2 ^ D *
      ∑ v : G.Site, G.faceLength (G.siteFace v) * I.capacity v := by
  rw [I.stateCount_B_eq hf, mul_assoc (stateCount G.divisor * G.marker)]
  apply Nat.mul_le_mul_left
  have hw (e : G.Face) : I.width e ≤ G.faceSum e (fun v => I.capacity v) := by
    unfold width
    have h : (0 : ℚ) ≤ (I.lower e : ℚ) := by exact_mod_cast Nat.zero_le (I.lower e)
    linarith [I.upper_bound e]
  have h := calc
    (∑ e : G.Face, (G.faceLength e : ℚ) * I.width e)
      ≤ ∑ e : G.Face, (G.faceLength e : ℚ) * G.faceSum e (fun v => I.capacity v) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hw e) (by exact_mod_cast Nat.zero_le _)
    _ = _ := G.sum_weighted_capacities I.capacity
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast [Nat.cast_sub (I.ordered _)]
  exact h

end Intervals
end PrimeGrid
end ExplicitDivision
