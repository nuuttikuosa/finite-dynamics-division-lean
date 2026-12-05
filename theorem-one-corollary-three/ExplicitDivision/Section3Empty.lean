module

public import Mathlib
public import ExplicitDivision.Section3Formula

@[expose] public section

namespace ExplicitDivision.Section3

open FinitePermutation
open scoped BigOperators

noncomputable section

abbrev QuotientClasses (A B : FinitePermutation) :=
  {C : IsoClass // classProduct (classOf A) C = classOf B}

def cycle (d : ℕ) : CycleSum ℕ := Finsupp.single d 1

def emptyConjunctionA : FinitePermutation := ofCycles (cycle 2)
def emptyConjunctionB : FinitePermutation := ofCycles (cycle 2)
def emptyClauseA : FinitePermutation := ofCycles (cycle 2 + cycle 3)
def emptyClauseB : FinitePermutation := ofCycles (cycle 2 + Finsupp.single 6 3)

theorem classEquation_iff (A B : CycleSum ℕ) (hA : A 0 = 0) (hB : B 0 = 0) (C : IsoClass) :
    classProduct (classOf (ofCycles A)) C = classOf (ofCycles B) ↔
      multiplyCycles A (classEquiv C).val = B := by
  constructor
  · intro h
    simpa [cycles_ofCycles _ hA, cycles_ofCycles _ hB] using
      congrArg (fun D => (classEquiv D).val) h
  · intro h
    apply classEquiv.injective
    apply Subtype.ext
    simpa [cycles_ofCycles _ hA, cycles_ofCycles _ hB] using h

theorem Section3Empty_private_product_add_left (A B X : CycleSum ℕ) (d : ℕ) :
    productCoeff (A + B) X d = productCoeff A X d + productCoeff B X d := by
  simp only [productCoeff_sum]
  exact Finsupp.sum_add_index (fun _ => by simp)
    (fun _ _ _ => by simp [mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib])

theorem Section3Empty_private_cycle_two_coeff_two (X : CycleSum ℕ) :
    productCoeff (cycle 2) X 2 = X 1 + 2 * X 2 := by
  classical
  rw [productCoeff_sum, cycle, Finsupp.sum_single_index (by simp)]
  simp only [mul_one]
  unfold Finsupp.sum
  have hp (b : ℕ) : (pairCoeff 2 b 2 : ℕ) =
      (if b = 1 then 1 else 0) + (if b = 2 then 2 else 0) := by
    by_cases h : (2 : ℕ).lcm b = 2
    · have hdiv : b ∣ 2 := h ▸ Nat.dvd_lcm_right 2 b
      have hle : b ≤ 2 := Nat.le_of_dvd (by decide) hdiv
      have hb : b ≠ 0 := by
        intro he
        subst b
        simp at h
      have hh : b = 1 ∨ b = 2 := by omega
      rcases hh with rfl | rfl <;> decide
    · have h1 : b ≠ 1 := by
        intro e
        subst b
        exact h (by decide)
      have h2 : b ≠ 2 := by
        intro e
        subst b
        exact h (by decide)
      simp [pairCoeff, h, h1, h2]
  simp only [Nat.cast_id, hp, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split <;> split <;> simp_all

theorem Section3Empty_private_cycle_three_coeff_two (X : CycleSum ℕ) :
    productCoeff (cycle 3) X 2 = 0 := by
  rw [productCoeff_sum, cycle, Finsupp.sum_single_index (by simp)]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro b _
  have hn : (3 : ℕ).lcm b ≠ 2 := by
    intro he
    have hd : 3 ∣ 2 := he ▸ Nat.dvd_lcm_left 3 b
    exact (by decide : ¬ 3 ∣ 2) hd
  simp [pairCoeff, hn]

theorem Section3Empty_private_cycle_mul_one (a : ℕ) :
    multiplyCycles (cycle a) (cycle 1) = cycle a := by
  ext d
  rw [multiplyCycles_apply, productCoeff_sum, cycle,
    Finsupp.sum_single_index (by simp [Finsupp.sum])]
  unfold cycle
  rw [Finsupp.sum_single_index (by simp)]
  simp [pairCoeff, Finsupp.single_apply]

theorem emptyClause_no_quotient (C : QuotientClasses emptyClauseA emptyClauseB) : False := by
  have he := (classEquation_iff _ _ (by simp [cycle])
    (by simp [cycle]) C.1).mp C.2
  let X := (classEquiv C.1).val
  have hc : ∀ d, productCoeff (cycle 2 + cycle 3) X d =
      (cycle 2 + Finsupp.single 6 3 : CycleSum ℕ) d := by
    intro d
    rw [← multiplyCycles_apply]
    exact congrArg (fun Z : CycleSum ℕ => Z d) he
  have hx : X 1 = 0 := by
    by_contra hn
    have ho := productCoeff_pos_of_pair (A := cycle 2 + cycle 3)
      (a := 3) (b := 1) (by decide) (by simp [cycle]) (Nat.pos_of_ne_zero hn)
    change 0 < productCoeff (cycle 2 + cycle 3) X 3 at ho
    rw [hc 3] at ho
    simp [cycle] at ho
  have h2 := hc 2
  rw [Section3Empty_private_product_add_left, Section3Empty_private_cycle_two_coeff_two, Section3Empty_private_cycle_three_coeff_two, hx] at h2
  simp [cycle] at h2

def emptyConjunctionQuotient : QuotientClasses emptyConjunctionA emptyConjunctionB :=
  ⟨classOf (ofCycles (cycle 1)), by
    apply (classEquation_iff _ _ (by simp [cycle])
      (by simp [cycle]) _).mpr
    rw [classEquiv_classOf, cycles_ofCycles _ (by simp [cycle])]
    exact Section3Empty_private_cycle_mul_one 2⟩

theorem emptyConjunction_unique (C : QuotientClasses emptyConjunctionA emptyConjunctionB) :
    C = emptyConjunctionQuotient := by
  have he := (classEquation_iff _ _ (by simp [cycle])
    (by simp [cycle]) C.1).mp C.2
  let X := (classEquiv C.1).val
  have hsz := congrArg stateCount he
  rw [stateCount_multiply] at hsz
  have hk : stateCount (cycle 2) = 2 := by
    rw [stateCount, cycle, Finsupp.sum_single_index (by simp)]
    simp
  rw [hk] at hsz
  have hstate : stateCount X = 1 := by change 2 * stateCount X = 2 at hsz; omega
  have h2 := congrArg (fun Z : CycleSum ℕ => Z 2) he
  change multiplyCycles (cycle 2) X 2 = cycle 2 2 at h2
  rw [multiplyCycles_apply, Section3Empty_private_cycle_two_coeff_two] at h2
  simp [cycle] at h2
  have hx1 : X 1 = 1 := by omega
  have hx0 : X 0 = 0 := (classEquiv C.1).2
  have hX : X = cycle 1 := by
    ext d
    by_cases hd : d = 1
    · subst d
      simpa [cycle] using hx1
    by_cases he : d = 0
    · subst d
      simpa [cycle] using hx0
    have hzero : X d = 0 := by
      by_contra hn
      have hle : d * X d ≤ stateCount X :=
        Finset.single_le_sum (f := fun b => b * X b) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hn)
      have hpos : 2 ≤ d := by omega
      have hcopy : 1 ≤ X d := by omega
      have := Nat.mul_le_mul hpos hcopy
      omega
    simp [hzero, cycle, Ne.symm hd]
  apply Subtype.ext
  apply classEquiv.injective
  apply Subtype.ext
  change X = (ofCycles (cycle 1)).cycles
  rw [cycles_ofCycles _ (by simp [cycle]), hX]

theorem Section3Empty_private_product_add_right (A X Y : CycleSum ℕ) (d : ℕ) :
    productCoeff A (X + Y) d = productCoeff A X d + productCoeff A Y d := by
  simp only [productCoeff_sum, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add])

theorem Section3Empty_private_single_product (a c b e d : ℕ) :
    productCoeff (Finsupp.single a c) (Finsupp.single b e) d = pairCoeff a b d * c * e := by
  rw [productCoeff_sum, Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp), Nat.cast_id]

theorem emptyClause_double :
    multiplyCycles (cycle 2 + cycle 3) (cycle 2 + cycle 6) =
      (cycle 2 + Finsupp.single 6 3) + (cycle 2 + Finsupp.single 6 3) := by
  ext d
  rw [multiplyCycles_apply, Section3Empty_private_product_add_left, Section3Empty_private_product_add_right, Section3Empty_private_product_add_right]
  simp only [cycle, Section3Empty_private_single_product, mul_one, Finsupp.add_apply, Finsupp.single_apply, pairCoeff]
  have h26 : Nat.lcm 2 6 = 6 := by decide
  have h32 : Nat.lcm 3 2 = 6 := by decide
  have h36 : Nat.lcm 3 6 = 6 := by decide
  by_cases h2 : d = 2
  · subst d
    decide
  by_cases h6 : d = 6
  · subst d
    decide
  simp [h26, h32, h36, Ne.symm h2, Ne.symm h6]

theorem finite_map_bijective_of_product {A B : FinitePermutation} (hA : Nonempty A.State)
    {S : Type*} [Finite S] (f : S → S) (e : A.State × S ≃ B.State)
    (he : ∀ p : A.State × S, e (A.next p.1, f p.2) = B.next (e p)) :
    Function.Bijective f := by
  obtain ⟨a⟩ := hA
  have hinj : Function.Injective f := by
    intro s t h
    have hh : e (A.next a, f s) = e (A.next a, f t) := by rw [h]
    rw [he (a, s), he (a, t)] at hh
    exact congrArg Prod.snd (e.injective (B.next.injective hh))
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

end
end ExplicitDivision.Section3
