module

public import Mathlib
public import ExplicitDivision.PermutationClasses
public import ExplicitDivision.GeneralLemmaTwo

/-! Lemma 2 in terms of actual permutation classes and state sets. -/

@[expose] public section

namespace ExplicitDivision.PrimeGrid

open FinitePermutation
open scoped BigOperators

variable {D : ℕ} (G : PrimeGrid D)

def asCoprime : CoprimeGrid D where
  axisLength := G.axisLength
  axis_gt_one j := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (G.groupSize j)
    exact (G.groupPrime j p hp).one_lt.trans_le
      (Nat.le_of_dvd (G.axisLength_pos j) (G.prime_dvd_axis hp))
  axes_coprime := by
    intro j k hjk
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (G.groupPrime j p hp).coprime_iff_not_dvd.mpr (G.avoids_other_axis hjk hp)
  groups := G.groups
  groups_nonempty j := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (G.groupSize j)
    exact ⟨p, hp⟩
  label_gt_one j p hp := (G.groupPrime j p hp).one_lt
  label_dvd j p hp := G.prime_dvd_axis hp
  marker := G.marker
  marker_gt_one := G.markerPrime.one_lt
  marker_coprime_axis j := G.marker_coprime_axis j


theorem divisor_zero_length : G.divisor 0 = 0 := by
  rw [← G.divisorOver_nat, divisorOver, fromCycles_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  cases i with
  | none => exact G.markerPrime.ne_zero
  | some j => exact (G.axisLength_pos j).ne'

noncomputable def divisorPerm : FinitePermutation := ofCycles G.divisor

theorem divisorPerm_nonempty : Nonempty G.divisorPerm.State :=
  ofCycles_nonempty _ G.markerPrime.pos G.marker_in_divisor

@[simp] theorem divisorPerm_cycles : G.divisorPerm.cycles = G.divisor :=
  cycles_ofCycles _ G.divisor_zero_length

namespace Intervals

variable {G : PrimeGrid D} (I : G.Intervals)

def asCoprime : G.asCoprime.Intervals where
  capacity := I.capacity
  lower := I.lower
  upper := I.upper
  ordered := I.ordered
  upper_bound := I.upper_bound
  lower_site := I.lower_site
  upper_site := I.upper_site


noncomputable def targetPerm : FinitePermutation := ofCycles I.B

theorem target_zero_length (hf : ∃ x, I.Feasible x) : I.B 0 = 0 := by
  by_contra hn
  have hd := (I.B_support hf 0 (Nat.pos_of_ne_zero hn)).1
  have hpos : 0 < G.ambientLength :=
    Nat.mul_pos G.markerPrime.pos (Finset.prod_pos fun j _ => G.axisLength_pos j)
  exact hpos.ne' (zero_dvd_iff.mp hd)

@[simp] theorem targetPerm_cycles (hf : ∃ x, I.Feasible x) :
    I.targetPerm.cycles = I.B := cycles_ofCycles _ (I.target_zero_length hf)

/-- Lemma 2(a), with the target represented by a finite permutation. -/
theorem targetPerm_product (hf : ∃ x, I.Feasible x) (x : G.Site → ℚ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (I.Y x) n = (I.targetPerm.cycles n : ℚ) := by
  rw [I.product_independent, I.targetPerm_cycles hf, I.cast_B hf]

theorem targetPerm_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    Nonempty I.targetPerm.State := by
  obtain ⟨n, hn⟩ := I.B_nonempty hf hc
  have hlen : 0 < n := by
    by_contra h
    have he : n = 0 := by omega
    subst n
    simp [I.target_zero_length hf] at hn
  exact ofCycles_nonempty _ hlen hn

theorem LemmaTwo_private_quotient_zero_length (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) : X 0 = 0 := by
  by_contra hn
  have hp := productCoeff_pos_of_pair G.markerPrime.pos G.marker_in_divisor (Nat.pos_of_ne_zero hn)
  rw [Nat.lcm_zero_right, hX, I.target_zero_length hf] at hp
  omega

theorem LemmaTwo_private_class_quotient_iff (hf : ∃ x, I.Feasible x) (C : IsoClass) :
    classProduct (classOf G.divisorPerm) C = classOf I.targetPerm ↔
      ∀ n, productCoeff G.divisor (classEquiv C).val n = I.B n := by
  constructor
  · intro h n
    have he := congrArg (fun Q => (classEquiv Q).val) h
    simp only [classEquiv_classProduct, classEquiv_classOf, G.divisorPerm_cycles,
      I.targetPerm_cycles hf] at he
    rw [← multiplyCycles_apply, he]
  · intro h
    apply classEquiv.injective
    apply Subtype.ext
    simp only [classEquiv_classProduct, classEquiv_classOf, G.divisorPerm_cycles,
      I.targetPerm_cycles hf]
    ext n
    rw [multiplyCycles_apply, h]

noncomputable def LemmaTwo_private_quotientClassEquiv (hf : ∃ x, I.Feasible x) :
    {X : CycleSum ℕ // ∀ n, productCoeff G.divisor X n = I.B n} ≃
    {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} where
  toFun X := by
    let c : {X : CycleSum ℕ // validCycles X} := ⟨X.1, I.LemmaTwo_private_quotient_zero_length hf X.2⟩
    refine ⟨classEquiv.symm c, (I.LemmaTwo_private_class_quotient_iff hf _).mpr ?_⟩
    rw [classEquiv.apply_symm_apply]
    exact X.2
  invFun C := ⟨(classEquiv C.1).val, (I.LemmaTwo_private_class_quotient_iff hf C.1).mp C.2⟩
  left_inv X := by
    apply Subtype.ext
    change (classEquiv (classEquiv.symm ⟨X.1, _⟩)).val = _
    rw [classEquiv.apply_symm_apply]
  right_inv C := Subtype.ext (classEquiv.symm_apply_apply C.1)

/-- Lemma 2(b), with quotient isomorphism classes of finite permutations. -/
noncomputable def arrayQuotientClassEquiv (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x) :
    {x : G.Site → ℕ // I.Feasible (fun v => x v)} ≃
    {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} :=
  I.asCoprime.arrayQuotientClassEquiv (by omega) hf

/-- The class equation means isomorphism of the actual synchronous product. -/
theorem quotient_perm_iff (Q : FinitePermutation) :
    classProduct (classOf G.divisorPerm) (classOf Q) = classOf I.targetPerm ↔
      Nonempty (Iso (G.divisorPerm.prod Q) I.targetPerm) := by
  rw [classProduct_classOf, classOf_eq_iff]

theorem quotientPerm_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v)
    {Q : FinitePermutation} (h : Nonempty (Iso (G.divisorPerm.prod Q) I.targetPerm)) :
    Nonempty Q.State := by
  obtain ⟨e⟩ := h
  obtain ⟨b⟩ := I.targetPerm_nonempty hf hc
  exact ⟨(e.equiv.symm b).2⟩

/-- The permutation model includes every quotient because a map whose
synchronous product with A is isomorphic to B is itself bijective. -/
theorem quotient_map_bijective {S : Type*} (g : S → S)
    (e : G.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : G.divisorPerm.State × S,
      e (G.divisorPerm.next p.1, g p.2) = I.targetPerm.next (e p)) :
    Function.Bijective g := by
  have hprod : Function.Bijective (fun p : G.divisorPerm.State × S =>
      (G.divisorPerm.next p.1, g p.2)) := by
    have h : (fun p : G.divisorPerm.State × S => (G.divisorPerm.next p.1, g p.2)) =
        fun p => e.symm (I.targetPerm.next (e p)) := by
      funext p
      rw [← he p, e.symm_apply_apply]
    rw [h]
    exact e.symm.bijective.comp (I.targetPerm.next.bijective.comp e.bijective)
  obtain ⟨a⟩ := G.divisorPerm_nonempty
  constructor
  · intro x y heq
    exact congrArg Prod.snd (hprod.1 (a₁ := (a, x)) (a₂ := (a, y)) (by simp [heq]))
  · intro y
    obtain ⟨p, hp⟩ := hprod.2 (a, y)
    exact ⟨p.2, congrArg Prod.snd hp⟩

/-- The inverse in Lemma 2(b) reads the multiplicity at the marked site length. -/
theorem arrayQuotientClassEquiv_symm_apply (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x)
    (C : {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm})
    (v : G.Site) :
    ((I.arrayQuotientClassEquiv hD hf).symm C).val v =
      (classEquiv C.val).val (G.period (true, G.siteFace v)) := rfl

/-- Lemma 2(c), stated in terms of cardinalities of the actual state types. -/
theorem targetPerm_size (hf : ∃ x, I.Feasible x) :
    Nat.card I.targetPerm.State = Nat.card G.divisorPerm.State * G.marker *
        (∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e)) ∧
    Nat.card I.targetPerm.State ≤ Nat.card G.divisorPerm.State * G.marker * 2 ^ D *
        ∑ v : G.Site, G.faceLength (G.siteFace v) * I.capacity v := by
  rw [← stateCount_cycles I.targetPerm, ← stateCount_cycles G.divisorPerm,
    I.targetPerm_cycles hf, G.divisorPerm_cycles]
  exact ⟨I.stateCount_B_eq hf, I.stateCount_B_le hf⟩

end Intervals
end ExplicitDivision.PrimeGrid
