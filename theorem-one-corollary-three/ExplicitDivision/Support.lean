module

public import Mathlib
public import ExplicitDivision.CycleSums
public import Mathlib.Data.Nat.Squarefree

/-! # The restriction on quotient periods in Lemma 2(b) -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

structure PrimeGrid (D : ℕ) where
  groups : Fin D → Finset ℕ
  groupPrime : ∀ j p, p ∈ groups j → Nat.Prime p
  disjointGroups : ∀ ⦃j k⦄, j ≠ k → Disjoint (groups j) (groups k)
  groupSize : ∀ j, 2 ≤ (groups j).card
  marker : ℕ
  markerPrime : Nat.Prime marker
  markerOutside : ∀ j, marker ∉ groups j

namespace PrimeGrid

variable {D : ℕ} (G : PrimeGrid D)

def axisLength (j : Fin D) : ℕ := ∏ p ∈ G.groups j, p

/-- All periods in the formal target divide this common multiple. -/
def ambientLength : ℕ := G.marker * ∏ j, G.axisLength j

noncomputable def divisor : CycleSum ℕ :=
  Finsupp.single G.marker 1 + ∑ j, Finsupp.single (G.axisLength j) 1

def UsesTwo (j : Fin D) (b : ℕ) : Prop :=
  ∃ p ∈ G.groups j, ∃ q ∈ G.groups j, p ≠ q ∧ p ∣ b ∧ q ∣ b

/-- Necessary condition on a length of the target, before or after cancellation. -/
def TargetLength (n : ℕ) : Prop :=
  n ∣ G.ambientLength ∧
    ∀ ⦃j k : Fin D⦄, j ≠ k → G.UsesTwo j n → ¬ G.UsesTwo k n

theorem axisLength_pos (j : Fin D) : 0 < G.axisLength j := by
  exact Finset.prod_pos fun p hp => (G.groupPrime j p hp).pos

theorem prime_dvd_axis {j : Fin D} {p : ℕ} (hp : p ∈ G.groups j) :
    p ∣ G.axisLength j := Finset.dvd_prod_of_mem _ hp

theorem axis_uses_two (j : Fin D) : G.UsesTwo j (G.axisLength j) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (G.groupSize j)
  exact ⟨p, hp, q, hq, hpq, G.prime_dvd_axis hp, G.prime_dvd_axis hq⟩

theorem UsesTwo.of_dvd {j : Fin D} {b n : ℕ}
    (h : G.UsesTwo j b) (hb : b ∣ n) : G.UsesTwo j n := by
  obtain ⟨p, hp, q, hq, hpq, hpb, hqb⟩ := h
  exact ⟨p, hp, q, hq, hpq, dvd_trans hpb hb, dvd_trans hqb hb⟩

theorem marker_in_divisor : 0 < G.divisor G.marker := by
  simp [divisor, Finsupp.add_apply]

theorem axis_in_divisor (j : Fin D) : 0 < G.divisor (G.axisLength j) := by
  have h : 0 < (∑ k : Fin D, (Finsupp.single (G.axisLength k) (1 : ℕ))
      (G.axisLength j)) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k : Fin D =>
      (Finsupp.single (G.axisLength k) (1 : ℕ)) (G.axisLength j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    simp
  simp only [divisor, Finsupp.add_apply, Finsupp.finset_sum_apply]
  omega

/-- The marker first bounds the period. If two primes from one group are present,
multiplication by a different axis forces a length forbidden in the target. -/
theorem quotient_period_restriction (hD : 2 ≤ D) {B X : CycleSum ℕ}
    (hB : ∀ n, 0 < B n → G.TargetLength n)
    (hprod : ∀ n, productCoeff G.divisor X n = B n) {b : ℕ}
    (hb : 0 < X b) : b ∣ G.ambientLength ∧ ∀ j, ¬ G.UsesTwo j b := by
  have hPresent (a : ℕ) (ha : 0 < a) (ha' : 0 < G.divisor a) :
      G.TargetLength (a.lcm b) := by
    apply hB
    rw [← hprod]
    exact productCoeff_pos_of_pair ha ha' hb
  have hMarker := hPresent G.marker G.markerPrime.pos G.marker_in_divisor
  refine ⟨dvd_trans (Nat.dvd_lcm_right G.marker b) hMarker.1, ?_⟩
  intro j hj
  haveI : Nontrivial (Fin D) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  obtain ⟨k, hkj⟩ := exists_ne j
  have hk := hPresent (G.axisLength k) (G.axisLength_pos k) (G.axis_in_divisor k)
  exact hk.2 hkj
    (UsesTwo.of_dvd G (G.axis_uses_two k) (Nat.dvd_lcm_left _ _))
    (UsesTwo.of_dvd G hj (Nat.dvd_lcm_right _ _))

open Finset in
theorem Support_private_squarefree_product_of_primes (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hrest := fun q hq => hs q (mem_insert_of_mem hq)
    have hne : (∏ q ∈ s, q) ≠ 0 :=
      (prod_pos fun q hq => (hrest q hq).pos).ne'
    rw [prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨?_, (Nat.prime_iff.mp hprime).squarefree, ih hrest⟩
    rw [hprime.coprime_iff_not_dvd]
    intro hd
    have hmem := hprime.mem_primeFactors hd hne
    rw [Nat.primeFactors_prod hrest] at hmem
    exact hp hmem

theorem Support_private_marker_not_in_group_union :
    G.marker ∉ Finset.univ.biUnion G.groups := by
  intro hp
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
  exact G.markerOutside j hj

theorem Support_private_ambient_eq_prime_product :
    G.ambientLength = ∏ p ∈ insert G.marker (Finset.univ.biUnion G.groups), p := by
  rw [Finset.prod_insert G.Support_private_marker_not_in_group_union, ambientLength,
    Finset.prod_biUnion (fun _ _ _ _ h => G.disjointGroups h)]
  rfl

theorem Support_private_all_primes :
    ∀ p ∈ insert G.marker (Finset.univ.biUnion G.groups), Nat.Prime p := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact G.markerPrime
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact G.groupPrime j p hj

theorem ambient_squarefree : Squarefree G.ambientLength := by
  rw [G.Support_private_ambient_eq_prime_product]
  exact Support_private_squarefree_product_of_primes _ G.Support_private_all_primes

theorem avoids_marker {j : Fin D} {p : ℕ} (hp : p ∈ G.groups j) :
    ¬ p ∣ G.marker := by
  intro hd
  have heq := (Nat.prime_dvd_prime_iff_eq (G.groupPrime j p hp) G.markerPrime).mp hd
  exact G.markerOutside j (heq ▸ hp)

theorem avoids_other_axis {j k : Fin D} (hjk : j ≠ k)
    {p : ℕ} (hp : p ∈ G.groups j) : ¬ p ∣ G.axisLength k := by
  intro hd
  have hmem := (G.groupPrime j p hp).mem_primeFactors hd (G.axisLength_pos k).ne'
  rw [axisLength, Nat.primeFactors_prod (G.groupPrime k)] at hmem
  exact Finset.disjoint_left.mp (G.disjointGroups hjk) hp hmem

theorem usesTwo_of_lcm {a b : ℕ} {j : Fin D}
    (havoid : ∀ p ∈ G.groups j, ¬ p ∣ a)
    (h : G.UsesTwo j (a.lcm b)) : G.UsesTwo j b := by
  obtain ⟨p, hp, q, hq, hpq, hplcm, hqlcm⟩ := h
  have reduce (r : ℕ) (hr : r ∈ G.groups j) (hrlcm : r ∣ a.lcm b) : r ∣ b :=
    ((G.groupPrime j r hr).dvd_mul.mp (dvd_trans hrlcm (Nat.lcm_dvd_mul a b))).resolve_left
      (havoid r hr)
  exact ⟨p, hp, q, hq, hpq, reduce p hp hplcm, reduce q hq hqlcm⟩

/-- Every basis product used in the signed construction satisfies the target
support condition, even if several such terms cancel. -/
theorem targetLength_of_image {b a : ℕ}
    (hb : b ∣ G.ambientLength) (hsmall : ∀ j, ¬ G.UsesTwo j b)
    (ha : a = G.marker ∨ ∃ i, a = G.axisLength i) : G.TargetLength (a.lcm b) := by
  rcases ha with rfl | ⟨i, rfl⟩
  · refine ⟨Nat.lcm_dvd ⟨∏ j, G.axisLength j, rfl⟩ hb, ?_⟩
    intro j k _ hj _
    exact hsmall j (G.usesTwo_of_lcm (fun _ hp => G.avoids_marker hp) hj)
  · have hi : G.axisLength i ∣ ∏ j, G.axisLength j :=
      Finset.dvd_prod_of_mem G.axisLength (Finset.mem_univ i)
    have hprod : (∏ j, G.axisLength j) ∣ G.ambientLength :=
      ⟨G.marker, by simp only [ambientLength, Nat.mul_comm]⟩
    refine ⟨Nat.lcm_dvd (dvd_trans hi hprod) hb, ?_⟩
    intro j k hjk hj hk
    by_cases hji : j = i
    · have hki : k ≠ i := fun h => hjk (hji.trans h.symm)
      exact hsmall k (G.usesTwo_of_lcm (fun _ hp => G.avoids_other_axis hki hp) hk)
    · exact hsmall j (G.usesTwo_of_lcm (fun _ hp => G.avoids_other_axis hji hp) hj)

/-- The support condition survives the signed product used to construct B. -/
theorem targetLength_of_productCoeff {R : Type*} [Semiring R] {A Y : CycleSum R}
    (hA : ∀ a ∈ A.support, a = G.marker ∨ ∃ i, a = G.axisLength i)
    (hY : ∀ b ∈ Y.support, b ∣ G.ambientLength ∧ ∀ j, ¬ G.UsesTwo j b)
    {n : ℕ} (hn : productCoeff A Y n ≠ 0) : G.TargetLength n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := period_of_nonzero_productCoeff hn
  exact G.targetLength_of_image (hY b hb).1 (hY b hb).2 (hA a ha)

/-- Every allowed period is a face length, optionally multiplied by the marker.
A label of 1 leaves that coordinate unspecified. -/
theorem period_is_face {b : ℕ} (hdiv : b ∣ G.ambientLength)
    (hsmall : ∀ j, ¬ G.UsesTwo j b) :
    ∃ e : Fin D → ℕ, (∀ j, e j = 1 ∨ e j ∈ G.groups j) ∧
      (b = (∏ j, e j) ∨ b = G.marker * ∏ j, e j) := by
  let selected (j : Fin D) := G.groups j ∩ b.primeFactors
  let e (j : Fin D) := ∏ p ∈ selected j, p
  have hsingle (j : Fin D) : (selected j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hne
    obtain ⟨hpg, hpb⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqg, hqb⟩ := Finset.mem_inter.mp hq
    exact hsmall j ⟨p, hpg, q, hqg, hne,
      Nat.dvd_of_mem_primeFactors hpb, Nat.dvd_of_mem_primeFactors hqb⟩
  refine ⟨e, ?_, ?_⟩
  · intro j
    by_cases h : (selected j).Nonempty
    · obtain ⟨p, hp⟩ := h
      have heq : selected j = {p} := by
        ext q
        simp only [Finset.mem_singleton]
        exact ⟨fun hq => Finset.card_le_one.mp (hsingle j) q hq p hp,
          fun hqp => hqp ▸ hp⟩
      right
      simpa only [e, heq, Finset.prod_singleton] using (Finset.mem_inter.mp hp).1
    · left
      simp [e, Finset.not_nonempty_iff_eq_empty.mp h]
  have hm : G.ambientLength ≠ 0 :=
    (Nat.mul_pos G.markerPrime.pos (Finset.prod_pos fun j _ => G.axisLength_pos j)).ne'
  have hsubset := Nat.primeFactors_mono hdiv hm
  rw [G.Support_private_ambient_eq_prime_product, Nat.primeFactors_prod G.Support_private_all_primes] at hsubset
  have hunion : Finset.univ.biUnion selected = b.primeFactors.erase G.marker := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpg, hpb⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_erase.mpr ⟨fun h => G.markerOutside j (h ▸ hpg), hpb⟩
    · intro hp
      obtain ⟨hne, hpb⟩ := Finset.mem_erase.mp hp
      have hp' := (Finset.mem_insert.mp (hsubset hpb)).resolve_left hne
      obtain ⟨j, hj, hpg⟩ := Finset.mem_biUnion.mp hp'
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hpg, hpb⟩⟩
  have hdis : (↑(Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint selected := by
    intro j _ k _ hjk
    exact (G.disjointGroups hjk).mono Finset.inter_subset_left Finset.inter_subset_left
  have hprod : ∏ p ∈ b.primeFactors.erase G.marker, p = ∏ j, e j := by
    rw [← hunion, Finset.prod_biUnion hdis]
  have hfactor := Nat.prod_primeFactors_of_squarefree (G.ambient_squarefree.squarefree_of_dvd hdiv)
  by_cases hg : G.marker ∈ b.primeFactors
  · right
    rw [← hfactor, ← Finset.insert_erase hg, Finset.prod_insert (Finset.notMem_erase _ _)]
    rw [hprod]
  · left
    rw [← hprod, Finset.erase_eq_of_notMem hg, hfactor]

/-- The arbitrary-quotient support conclusion in the notation of Lemma 2. -/
theorem quotient_period_is_face (hD : 2 ≤ D) {B X : CycleSum ℕ}
    (hB : ∀ n, 0 < B n → G.TargetLength n)
    (hprod : ∀ n, productCoeff G.divisor X n = B n) {b : ℕ}
    (hb : 0 < X b) :
    ∃ e : Fin D → ℕ, (∀ j, e j = 1 ∨ e j ∈ G.groups j) ∧
      (b = (∏ j, e j) ∨ b = G.marker * ∏ j, e j) := by
  obtain ⟨hdiv, hsmall⟩ := G.quotient_period_restriction hD hB hprod hb
  exact G.period_is_face hdiv hsmall

end PrimeGrid
end ExplicitDivision
