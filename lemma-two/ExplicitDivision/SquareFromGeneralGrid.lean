module

public import ExplicitDivision.CoprimeIntervals
public import ExplicitDivision.SquareInvariance

/-! Identification of the square grid with the corresponding instance of
the general coprime-axis construction. -/

@[expose] public section

namespace ExplicitDivision.SquareGrid

open scoped BigOperators

variable {D : ℕ} (G : SquareGrid D)

def coprimeGrid : CoprimeGrid D where
  axisLength j := (G.prime j)^2
  axis_gt_one j := Nat.one_lt_pow (by decide) (G.isPrime j).one_lt
  axes_coprime := by
    intro j k hjk
    exact (((Nat.coprime_primes (G.isPrime j) (G.isPrime k)).mpr
      (fun he => hjk (G.distinct he))).pow_left 2).pow_right 2
  groups j := {G.prime j, (G.prime j)^2}
  groups_nonempty j := ⟨G.prime j, by simp⟩
  label_gt_one j p hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (G.isPrime j).one_lt
    · exact Nat.one_lt_pow (by decide) (G.isPrime j).one_lt
  label_dvd j p hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, pow_two _⟩
    · exact dvd_rfl
  marker := 4
  marker_gt_one := by decide
  marker_coprime_axis j := by
    change (2^2).Coprime ((G.prime j)^2)
    exact (((Nat.coprime_primes Nat.prime_two (G.isPrime j)).mpr
      (fun he => G.odd j he.symm)).pow_left 2).pow_right 2

theorem exponent_injective (j : Fin D) : Function.Injective (fun n : ℕ => G.prime j ^ n) :=
  pow_right_injective₀ (G.isPrime j).pos (G.isPrime j).ne_one

noncomputable def coprimeSiteLabel (j : Fin D) : Fin 2 ≃ ↑(G.coprimeGrid.groups j) :=
  Equiv.ofBijective
    (fun k => ⟨G.prime j ^ k.succ.val, by fin_cases k <;> simp [coprimeGrid]⟩) (by
    constructor
    · intro a b hab
      apply Fin.succ_injective
      exact Fin.ext (G.exponent_injective j (congrArg Subtype.val hab))
    · intro b
      have hb := b.property
      simp only [coprimeGrid, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb
      · exact ⟨0, Subtype.ext (by simpa using hb.symm)⟩
      · exact ⟨1, Subtype.ext (by simpa using hb.symm)⟩)

noncomputable def coprimeFaceLabel (j : Fin D) : Fin 3 ≃ ↑(insert 1 (G.coprimeGrid.groups j)) :=
  Equiv.ofBijective
    (fun k => ⟨G.prime j ^ k.val, by fin_cases k <;> simp [coprimeGrid]⟩) (by
    constructor
    · intro a b hab
      exact Fin.ext (G.exponent_injective j (congrArg Subtype.val hab))
    · intro b
      have hb := b.property
      simp only [coprimeGrid, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb | hb
      · exact ⟨0, Subtype.ext (by simpa using hb.symm)⟩
      · exact ⟨1, Subtype.ext (by simpa using hb.symm)⟩
      · exact ⟨2, Subtype.ext (by simpa using hb.symm)⟩)

noncomputable def coprimeSites : Site D ≃ G.coprimeGrid.Site := Equiv.piCongrRight (G.coprimeSiteLabel)

noncomputable def coprimeFaces : Face D ≃ G.coprimeGrid.Face := Equiv.piCongrRight (G.coprimeFaceLabel)

@[simp] theorem coprimeSites_label (v : Site D) (j : Fin D) :
    (G.coprimeSites v j : ℕ) = G.prime j ^ (v j).succ.val := rfl

@[simp] theorem coprimeFaces_label (e : Face D) (j : Fin D) :
    (G.coprimeFaces e j : ℕ) = G.prime j ^ (e j).val := rfl

theorem coprime_siteFace (v : Site D) :
    G.coprimeFaces (siteFace v) = G.coprimeGrid.siteFace (G.coprimeSites v) := by
  funext j
  apply Subtype.ext
  rfl

theorem coprime_faceLength (e : Face D) :
    G.coprimeGrid.faceLength (G.coprimeFaces e) = G.faceLength e := by
  simp [CoprimeGrid.faceLength, G.faceLength_eq]

theorem coprime_period (b : Bool) (e : Face D) :
    G.coprimeGrid.period (b, G.coprimeFaces e) = G.period (b, e) := by
  change G.coprimeGrid.tagFactor b * G.coprimeGrid.faceLength (G.coprimeFaces e) = _
  rw [G.coprime_faceLength]
  cases b <;>
    simp [CoprimeGrid.tagFactor, coprimeGrid,
      faceLength, period, length, layer, exponents, base, Fintype.prod_option]

theorem coprime_divisorOver (R : Type*) [Semiring R] :
    G.coprimeGrid.divisorOver R = G.divisor := by
  unfold CoprimeGrid.divisorOver divisor
  congr 1
  funext i
  cases i <;> rfl

theorem pow_eq_one_iff (j : Fin D) (n : ℕ) : G.prime j ^ n = 1 ↔ n = 0 := by
  constructor
  · intro hn
    apply G.exponent_injective j
    simpa using hn
  · rintro rfl
    exact pow_zero _

theorem coprime_extends (v : Site D) (e : Face D) :
    G.coprimeGrid.Extends (G.coprimeSites v) (G.coprimeFaces e) ↔ Extends v e := by
  constructor
  · intro h j
    by_cases hj : e j = 0
    · exact Or.inl hj
    · apply Or.inr
      apply Fin.ext
      apply G.exponent_injective j
      have hne : (G.coprimeFaces e j : ℕ) ≠ 1 := by
        rw [G.coprimeFaces_label]
        exact fun he => hj (Fin.ext ((G.pow_eq_one_iff j _).mp he))
      simpa only [G.coprimeFaces_label, G.coprimeSites_label, siteFace] using h j hne
  · intro h j hj
    rcases h j with h | h
    · exact (hj (by rw [G.coprimeFaces_label, h]; rfl)).elim
    · rw [G.coprimeFaces_label, G.coprimeSites_label, h]
      rfl

theorem coprime_faceWeight (e : Face D) (v : Site D) :
    G.coprimeGrid.faceWeight (G.coprimeFaces e) (G.coprimeSites v) = G.faceWeight e v := by
  classical
  rw [CoprimeGrid.faceWeight_eq, G.faceWeight_eq, G.coprime_extends,
    ← G.coprime_siteFace, G.coprime_faceLength, G.coprime_faceLength]
  split <;> simp_all

theorem coprime_faceSum (e : Face D) (x : Site D → ℚ) :
    G.coprimeGrid.faceSum (G.coprimeFaces e) (fun v => x (G.coprimeSites.symm v)) =
    G.faceSum e x := by
  classical
  unfold CoprimeGrid.faceSum faceSum
  rw [← G.coprimeSites.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  simp only [G.coprime_faceWeight, Equiv.symm_apply_apply]

theorem coprime_freeCount (e : Face D) :
    G.coprimeGrid.freeCount (G.coprimeFaces e) = freeCount e := by
  unfold CoprimeGrid.freeCount freeCount free
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.coprimeFaces_label, G.pow_eq_one_iff]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

namespace Intervals

variable {G} (I : G.Intervals)

noncomputable def coprimeIntervals : G.coprimeGrid.Intervals where
  capacity v := I.capacity (G.coprimeSites.symm v)
  lower e := I.lower (G.coprimeFaces.symm e)
  upper e := I.upper (G.coprimeFaces.symm e)
  ordered e := I.ordered _
  upper_bound := by
    intro e
    obtain ⟨f,rfl⟩ := G.coprimeFaces.surjective e
    rw [Equiv.symm_apply_apply, G.coprime_faceSum f (fun v => (I.capacity v : ℚ))]
    simpa [faceSum, Nat.cast_sum, Nat.cast_mul] using
      (Nat.cast_le (α := ℚ)).mpr (I.upper_le f)
  lower_site := by
    intro v
    obtain ⟨w,rfl⟩ := G.coprimeSites.surjective v
    rw [← G.coprime_siteFace, Equiv.symm_apply_apply, I.lower_site]
  upper_site := by
    intro v
    obtain ⟨w,rfl⟩ := G.coprimeSites.surjective v
    rw [← G.coprime_siteFace, Equiv.symm_apply_apply, Equiv.symm_apply_apply, I.upper_site]

theorem coprime_feasible (x : Site D → ℚ) :
    I.coprimeIntervals.Feasible (fun v => x (G.coprimeSites.symm v)) ↔ I.Feasible x := by
  constructor
  · intro h e
    simpa only [coprimeIntervals, Equiv.symm_apply_apply, G.coprime_faceSum] using h (G.coprimeFaces e)
  · intro h e
    obtain ⟨f,rfl⟩ := G.coprimeFaces.surjective e
    simpa only [coprimeIntervals, Equiv.symm_apply_apply, G.coprime_faceSum] using h f

theorem coprime_Y (x : Site D → ℚ) :
    I.coprimeIntervals.Y (fun v => x (G.coprimeSites.symm v)) = I.Y x := by
  classical
  ext n
  simp only [CoprimeGrid.Intervals.Y, CoprimeGrid.assemble, Y, assemble, fromCycles_apply]
  let F : TaggedFace D ≃ G.coprimeGrid.TaggedFace := (Equiv.refl Bool).prodCongr G.coprimeFaces
  have hm : G.coprimeGrid.marker = 4 := rfl
  rw [← F.sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨b,e⟩ _
  cases b <;>
    simp [F, CoprimeGrid.Intervals.coefficients, CoprimeGrid.Intervals.width,
      CoprimeGrid.Intervals.slack, coeff, width, slack, G.coprime_period,
      coprimeIntervals, hm, G.coprime_freeCount, G.coprime_faceSum]

end Intervals
end ExplicitDivision.SquareGrid
