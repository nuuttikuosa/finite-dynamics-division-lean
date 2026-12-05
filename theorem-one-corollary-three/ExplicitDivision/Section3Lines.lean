module

public import Mathlib
public import ExplicitDivision.Section3Grid

@[expose] public section

namespace ExplicitDivision.Section3.Addresses

open scoped BigOperators

variable {n u g : ℕ} (a : Addresses n u g)

noncomputable abbrev primeGrid : PrimeGrid (Dimension g) := grid u g a.alphabet

noncomputable def site : Node u g ≃ a.primeGrid.Site := gridSite a.alphabet

noncomputable def weight (i : Axis g) (v : Node u g) : ℕ :=
  (a.site v (axisNumber g i) : ℕ)

theorem weight_pos (i : Axis g) (v : Node u g) : 0 < a.weight i v :=
  (a.primeGrid.groupPrime _ _ (a.site v (axisNumber g i)).2).pos

noncomputable def line (i : Axis g) (v : Node u g) : a.primeGrid.Face :=
  a.primeGrid.erase (a.primeGrid.siteFace (a.site v)) (axisNumber g i)

theorem line_free (i k : Axis g) (v : Node u g) :
    (a.line i v (axisNumber g k) : ℕ) = 1 ↔ k = i := by
  by_cases hk : k = i
  · subst k
    simp [line, PrimeGrid.erase, PrimeGrid.unspecified]
  · have hne := fun h => hk ((axisNumber g).injective h)
    simp [line, PrimeGrid.erase, PrimeGrid.siteFace, a.primeGrid.group_label_ne_one, hk]

theorem line_axis {i k : Axis g} {v w : Node u g}
    (h : a.line i v = a.line k w) : i = k := by
  apply (a.line_free k i w).mp
  rw [← h]
  exact (a.line_free i i v).mpr rfl

theorem line_ne_site (i : Axis g) (v : Node u g) (w : a.primeGrid.Site) :
    a.line i v ≠ a.primeGrid.siteFace w := by
  intro h
  have he := (a.line_free i i v).mpr rfl
  rw [h] at he
  exact a.primeGrid.group_label_ne_one _ he

theorem line_extends (i : Axis g) (v w : Node u g) :
    a.primeGrid.Extends (a.site w) (a.line i v) ↔ Agrees i v w := by
  constructor
  · intro h k hk
    have hne : axisNumber g k ≠ axisNumber g i := fun e => hk ((axisNumber g).injective e)
    have he := h (axisNumber g k) (fun e => hk ((a.line_free i k v).mp e))
    rw [line, PrimeGrid.erase, a.primeGrid.setLabel_other _ _ hne] at he
    exact (gridSite_same_label a.alphabet v w k).mp he
  · intro h q hq
    let k := (axisNumber g).symm q
    have hk : axisNumber g k = q := (axisNumber g).apply_symm_apply _
    rw [← hk] at hq ⊢
    have hki : k ≠ i := fun e => hq ((a.line_free i k v).mpr e)
    rw [line, PrimeGrid.erase, a.primeGrid.setLabel_other _ _
      (fun he => hki ((axisNumber g).injective he))]
    exact (gridSite_same_label a.alphabet v w k).mpr (h k hki)

theorem line_weight (i : Axis g) (v w : Node u g) :
    a.primeGrid.faceWeight (a.line i v) (a.site w) =
      open scoped Classical in if Agrees i v w then a.weight i w else 0 := by
  classical
  by_cases h : Agrees i v w
  · rw [if_pos h]
    have he := (a.line_extends i v w).mpr h
    unfold PrimeGrid.faceWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (axisNumber g i))]
    have hp : ∏ k ∈ Finset.univ.erase (axisNumber g i),
        a.primeGrid.localWeight (a.line i v) (a.site w) k = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      obtain ⟨j, rfl⟩ := (axisNumber g).surjective k
      have hfree : (a.line i v (axisNumber g j) : ℕ) ≠ 1 :=
        fun e => Finset.ne_of_mem_erase hk (congrArg (axisNumber g) ((a.line_free i j v).mp e))
      simp [PrimeGrid.localWeight, he _ hfree]
    rw [hp, mul_one]
    simp [PrimeGrid.localWeight, (a.line_free i i v).mpr rfl, weight]
  · rw [if_neg h, PrimeGrid.faceWeight_eq, if_neg (fun e => h ((a.line_extends i v w).mp e))]

/-- A line instruction includes its exact capacity-one support. -/
structure LineTest where
  direction : Axis g
  base : Node u g
  ends : Finset (Node u g)
  ends_exact : ∀ z, z ∈ ends ↔ a.Active z ∧ Agrees direction base z
  ends_card : ends.card = 2 ∨ ends.card = 3

namespace LineTest

variable {a : Addresses n u g} (T : a.LineTest)

noncomputable def face : a.primeGrid.Face := a.line T.direction T.base

noncomputable def weights : Finset ℕ := T.ends.image (a.weight T.direction)

theorem weights_nonempty : T.weights.Nonempty := by
  apply Finset.Nonempty.image
  apply Finset.card_pos.mp
  rcases T.ends_card with h | h <;> omega

noncomputable def lower : ℕ := T.weights.min' T.weights_nonempty

noncomputable def maxWeight : ℕ := T.weights.max' T.weights_nonempty

noncomputable def total : ℕ := ∑ z ∈ T.ends, a.weight T.direction z

noncomputable def upper : ℕ := if T.ends.card = 2 then T.maxWeight else T.total

theorem no_conflict (U : a.LineTest) (h : T.face = U.face) :
    T.direction = U.direction ∧ T.ends = U.ends ∧
      T.lower = U.lower ∧ T.upper = U.upper := by
  have hi := a.line_axis h
  have hs : T.ends = U.ends := by
    ext z
    rw [T.ends_exact, U.ends_exact, ← a.line_extends, ← a.line_extends]
    change (a.Active z ∧ a.primeGrid.Extends (a.site z) T.face) ↔
      (a.Active z ∧ a.primeGrid.Extends (a.site z) U.face)
    rw [h]
  refine ⟨hi, hs, ?_, ?_⟩
  · simp [lower, weights, hi, hs]
  · simp [upper, maxWeight, weights, total, hi, hs]

theorem lower_le_weight {z : Node u g} (hz : z ∈ T.ends) :
    T.lower ≤ a.weight T.direction z :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)

theorem weight_le_max {z : Node u g} (hz : z ∈ T.ends) :
    a.weight T.direction z ≤ T.maxWeight :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

theorem lower_pos : 0 < T.lower := by
  obtain ⟨z, _, h⟩ := Finset.mem_image.mp (Finset.min'_mem _ T.weights_nonempty)
  rw [lower, ← h]
  exact a.weight_pos _ z

theorem upper_le_total : T.upper ≤ T.total := by
  unfold upper
  split
  · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (Finset.max'_mem _ T.weights_nonempty)
    rw [maxWeight, ← he]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
  · exact le_rfl

theorem lower_twice_le_total : 2 * T.lower ≤ T.total := by
  have hk : 2 ≤ T.ends.card := by rcases T.ends_card with h | h <;> omega
  calc
    2 * T.lower ≤ T.ends.card * T.lower := Nat.mul_le_mul_right _ hk
    _ = ∑ _z ∈ T.ends, T.lower := by simp
    _ ≤ T.total := Finset.sum_le_sum (fun _ hz => T.lower_le_weight hz)

theorem total_le_upper_twice : T.total ≤ 2 * T.upper := by
  unfold upper
  split
  · rename_i h
    calc
      T.total ≤ ∑ _z ∈ T.ends, T.maxWeight :=
        Finset.sum_le_sum (fun _ hz => T.weight_le_max hz)
      _ = 2 * T.maxWeight := by simp [h]
  · omega

/-- Only the marked line's active endpoints contribute to its sum. -/
theorem sum_eq (x : a.primeGrid.Site → ℚ)
    (hx : ∀ z, ¬ a.Active z → x (a.site z) = 0) :
    a.primeGrid.faceSum T.face x =
      ∑ z ∈ T.ends, (a.weight T.direction z : ℚ) * x (a.site z) := by
  classical
  unfold PrimeGrid.faceSum
  rw [← a.site.sum_comp]
  calc
    _ = ∑ z : Node u g, if z ∈ T.ends then (a.weight T.direction z : ℚ) * x (a.site z)
        else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [face, a.line_weight]
      by_cases hg : Agrees T.direction T.base z
      · by_cases ha : a.Active z
        · rw [if_pos hg, if_pos ((T.ends_exact z).mpr ⟨ha, hg⟩)]
        · simp [hg, hx z ha]
      · simp [hg, show z ∉ T.ends from fun h => hg ((T.ends_exact z).mp h).2]
    _ = _ := by rw [← Finset.sum_filter]; simp

end LineTest

noncomputable def copyTest (v : Node u g) (l : Lit n) (hc : a.InCopy v l)
    (hr : v ≠ a.root v.1 l) : a.LineTest := by
  classical
  let w := a.parent v l hc hr
  have hne : v ≠ w.node := by
    intro he
    have hh := w.descends
    rw [← he] at hh
    omega
  exact {
    direction := some w.coordinate
    base := v
    ends := {v, w.node}
    ends_exact := fun z => by
      simpa using (a.copy_support w.coordinate ⟨l, hc⟩ ⟨l, w.copy⟩ hne w.agree z).symm
    ends_card := Or.inl (Finset.card_pair hne) }

noncomputable def signTest (v : Fin n) (j k : Fin 3) (hjk : j ≠ k) : a.LineTest := by
  classical
  let t := signTuple v j k
  exact {
    direction := none
    base := a.onPlane t j
    ends := {a.onPlane t j, a.onPlane t k}
    ends_exact := fun z => by simpa [t] using (a.sign_support v j k hjk z).symm
    ends_card := Or.inl (Finset.card_pair (fun he => hjk (congrArg Prod.fst he))) }

noncomputable def clauseTest (c : Triple n) : a.LineTest := by
  classical
  let v (i : Fin 3) := a.onPlane (some ∘ c) i
  have hinj : Function.Injective v := fun _ _ h => congrArg Prod.fst h
  have h01 : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)
  have h02 : v 0 ≠ v 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)
  have h12 : v 1 ≠ v 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)
  exact {
    direction := none
    base := v 0
    ends := {v 0, v 1, v 2}
    ends_exact := fun z => by simpa [v] using (a.clause_support c z).symm
    ends_card := Or.inr (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]) }

end ExplicitDivision.Section3.Addresses
