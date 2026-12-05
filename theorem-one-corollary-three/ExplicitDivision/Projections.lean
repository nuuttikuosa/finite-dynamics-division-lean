module

public import Mathlib
public import ExplicitDivision.Faces
public import ExplicitDivision.Coefficients
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

/-! The marker and axis coefficients, for arbitrary signed face coefficients. -/

@[expose] public section

namespace ExplicitDivision.PrimeGrid

open scoped BigOperators

variable {D : ℕ} (G : PrimeGrid D)

def divisorLength (i : Option (Fin D)) : ℕ := i.elim G.marker G.axisLength

noncomputable def divisorOver (R : Type*) [Semiring R] : CycleSum R :=
  fromCycles Finset.univ G.divisorLength (fun _ => 1)

theorem divisorOver_nat : G.divisorOver ℕ = G.divisor := by
  simp [divisorOver, fromCycles, divisorLength, Fintype.sum_option, divisor]

noncomputable def assemble (c : G.TaggedFace → ℚ) : CycleSum ℚ :=
  fromCycles Finset.univ G.period c

theorem assemble_at (c : G.TaggedFace → ℚ) (t : G.TaggedFace) :
    G.assemble c (G.period t) = c t := by
  rw [assemble, fromCycles_apply]
  classical
  simp only [G.period_injective.eq_iff]
  simp

theorem assemble_support (c : G.TaggedFace → ℚ) {n : ℕ}
    (hn : n ∈ (G.assemble c).support) : ∃ t : G.TaggedFace, G.period t = n := by
  obtain ⟨t, _, he⟩ := fromCycles_support _ _ _ hn
  exact ⟨t, he⟩

noncomputable def markerBlock (c : G.TaggedFace → ℚ) (e : G.Face) : ℚ :=
  c (false, e) + (G.marker : ℚ) * c (true, e)

noncomputable def lineBlock (c : G.TaggedFace → ℚ) (j : Fin D)
    (b : Bool) (e : G.Line j) : ℚ :=
  ∑ p : ↑(insert 1 (G.groups j)), (p.val : ℚ) * c (b, G.setLabel e.1 j p)

def Projections_private_labelEquiv (j : Fin D) :
    Option ↑(G.groups j) ≃ ↑(insert 1 (G.groups j)) where
  toFun p := p.elim (G.unspecified j) (fun q => ⟨q, Finset.mem_insert_of_mem q.2⟩)
  invFun p := if h : p.val = 1 then none
    else some ⟨p.val, (Finset.mem_insert.mp p.2).resolve_left h⟩
  left_inv p := by
    cases p with
    | none => simp [unspecified]
    | some q => simp [G.group_label_ne_one q]
  right_inv p := by
    dsimp only
    split
    · rename_i h
      exact Subtype.ext h.symm
    · rfl

theorem lineBlock_split (c : G.TaggedFace → ℚ) (j : Fin D)
    (b : Bool) (e : G.Line j) :
    G.lineBlock c j b e =
      c (b, e.1) + ∑ p : ↑(G.groups j), (p.val : ℚ) * c (b, G.fill e.1 j p) := by
  unfold lineBlock
  rw [← (G.Projections_private_labelEquiv j).sum_comp, Fintype.sum_option]
  change (1 : ℚ) * c (b, G.erase e.1 j) +
    (∑ p : ↑(G.groups j), (p.val : ℚ) * c (b, G.fill e.1 j p)) = _
  rw [one_mul, G.erase_fixed e]

def lineImage (j : Fin D) (t : Bool × G.Line j) : ℕ :=
  G.axisImage j (t.1, t.2.1)

theorem lineImage_injective (j : Fin D) : Function.Injective (G.lineImage j) := by
  rintro ⟨b, e⟩ ⟨c, f⟩ h
  obtain ⟨hbc, hef⟩ := G.axisImage_injective_on_lines j b c e f h
  exact Prod.ext hbc hef

theorem Projections_private_marker_sum (c : G.TaggedFace → ℚ) (n : ℕ) :
    (∑ t : G.TaggedFace, (pairCoeff G.marker (G.period t) n : ℚ) * c t) =
      ∑ e : G.Face, if G.period (true, e) = n then G.markerBlock c e else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [pairCoeff, G.marker_lcm_period, G.marker_gcd_period]
  by_cases h : G.period (true, e) = n <;> simp [h, markerBlock, tagFactor, add_comm]

theorem Projections_private_axis_sum (c : G.TaggedFace → ℚ) (j : Fin D) (n : ℕ) :
    (∑ t : G.TaggedFace, (pairCoeff (G.axisLength j) (G.period t) n : ℚ) * c t) =
      ∑ t : Bool × G.Line j, if G.lineImage j t = n then G.lineBlock c j t.1 t.2 else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  let F : G.Face → ℚ :=
    fun e => (pairCoeff (G.axisLength j) (G.period (b, e)) n : ℚ) * c (b, e)
  change (∑ e, F e) = _
  rw [← (G.lineEquiv j).symm.sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (∑ p : ↑(insert 1 (G.groups j)),
    (pairCoeff (G.axisLength j) (G.period (b, G.setLabel e.1 j p)) n : ℚ) *
      c (b, G.setLabel e.1 j p)) = _
  simp only [pairCoeff, G.axis_lcm_period, G.axis_gcd_period, setLabel_same,
    lineImage, axisImage, G.erase_setLabel]
  by_cases h : G.axisLength j * G.period (b, G.erase e.1 j) = n
  · simp only [h, if_true, lineBlock]
  · simp only [h, if_false, Nat.cast_zero, zero_mul, Finset.sum_const_zero]

theorem product_assemble (c : G.TaggedFace → ℚ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (G.assemble c) n =
      (∑ e : G.Face, if G.period (true, e) = n then G.markerBlock c e else 0) +
      ∑ j : Fin D, ∑ t : Bool × G.Line j,
        if G.lineImage j t = n then G.lineBlock c j t.1 t.2 else 0 := by
  unfold divisorOver assemble
  rw [productCoeff_fromCycles, Fintype.sum_option]
  simp only [divisorLength, Option.elim, mul_one]
  rw [G.Projections_private_marker_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => G.Projections_private_axis_sum c j n

theorem product_at_marker (c : G.TaggedFace → ℚ) (e : G.Face) :
    productCoeff (G.divisorOver ℚ) (G.assemble c) (G.period (true, e)) =
      G.markerBlock c e := by
  rw [G.product_assemble]
  have haxis : (∑ j : Fin D, ∑ t : Bool × G.Line j,
      if G.lineImage j t = G.period (true, e) then G.lineBlock c j t.1 t.2 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro t _
    exact if_neg (G.axisImage_is_not_period j (t.1, t.2.1) (true, e))
  rw [haxis, add_zero]
  classical
  refine (Finset.sum_eq_single_of_mem e (Finset.mem_univ e) ?_).trans (if_pos rfl)
  intro f _ hf
  exact if_neg fun h => hf (congrArg Prod.snd (G.period_injective h))

theorem product_at_line (c : G.TaggedFace → ℚ) (j : Fin D)
    (b : Bool) (e : G.Line j) :
    productCoeff (G.divisorOver ℚ) (G.assemble c) (G.lineImage j (b, e)) =
      G.lineBlock c j b e := by
  rw [G.product_assemble]
  have hmarker : (∑ f : G.Face, if G.period (true, f) = G.lineImage j (b, e)
      then G.markerBlock c f else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact if_neg (Ne.symm (G.axisImage_is_not_period j (b, e.1) (true, f)))
  rw [hmarker, zero_add]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · refine (Finset.sum_eq_single_of_mem (b, e) (Finset.mem_univ _) ?_).trans (if_pos rfl)
    intro t _ ht
    exact if_neg (fun h => ht (G.lineImage_injective j h))
  · intro k _ hkj
    apply Finset.sum_eq_zero
    intro t _
    exact if_neg (Ne.symm (G.axisImage_ne_other_axis hkj (b, e.1) (t.1, t.2.1)))

end ExplicitDivision.PrimeGrid
