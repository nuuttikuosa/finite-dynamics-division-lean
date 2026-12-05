module

public import Mathlib
public import ExplicitDivision.CoprimeGrid
public import ExplicitDivision.Coefficients
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

/-! The marker and axis coefficients, for arbitrary signed face coefficients. -/

@[expose] public section

namespace ExplicitDivision.CoprimeGrid

open scoped BigOperators

variable {D : ℕ} (G : CoprimeGrid D)

def divisorLength (i : Option (Fin D)) : ℕ := i.elim G.marker G.axisLength

noncomputable def divisorOver (R : Type*) [Semiring R] : CycleSum R :=
  fromCycles Finset.univ G.divisorLength (fun _ => 1)

theorem divisorOver_nat : G.divisorOver ℕ = G.divisor := by
  simp [divisorOver, fromCycles, divisorLength, Fintype.sum_option, divisor]

theorem divisorLength_pos (i : Option (Fin D)) : 0 < G.divisorLength i := by
  cases i with
  | none => exact G.marker_pos
  | some j => exact G.axisLength_pos j

theorem divisorLength_positive (i : Option (Fin D)) : 0 < G.divisor (G.divisorLength i) := by
  rw [← G.divisorOver_nat, divisorOver, fromCycles_apply]
  have h := Finset.single_le_sum (f := fun j =>
    if G.divisorLength j = G.divisorLength i then (1 : ℕ) else 0)
    (fun j (_ : j ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ i)
  apply lt_of_lt_of_le Nat.zero_lt_one
  simpa using h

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

def CoprimeProjections_private_labelEquiv (j : Fin D) :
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
  rw [← (G.CoprimeProjections_private_labelEquiv j).sum_comp, Fintype.sum_option]
  change (1 : ℚ) * c (b, G.erase e.1 j) +
    (∑ p : ↑(G.groups j), (p.val : ℚ) * c (b, G.fill e.1 j p)) = _
  rw [one_mul, G.erase_fixed e]

def lineImage (j : Fin D) (t : Bool × G.Line j) : ℕ :=
  G.axisImage j (t.1, t.2.1)

theorem marker_sum (c : G.TaggedFace → ℚ) (n : ℕ) :
    (∑ t : G.TaggedFace, (pairCoeff G.marker (G.period t) n : ℚ) * c t) =
      ∑ e : G.Face, if G.period (true, e) = n then G.markerBlock c e else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [pairCoeff, G.marker_lcm_period, G.marker_gcd_period]
  by_cases h : G.period (true, e) = n <;> simp [h, markerBlock, tagFactor, add_comm]

theorem CoprimeProjections_private_axis_sum (c : G.TaggedFace → ℚ) (j : Fin D) (n : ℕ) :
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
  rw [G.marker_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => G.CoprimeProjections_private_axis_sum c j n


end ExplicitDivision.CoprimeGrid
