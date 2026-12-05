module

public import Mathlib
public import ExplicitDivision.CoprimeProjections
public import Mathlib.Tactic.Linarith

/-! Weighted face sums, alternating slacks, and the forward identity of Lemma 2. -/

@[expose] public section

namespace ExplicitDivision.CoprimeGrid

open scoped BigOperators

variable {D : ℕ} (G : CoprimeGrid D)

/-- Local factor of the weight: a free coordinate supplies its site label.
A disagreement at a fixed coordinate gives weight zero. -/
def localWeight (e : G.Face) (v : G.Site) (j : Fin D) : ℕ :=
  if (e j : ℕ) = 1 then v j else if (e j : ℕ) = (v j : ℕ) then 1 else 0

def faceWeight (e : G.Face) (v : G.Site) : ℕ := ∏ j, G.localWeight e v j

def Extends (v : G.Site) (e : G.Face) : Prop :=
  ∀ j, (e j : ℕ) ≠ 1 → (e j : ℕ) = (v j : ℕ)

open scoped Classical in
/-- Multiplying the weight by the face length leaves the site length on incidence. -/
theorem length_mul_faceWeight (e : G.Face) (v : G.Site) :
    G.faceLength e * G.faceWeight e v =
      if G.Extends v e then G.faceLength (G.siteFace v) else 0 := by
  classical
  by_cases h : G.Extends v e
  · rw [if_pos h]
    unfold faceLength faceWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : (e j : ℕ) = 1
    · simp [localWeight, siteFace, hj]
    · simp [localWeight, siteFace, h j hj, G.group_label_ne_one (v j)]
  · rw [if_neg h]
    simp only [Extends, not_forall] at h
    obtain ⟨j, hfree, hne⟩ := h
    have hz : G.faceWeight e v = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [localWeight, hfree, hne])
    simp [hz]

open scoped Classical in
/-- The product of local weights implements the quotient d_v / d_e in (2). -/
theorem faceWeight_eq (e : G.Face) (v : G.Site) :
    G.faceWeight e v = if G.Extends v e then G.faceLength (G.siteFace v) / G.faceLength e else 0 := by
  have h := congrArg (fun n => n / G.faceLength e) (G.length_mul_faceWeight e v)
  try dsimp only at h
  rw [Nat.mul_comm, Nat.mul_div_cancel _ (G.faceLength_pos e)] at h
  simpa only [ite_div, Nat.zero_div] using h

noncomputable def faceSum (e : G.Face) (x : G.Site → ℚ) : ℚ :=
  ∑ v : G.Site, (G.faceWeight e v : ℚ) * x v

theorem faceWeight_site (u v : G.Site) :
    G.faceWeight (G.siteFace u) v = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst v
    simp [faceWeight, localWeight, siteFace, G.group_label_ne_one]
  · rw [if_neg h]
    have hne : ¬ ∀ j, (u j : ℕ) = (v j : ℕ) := by
      intro he
      exact h (funext fun j => Subtype.ext (he j))
    obtain ⟨j, hj⟩ := not_forall.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [localWeight, siteFace, G.group_label_ne_one, hj])

theorem faceSum_site (v : G.Site) (x : G.Site → ℚ) :
    G.faceSum (G.siteFace v) x = x v := by
  classical
  simp [faceSum, G.faceWeight_site]

theorem CoprimeIntervals_private_split_weight (e : G.Face) (v : G.Site) (j : Fin D)
    (p : ↑(insert 1 (G.groups j))) :
    G.faceWeight (G.setLabel e j p) v =
      (if p.val = 1 then (v j : ℕ) else if p.val = (v j : ℕ) then 1 else 0) *
        ∏ k ∈ Finset.univ.erase j, G.localWeight e v k := by
  unfold faceWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [localWeight, setLabel_same]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [G.setLabel_other e p (Finset.mem_erase.mp hk).1]

theorem faceSum_split (j : Fin D) (e : G.Line j) (x : G.Site → ℚ) :
    G.faceSum e.1 x =
      ∑ p : ↑(G.groups j), (p.val : ℚ) * G.faceSum (G.fill e.1 j p) x := by
  classical
  unfold faceSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let rest := ∏ k ∈ Finset.univ.erase j, G.localWeight e.1 v k
  have hfree : G.faceWeight e.1 v = (v j : ℕ) * rest := by
    have h := G.CoprimeIntervals_private_split_weight e.1 v j (G.unspecified j)
    change G.faceWeight (G.erase e.1 j) v = (v j : ℕ) * rest at h
    rwa [G.erase_fixed e] at h
  have hfilled (p : ↑(G.groups j)) :
      G.faceWeight (G.fill e.1 j p) v = if p = v j then rest else 0 := by
    have hval (p : ↑(G.groups j)) : (p.val = (v j).val) ↔ p = v j :=
      ⟨Subtype.ext, congrArg Subtype.val⟩
    simpa [fill, G.group_label_ne_one p, hval] using
      G.CoprimeIntervals_private_split_weight e.1 v j ⟨p, Finset.mem_insert_of_mem p.2⟩
  simp only [hfree, hfilled]
  rw [Finset.sum_eq_single_of_mem (v j) (Finset.mem_univ _)]
  · simp [Nat.cast_mul, mul_assoc]
  · intro p _ hp
    simp [hp]

def freeCount (e : G.Face) : ℕ := (Finset.univ.filter fun j => (e j : ℕ) = 1).card

theorem freeCount_fill (j : Fin D) (e : G.Line j) (p : ↑(G.groups j)) :
    G.freeCount e.1 = G.freeCount (G.fill e.1 j p) + 1 := by
  let free := Finset.univ.filter fun k => (e.1 k : ℕ) = 1
  have hj : j ∈ free := by simp [free, e.2, unspecified]
  have heq : (Finset.univ.filter fun k => (G.fill e.1 j p k : ℕ) = 1) = free.erase j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [fill, G.group_label_ne_one p]
    · simp [fill, hk, free]
  unfold freeCount
  rw [heq, Finset.card_erase_of_mem hj]
  change free.card = free.card - 1 + 1
  exact (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨j, hj⟩)).symm

structure Intervals where
  capacity : G.Site → ℕ
  lower : G.Face → ℕ
  upper : G.Face → ℕ
  ordered : ∀ e, lower e ≤ upper e
  upper_bound : ∀ e, (upper e : ℚ) ≤ G.faceSum e (fun v => capacity v)
  lower_site : ∀ v, lower (G.siteFace v) = 0
  upper_site : ∀ v, upper (G.siteFace v) = capacity v

namespace Intervals

variable {G : CoprimeGrid D} (I : G.Intervals)

def Feasible (x : G.Site → ℚ) : Prop :=
  ∀ e, (I.lower e : ℚ) ≤ G.faceSum e x ∧ G.faceSum e x ≤ (I.upper e : ℚ)

def width (e : G.Face) : ℚ := (I.upper e : ℚ) - I.lower e

noncomputable def slack (x : G.Site → ℚ) (e : G.Face) : ℚ :=
  if Even (G.freeCount e) then G.faceSum e x - I.lower e else I.upper e - G.faceSum e x

noncomputable def coefficients (x : G.Site → ℚ) (t : G.TaggedFace) : ℚ :=
  if t.1 then I.slack x t.2 else (G.marker : ℚ) * (I.width t.2 - I.slack x t.2)

noncomputable def Y (x : G.Site → ℚ) : CycleSum ℚ := G.assemble (I.coefficients x)

noncomputable def target (n : ℕ) : ℚ := productCoeff (G.divisorOver ℚ) (I.Y 0) n

theorem Y_zero (x : G.Site → ℚ) : I.Y x 0 = 0 := by
  rw [Y, assemble, fromCycles_apply]
  exact Finset.sum_eq_zero fun t _ => if_neg (G.period_pos t).ne'

theorem CoprimeIntervals_private_slack_change (x : G.Site → ℚ) (e : G.Face) :
    I.slack x e - I.slack 0 e =
      if Even (G.freeCount e) then G.faceSum e x else - G.faceSum e x := by
  have hzero : G.faceSum e (0 : G.Site → ℚ) = 0 := by simp [faceSum]
  by_cases h : Even (G.freeCount e) <;> simp [slack, h, hzero]

theorem slack_line_invariant (x : G.Site → ℚ) (j : Fin D) (e : G.Line j) :
    I.slack x e.1 + (∑ p : ↑(G.groups j), (p.val : ℚ) * I.slack x (G.fill e.1 j p)) =
    I.slack 0 e.1 + ∑ p : ↑(G.groups j), (p.val : ℚ) * I.slack 0 (G.fill e.1 j p) := by
  apply sub_eq_zero.mp
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, I.CoprimeIntervals_private_slack_change]
  by_cases h : Even (G.freeCount e.1)
  · have hc (p : ↑(G.groups j)) : ¬ Even (G.freeCount (G.fill e.1 j p)) := by
      rwa [G.freeCount_fill j e p, Nat.even_add_one] at h
    simp only [h, hc, if_true, if_false, mul_neg, Finset.sum_neg_distrib]
    linarith [G.faceSum_split j e x]
  · have hc (p : ↑(G.groups j)) : Even (G.freeCount (G.fill e.1 j p)) := by
      rw [G.freeCount_fill j e p, Nat.even_add_one, not_not] at h
      exact h
    simp only [h, hc, if_true, if_false]
    linarith [G.faceSum_split j e x]

theorem markerBlock_coefficients (x : G.Site → ℚ) (e : G.Face) :
    G.markerBlock (I.coefficients x) e = (G.marker : ℚ) * I.width e := by
  simp [markerBlock, coefficients]
  ring

theorem CoprimeIntervals_private_lineBlock_coefficients (x : G.Site → ℚ) (j : Fin D)
    (b : Bool) (e : G.Line j) :
    G.lineBlock (I.coefficients x) j b e = G.lineBlock (I.coefficients 0) j b e := by
  cases b
  · simp only [G.lineBlock_split, coefficients, Bool.false_eq_true, if_false]
    have h (y : G.Site → ℚ) :
        (G.marker : ℚ) * (I.width e.1 - I.slack y e.1) +
            ∑ p : ↑(G.groups j), (p.val : ℚ) *
              ((G.marker : ℚ) * (I.width (G.fill e.1 j p) - I.slack y (G.fill e.1 j p))) =
        (G.marker : ℚ) * ((I.width e.1 + ∑ p : ↑(G.groups j),
          (p.val : ℚ) * I.width (G.fill e.1 j p)) -
          (I.slack y e.1 + ∑ p : ↑(G.groups j), (p.val : ℚ) * I.slack y (G.fill e.1 j p))) := by
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
      have rearrange (p : ↑(G.groups j)) (a : ℚ) :
          (p.val : ℚ) * ((G.marker : ℚ) * a) = (G.marker : ℚ) * ((p.val : ℚ) * a) := by ring
      simp only [rearrange]
      ring
    rw [h, h, I.slack_line_invariant]
  · simpa only [G.lineBlock_split, coefficients, if_true] using I.slack_line_invariant x j e

/-- Lemma 2(a), first assertion, for every rational array. -/
theorem product_independent (x : G.Site → ℚ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (I.Y x) n = I.target n := by
  simp only [target, Y, G.product_assemble, I.markerBlock_coefficients, I.CoprimeIntervals_private_lineBlock_coefficients]

theorem coefficients_nonnegative_iff (x : G.Site → ℚ) :
    (∀ t, 0 ≤ I.coefficients x t) ↔ I.Feasible x := by
  have hmark : (0 : ℚ) < G.marker := by exact_mod_cast G.marker_pos
  constructor
  · intro h e
    have hLower : 0 ≤ I.slack x e := h (true, e)
    have hUpper : I.slack x e ≤ I.width e :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right (h (false, e)) hmark)
    by_cases he : Even (G.freeCount e) <;>
      simp only [width, slack, he, if_true, if_false] at hLower hUpper <;>
      constructor <;> linarith
  · intro hx t
    obtain ⟨hL, hR⟩ := hx t.2
    have hl : 0 ≤ I.slack x t.2 := by
      by_cases he : Even (G.freeCount t.2) <;> simp [slack, he, hL, hR]
    have hu : 0 ≤ I.width t.2 - I.slack x t.2 := by
      by_cases he : Even (G.freeCount t.2) <;> simp only [width, slack, he, if_true, if_false] <;>
        linarith
    rcases t with ⟨b, e⟩
    cases b
    · exact mul_nonneg hmark.le hu
    · exact hl

theorem Y_nonnegative {x : G.Site → ℚ} (hx : I.Feasible x) (n : ℕ) : 0 ≤ I.Y x n := by
  rw [Y, assemble, fromCycles_apply]
  apply Finset.sum_nonneg
  intro t _
  split
  · exact (I.coefficients_nonnegative_iff x).mpr hx t
  · exact le_rfl

/-- A feasible rational array suffices for nonnegativity of the common target. -/
theorem target_nonnegative (h : ∃ x, I.Feasible x) (n : ℕ) : 0 ≤ I.target n := by
  obtain ⟨x, hx⟩ := h
  rw [← I.product_independent x n]
  refine productCoeff_nonnegative _ _ n ?_ (I.Y_nonnegative hx)
  intro a
  rw [divisorOver, fromCycles_apply]
  apply Finset.sum_nonneg
  intro i _
  split <;> norm_num

end Intervals
end ExplicitDivision.CoprimeGrid
