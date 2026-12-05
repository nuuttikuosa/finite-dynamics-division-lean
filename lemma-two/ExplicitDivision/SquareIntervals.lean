module

public import ExplicitDivision.SquareProjections

@[expose] public section

namespace ExplicitDivision.SquareGrid

open scoped BigOperators

variable {D : ℕ} (G : SquareGrid D)

def siteFace (v : Site D) : Face D := fun j => (v j).succ

def Extends (v : Site D) (e : Face D) : Prop :=
  ∀ j, e j = 0 ∨ e j = siteFace v j

instance (v : Site D) (e : Face D) : Decidable (Extends v e) := by
  unfold Extends
  infer_instance

def labelWeight (j : Fin D) (k : Fin 3) (v : Site D) : ℕ :=
  if k = 0 then (G.prime j)^(siteFace v j).val
  else if k = siteFace v j then 1 else 0

def faceWeight (e : Face D) (v : Site D) : ℕ :=
  ∏ j, G.labelWeight j (e j) v

theorem faceLength_eq (e : Face D) :
    G.faceLength e = ∏ j : Fin D, (G.prime j)^(e j).val := by
  simp [faceLength,period,length,exponents,base,layer,Fintype.prod_option]

theorem length_mul_faceWeight (e : Face D) (v : Site D) :
    G.faceLength e * G.faceWeight e v =
      if Extends v e then G.faceLength (siteFace v) else 0 := by
  classical
  by_cases h : Extends v e
  · rw [if_pos h, faceLength_eq, faceLength_eq, faceWeight, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rcases h j with hj | hj
    · simp [hj,labelWeight]
    · simp [hj,labelWeight,siteFace]
  · rw [if_neg h]
    suffices hw : G.faceWeight e v = 0 by rw [hw,mul_zero]
    unfold Extends at h
    push_neg at h
    obtain ⟨j,h₀,h₁⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [labelWeight,h₀,h₁])

theorem faceWeight_eq (e : Face D) (v : Site D) :
    G.faceWeight e v = if Extends v e then G.faceLength (siteFace v) / G.faceLength e else 0 := by
  classical
  have hp := G.period_pos (false,e)
  change 0 < G.faceLength e at hp
  have h := G.length_mul_faceWeight e v
  by_cases he : Extends v e
  · rw [if_pos he] at h ⊢
    rw [← h, Nat.mul_div_cancel_left _ hp]
  · rw [if_neg he] at h ⊢
    exact (Nat.mul_eq_zero.mp h).resolve_left hp.ne'

theorem faceWeight_site (u v : Site D) :
    G.faceWeight (siteFace u) v = if u = v then 1 else 0 := by
  classical
  have he : Extends v (siteFace u) ↔ u = v := by
    constructor
    · intro h
      funext j
      rcases h j with hj | hj
      · exact (Fin.succ_ne_zero _ hj).elim
      · exact Fin.succ_injective _ hj
    · rintro rfl j
      exact Or.inr rfl
  have hp := G.period_pos (false,siteFace u)
  change 0 < G.faceLength (siteFace u) at hp
  by_cases huv : u = v
  · subst v
    rw [faceWeight_eq,if_pos (he.mpr rfl),if_pos rfl,Nat.div_self hp]
  · rw [faceWeight_eq,if_neg (huv ∘ he.mp),if_neg huv]

def faceSum {R : Type*} [Semiring R] (e : Face D) (x : Site D → R) : R :=
  ∑ v, (G.faceWeight e v : R)*x v

theorem faceSum_site {R : Type*} [Semiring R] (v : Site D) (x : Site D → R) :
    G.faceSum (siteFace v) x = x v := by
  classical
  rw [faceSum,Finset.sum_eq_single v]
  · simp [faceWeight_site]
  · intro j _ hj
    simp [faceWeight_site,Ne.symm hj]
  · simp

theorem faceSum_zero {R : Type*} [Semiring R] (e : Face D) :
    G.faceSum e (fun _ => (0:R)) = 0 := by simp [faceSum]

theorem weight_update (e : Face D) (j : Fin D) (k : Fin 3) (v : Site D) :
    G.faceWeight (update e j k) v =
      G.labelWeight j k v * ∏ i ∈ Finset.univ.erase j, G.labelWeight i (e i) v := by
  classical
  rw [faceWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), update_at]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [update_other _ (Finset.mem_erase.mp hi).1]

theorem weight_split (e : Face D) (j : Fin D) (v : Site D) :
    G.faceWeight (update e j 0) v =
      ∑ k : Fin 2, (G.prime j)^k.succ.val * G.faceWeight (update e j k.succ) v := by
  classical
  rw [Finset.sum_eq_single (v j)]
  · rw [weight_update,weight_update]
    simp [labelWeight,siteFace]
  · intro k _ hk
    simp [weight_update,labelWeight,siteFace,hk,Fin.succ_ne_zero]
  · simp

theorem faceSum_split (e : Face D) (j : Fin D) (x : Site D → ℚ) :
    G.faceSum (update e j 0) x =
      ∑ k : Fin 2, ((G.prime j)^k.succ.val : ℕ) * G.faceSum (update e j k.succ) x := by
  classical
  unfold faceSum
  simp only [G.weight_split, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def free (e : Face D) : Finset (Fin D) := Finset.univ.filter fun j => e j = 0

def freeCount (e : Face D) : ℕ := (free e).card

theorem update_same (e : Face D) (j : Fin D) : update e j (e j) = e := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · exact update_other _ h _

theorem free_fill (e : Face D) (j : Fin D) (k : Fin 2) (he : e j = 0) :
    freeCount e = freeCount (update e j k.succ) + 1 := by
  have hf : free (update e j k.succ) = (free e).erase j := by
    ext i
    by_cases h : i = j
    · subst i
      simp [free,Fin.succ_ne_zero]
    · simp [free,h,update_other _ h]
  have hj : j ∈ free e := by simp [free,he]
  have hh := Finset.card_erase_add_one hj
  simpa only [freeCount,hf] using hh.symm

theorem freeCount_full (v : Site D) : freeCount (siteFace v) = 0 := by
  simp [freeCount,free,siteFace,Fin.succ_ne_zero]

theorem full_of_no_free (e : Face D) (he : ∀ j, e j ≠ 0) :
    ∃ v : Site D, siteFace v = e := by
  let v : Site D := fun j => ⟨(e j).val - 1, by have := (e j).isLt; omega⟩
  refine ⟨v, ?_⟩
  funext j
  apply Fin.ext
  have hn : (e j).val ≠ 0 := fun h => he j (Fin.ext h)
  change (e j).val - 1 + 1 = (e j).val
  omega

structure Intervals (G : SquareGrid D) where
  capacity : Site D → ℕ
  lower : Face D → ℕ
  upper : Face D → ℕ
  ordered : ∀ e, lower e ≤ upper e
  upper_le : ∀ e, upper e ≤ G.faceSum e capacity
  lower_site : ∀ v, lower (siteFace v) = 0
  upper_site : ∀ v, upper (siteFace v) = capacity v

namespace Intervals

variable {G : SquareGrid D} (I : G.Intervals)

def Feasible (x : Site D → ℚ) : Prop :=
  ∀ e, (I.lower e : ℚ) ≤ G.faceSum e x ∧ G.faceSum e x ≤ (I.upper e : ℚ)

def width {R : Type*} [Ring R] (e : Face D) : R := (I.upper e : R) - I.lower e

def slack {R : Type*} [Ring R] (x : Site D → R) (e : Face D) : R :=
  if Even (freeCount e) then G.faceSum e x - I.lower e else (I.upper e : R) - G.faceSum e x

def coeff {R : Type*} [Ring R] (x : Site D → R) (t : TaggedFace D) : R :=
  if t.1 then I.slack x t.2 else 4*(I.width t.2 - I.slack x t.2)

noncomputable def Y {R : Type*} [Ring R] (x : Site D → R) : CycleSum R :=
  G.assemble (I.coeff x)

theorem slack_site {R : Type*} [Ring R] (x : Site D → R) (v : Site D) :
    I.slack x (siteFace v) = x v := by
  simp [slack,freeCount_full,G.faceSum_site,I.lower_site]

theorem feasible_iff_nonnegative_coeff (x : Site D → ℚ) :
    I.Feasible x ↔ ∀ t, 0 ≤ I.coeff x t := by
  constructor
  · intro h
    rintro ⟨b,e⟩
    obtain ⟨hl,hu⟩ := h e
    cases b <;> unfold coeff width slack <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      split <;> linarith
  · intro h e
    have h₁ := h (true,e)
    have h₀ := h (false,e)
    simp only [coeff,width,if_true,Bool.false_eq_true,if_false] at h₁ h₀
    unfold slack at h₁ h₀
    split at h₁ <;> (split at h₀ <;> first | contradiction | constructor <;> linarith)

theorem feasible_iff_nonnegative_Y (x : Site D → ℚ) :
    I.Feasible x ↔ ∀ k, 0 ≤ I.Y x k := by
  rw [I.feasible_iff_nonnegative_coeff]
  constructor
  · intro h k
    rw [Y,assemble,fromCycles_apply]
    apply Finset.sum_nonneg
    intro t _
    split
    · exact h t
    · exact le_rfl
  · intro h t
    simpa only [Y,G.assemble_at] using h (G.period t)

end Intervals
end ExplicitDivision.SquareGrid
