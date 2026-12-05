module

public import Mathlib
public import ExplicitDivision.CycleSums
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.Pi

/-! Pairwise coprime axis lengths, with arbitrary genuine divisor labels. -/

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

structure CoprimeGrid (D : ℕ) where
  axisLength : Fin D → ℕ
  axis_gt_one : ∀ j, 1 < axisLength j
  axes_coprime : ∀ ⦃j k⦄, j ≠ k → (axisLength j).Coprime (axisLength k)
  groups : Fin D → Finset ℕ
  groups_nonempty : ∀ j, (groups j).Nonempty
  label_gt_one : ∀ j p, p ∈ groups j → 1 < p
  label_dvd : ∀ j p, p ∈ groups j → p ∣ axisLength j
  marker : ℕ
  marker_gt_one : 1 < marker
  marker_coprime_axis : ∀ j, marker.Coprime (axisLength j)

namespace CoprimeGrid

variable {D : ℕ} (G : CoprimeGrid D)

theorem marker_pos : 0 < G.marker := by have := G.marker_gt_one; omega
theorem marker_ne_one : G.marker ≠ 1 := G.marker_gt_one.ne'
theorem axisLength_pos (j : Fin D) : 0 < G.axisLength j :=
  lt_trans Nat.zero_lt_one (G.axis_gt_one j)

noncomputable def divisor : CycleSum ℕ :=
  Finsupp.single G.marker 1 + ∑ j, Finsupp.single (G.axisLength j) 1

abbrev Face := ∀ j : Fin D, ↑(insert 1 (G.groups j))
abbrev Site := ∀ j : Fin D, ↑(G.groups j)
abbrev TaggedFace := Bool × G.Face

def siteFace (v : G.Site) : G.Face :=
  fun j => ⟨v j, Finset.mem_insert_of_mem (v j).2⟩

def setLabel (e : G.Face) (j : Fin D) (p : ↑(insert 1 (G.groups j))) : G.Face :=
  Function.update e j p

def unspecified (j : Fin D) : ↑(insert 1 (G.groups j)) := ⟨1, Finset.mem_insert_self _ _⟩

def erase (e : G.Face) (j : Fin D) : G.Face := G.setLabel e j (G.unspecified j)

def fill (e : G.Face) (j : Fin D) (p : ↑(G.groups j)) : G.Face :=
  G.setLabel e j ⟨p, Finset.mem_insert_of_mem p.2⟩

@[simp] theorem setLabel_same (e : G.Face) (j : Fin D) (p : ↑(insert 1 (G.groups j))) :
    G.setLabel e j p j = p := by simp [setLabel]

@[simp] theorem setLabel_other (e : G.Face) {j k : Fin D}
    (p : ↑(insert 1 (G.groups j))) (h : k ≠ j) :
    G.setLabel e j p k = e k := by simp [setLabel, Function.update_of_ne h]

theorem label_one_or_mem (e : G.Face) (j : Fin D) :
    (e j : ℕ) = 1 ∨ (e j : ℕ) ∈ G.groups j := Finset.mem_insert.mp (e j).2

theorem label_pos (e : G.Face) (j : Fin D) : 0 < (e j : ℕ) := by
  rcases G.label_one_or_mem e j with h | h
  · simp [h]
  · exact by have := G.label_gt_one j _ h; omega

theorem group_label_ne_one {j : Fin D} (p : ↑(G.groups j)) : (p : ℕ) ≠ 1 :=
  (G.label_gt_one j p p.2).ne'

def faceLength (e : G.Face) : ℕ := ∏ j, (e j : ℕ)
def tagFactor (tag : Bool) : ℕ := if tag then G.marker else 1
def period (t : G.TaggedFace) : ℕ := G.tagFactor t.1 * G.faceLength t.2

theorem faceLength_pos (e : G.Face) : 0 < G.faceLength e :=
  Finset.prod_pos fun j _ => G.label_pos e j

theorem tagFactor_pos (tag : Bool) : 0 < G.tagFactor tag := by
  cases tag <;> simp [tagFactor, G.marker_pos]

theorem period_pos (t : G.TaggedFace) : 0 < G.period t :=
  Nat.mul_pos (G.tagFactor_pos t.1) (G.faceLength_pos t.2)

theorem label_dvd_axis (e : G.Face) (j : Fin D) : (e j : ℕ) ∣ G.axisLength j := by
  rcases G.label_one_or_mem e j with h | h
  · simp [h]
  · exact G.label_dvd j _ h

theorem faceLength_split (e : G.Face) (j : Fin D) :
    G.faceLength e = (e j : ℕ) * G.faceLength (G.erase e j) := by
  have h := Finset.mul_prod_erase Finset.univ (fun k => (e k : ℕ)) (Finset.mem_univ j)
  have h' := Finset.mul_prod_erase Finset.univ (fun k => (G.erase e j k : ℕ))
    (Finset.mem_univ j)
  change (G.erase e j j : ℕ) * ∏ k ∈ Finset.univ.erase j, (G.erase e j k : ℕ) =
    G.faceLength (G.erase e j) at h'
  have hlabel : (G.erase e j j : ℕ) = 1 := by simp [erase, unspecified]
  rw [hlabel, one_mul] at h'
  calc
    G.faceLength e = (e j : ℕ) * ∏ k ∈ Finset.univ.erase j, (e k : ℕ) := h.symm
    _ = _ := by
      rw [← h']
      congr 1
      exact Finset.prod_congr rfl fun k hk =>
        congrArg Subtype.val (G.setLabel_other e (G.unspecified j) (Finset.mem_erase.mp hk).1).symm

theorem faceLength_coprime_marker (e : G.Face) :
    G.marker.Coprime (G.faceLength e) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro j _
  exact (G.marker_coprime_axis j).coprime_dvd_right (G.label_dvd_axis e j)

theorem erase_coprime_axis (e : G.Face) (j : Fin D) :
    (G.faceLength (G.erase e j)).Coprime (G.axisLength j) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro k _
  by_cases hk : k = j
  · subst k
    simp [erase, unspecified]
  · rw [erase, setLabel_other _ _ _ hk]
    exact (G.axes_coprime hk).coprime_dvd_left (G.label_dvd_axis e k)

def axisImage (j : Fin D) (t : G.TaggedFace) : ℕ :=
  G.axisLength j * G.period (t.1, G.erase t.2 j)

theorem period_split (t : G.TaggedFace) (j : Fin D) :
    G.period t = (t.2 j : ℕ) * G.period (t.1, G.erase t.2 j) := by
  unfold period
  rw [G.faceLength_split t.2 j]
  simp only [Nat.mul_left_comm]

theorem axis_gcd_period (j : Fin D) (t : G.TaggedFace) :
    (G.axisLength j).gcd (G.period t) = (t.2 j : ℕ) := by
  have htag : (G.tagFactor t.1).Coprime (G.axisLength j) := by
    rcases t with ⟨b, e⟩
    cases b
    · simp [tagFactor]
    · exact G.marker_coprime_axis j
  have hrest : (G.period (t.1, G.erase t.2 j)).Coprime (G.axisLength j) :=
    htag.mul_left (G.erase_coprime_axis t.2 j)
  rw [G.period_split t j, hrest.gcd_mul_right_cancel_right,
    Nat.gcd_eq_right (G.label_dvd_axis t.2 j)]

theorem axis_lcm_period (j : Fin D) (t : G.TaggedFace) :
    (G.axisLength j).lcm (G.period t) = G.axisImage j t := by
  apply Nat.eq_of_mul_eq_mul_left (G.label_pos t.2 j)
  calc
    _ = G.axisLength j * G.period t := by rw [← G.axis_gcd_period j t, Nat.gcd_mul_lcm]
    _ = _ := by
      conv_lhs => rw [G.period_split t j, Nat.mul_left_comm]
      rfl

theorem marker_gcd_period (t : G.TaggedFace) :
    G.marker.gcd (G.period t) = G.tagFactor t.1 := by
  rcases t with ⟨b, e⟩
  cases b
  · simpa [period, tagFactor] using (G.faceLength_coprime_marker e).gcd_eq_one
  · exact Nat.gcd_eq_left ⟨G.faceLength e, rfl⟩

theorem marker_lcm_period (t : G.TaggedFace) :
    G.marker.lcm (G.period t) = G.period (true, t.2) := by
  rcases t with ⟨b, e⟩
  cases b
  · simpa [period, tagFactor] using (G.faceLength_coprime_marker e).lcm_eq_mul
  · exact Nat.lcm_eq_right ⟨G.faceLength e, rfl⟩

theorem marker_dvd_period (t : G.TaggedFace) :
    G.marker ∣ G.period t ↔ t.1 = true := by
  rw [← Nat.gcd_eq_left_iff_dvd, G.marker_gcd_period]
  rcases t with ⟨b, e⟩
  cases b <;> simp [tagFactor, Ne.symm G.marker_ne_one]

theorem period_injective : Function.Injective G.period := by
  intro t u he
  have htag : t.1 = u.1 := by
    have h := (G.marker_dvd_period t).symm.trans (he ▸ G.marker_dvd_period u)
    cases ht : t.1 <;> cases hu : u.1 <;> simp_all
  refine Prod.ext htag ?_
  funext j
  apply Subtype.ext
  rw [← G.axis_gcd_period j t, ← G.axis_gcd_period j u, he]

abbrev Line (j : Fin D) := {e : G.Face // e j = G.unspecified j}

@[simp] theorem erase_same (e : G.Face) (j : Fin D) :
    G.erase e j j = G.unspecified j := by simp [erase]

theorem erase_fixed {j : Fin D} (e : G.Line j) :
    G.erase e.1 j = e.1 := by
  funext k
  by_cases hk : k = j
  · subst k
    rw [G.erase_same, e.2]
  · exact G.setLabel_other e.1 (G.unspecified j) hk

theorem erase_setLabel (e : G.Face) (j : Fin D) (p : ↑(insert 1 (G.groups j))) :
    G.erase (G.setLabel e j p) j = G.erase e j := by
  funext k
  by_cases hk : k = j
  · subst k
    simp
  · simp [erase, hk]

/-- Every face is a line with one additional label, which may be 1. -/
def lineEquiv (j : Fin D) :
    G.Face ≃ G.Line j × ↑(insert 1 (G.groups j)) where
  toFun e := (⟨G.erase e j, G.erase_same e j⟩, e j)
  invFun u := G.setLabel u.1.1 j u.2
  left_inv e := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [erase, hk]
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      exact (G.erase_setLabel u.1.1 j u.2).trans (G.erase_fixed u.1)
    · simp


end CoprimeGrid
end ExplicitDivision
