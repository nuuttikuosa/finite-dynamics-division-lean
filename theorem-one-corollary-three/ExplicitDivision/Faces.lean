module

public import Mathlib
public import ExplicitDivision.Support
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Faces and their images under the divisor cycles. -/

@[expose] public section

namespace ExplicitDivision.PrimeGrid

open scoped BigOperators

variable {D : ℕ} (G : PrimeGrid D)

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
  · exact (G.groupPrime j _ h).pos

theorem group_label_ne_one {j : Fin D} (p : ↑(G.groups j)) : (p : ℕ) ≠ 1 :=
  (G.groupPrime j p p.2).ne_one

def faceLength (e : G.Face) : ℕ := ∏ j, (e j : ℕ)
def tagFactor (tag : Bool) : ℕ := if tag then G.marker else 1
def period (t : G.TaggedFace) : ℕ := G.tagFactor t.1 * G.faceLength t.2

theorem faceLength_pos (e : G.Face) : 0 < G.faceLength e :=
  Finset.prod_pos fun j _ => G.label_pos e j

theorem tagFactor_pos (tag : Bool) : 0 < G.tagFactor tag := by
  cases tag <;> simp [tagFactor, G.markerPrime.pos]

theorem period_pos (t : G.TaggedFace) : 0 < G.period t :=
  Nat.mul_pos (G.tagFactor_pos t.1) (G.faceLength_pos t.2)

theorem label_dvd_axis (e : G.Face) (j : Fin D) : (e j : ℕ) ∣ G.axisLength j := by
  rcases G.label_one_or_mem e j with h | h
  · simp [h]
  · exact G.prime_dvd_axis h

theorem period_dvd_ambient (t : G.TaggedFace) : G.period t ∣ G.ambientLength := by
  have hg : G.tagFactor t.1 ∣ G.marker := by
    rcases t with ⟨b, e⟩
    cases b <;> simp [tagFactor]
  exact Nat.mul_dvd_mul hg (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => G.label_dvd_axis t.2 j)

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
  rcases G.label_one_or_mem e j with hj | hj
  · simp [hj]
  · exact (Nat.coprime_primes G.markerPrime (G.groupPrime j _ hj)).mpr
      (fun he => G.markerOutside j (he.symm ▸ hj))

theorem marker_coprime_axis (j : Fin D) : G.marker.Coprime (G.axisLength j) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (Nat.coprime_primes G.markerPrime (G.groupPrime j _ hp)).mpr
    (fun he => G.markerOutside j (he.symm ▸ hp))

theorem erase_coprime_axis (e : G.Face) (j : Fin D) :
    (G.faceLength (G.erase e j)).Coprime (G.axisLength j) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro k _
  by_cases hk : k = j
  · subst k
    simp [erase, unspecified]
  · rw [erase, setLabel_other _ _ _ hk]
    rcases G.label_one_or_mem e k with h | h
    · simp [h]
    · apply (G.groupPrime k _ h).coprime_iff_not_dvd.mpr
      exact G.avoids_other_axis hk h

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
  cases b <;> simp [tagFactor, Ne.symm G.markerPrime.ne_one]

theorem period_injective : Function.Injective G.period := by
  intro t u he
  have htag : t.1 = u.1 := by
    have h := (G.marker_dvd_period t).symm.trans (he ▸ G.marker_dvd_period u)
    cases ht : t.1 <;> cases hu : u.1 <;> simp_all
  refine Prod.ext htag ?_
  funext j
  apply Subtype.ext
  rw [← G.axis_gcd_period j t, ← G.axis_gcd_period j u, he]

theorem period_uses_at_most_one (t : G.TaggedFace) (j : Fin D) :
    ¬ G.UsesTwo j (G.period t) := by
  rintro ⟨p, hp, q, hq, hpq, hpb, hqb⟩
  have hp' := Nat.dvd_gcd (G.prime_dvd_axis hp) hpb
  have hq' := Nat.dvd_gcd (G.prime_dvd_axis hq) hqb
  rw [G.axis_gcd_period] at hp' hq'
  rcases G.label_one_or_mem t.2 j with h | h
  · exact (G.groupPrime j _ hp).not_dvd_one (h ▸ hp')
  · have he := G.groupPrime j _ h
    exact hpq (((Nat.prime_dvd_prime_iff_eq (G.groupPrime j _ hp) he).mp hp').trans
      ((Nat.prime_dvd_prime_iff_eq (G.groupPrime j _ hq) he).mp hq').symm)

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

theorem axisImage_uses_two (j : Fin D) (t : G.TaggedFace) :
    G.UsesTwo j (G.axisImage j t) :=
  UsesTwo.of_dvd G (G.axis_uses_two j) ⟨_, rfl⟩

theorem axisImage_avoids_other (j k : Fin D) (hk : k ≠ j) (t : G.TaggedFace) :
    ¬ G.UsesTwo k (G.axisImage j t) := by
  rw [← G.axis_lcm_period]
  intro h
  exact G.period_uses_at_most_one t k
    (G.usesTwo_of_lcm (fun _ hp => G.avoids_other_axis hk hp) h)

theorem axisImage_is_not_period (j : Fin D) (t u : G.TaggedFace) :
    G.axisImage j t ≠ G.period u := by
  intro h
  exact G.period_uses_at_most_one u j (h ▸ G.axisImage_uses_two j t)

theorem axisImage_ne_other_axis {j k : Fin D} (hk : k ≠ j) (t u : G.TaggedFace) :
    G.axisImage j t ≠ G.axisImage k u := by
  intro h
  exact G.axisImage_avoids_other j k hk t (h.symm ▸ G.axisImage_uses_two k u)

theorem axisImage_injective_on_lines (j : Fin D) (b c : Bool) (e f : G.Line j)
    (h : G.axisImage j (b, e.1) = G.axisImage j (c, f.1)) : b = c ∧ e = f := by
  have hp := G.period_injective (Nat.eq_of_mul_eq_mul_left (G.axisLength_pos j) h)
  exact ⟨congrArg Prod.fst hp, Subtype.ext (by
    simpa only [G.erase_fixed] using congrArg Prod.snd hp)⟩

end ExplicitDivision.PrimeGrid
