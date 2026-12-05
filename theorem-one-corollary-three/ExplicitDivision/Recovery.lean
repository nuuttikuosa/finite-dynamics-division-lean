module

public import Mathlib
public import ExplicitDivision.Intervals

/-! The integral target and the inverse of the interval construction. -/

@[expose] public section

namespace ExplicitDivision.PrimeGrid

open scoped BigOperators

variable {D : ℕ} {G : PrimeGrid D}

namespace Intervals

variable (I : G.Intervals)

noncomputable def Recovery_private_faceSumInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  ∑ v : G.Site, (G.faceWeight e v : ℤ) * (x v : ℤ)

theorem Recovery_private_cast_faceSumInt (x : G.Site → ℕ) (e : G.Face) :
    (Recovery_private_faceSumInt x e : ℚ) = G.faceSum e (fun v => x v) := by
  simp [Recovery_private_faceSumInt, faceSum]

noncomputable def Recovery_private_slackInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  if Even (G.freeCount e) then Recovery_private_faceSumInt x e - I.lower e
  else I.upper e - Recovery_private_faceSumInt x e

noncomputable def Recovery_private_coefficientsInt (x : G.Site → ℕ) (t : G.TaggedFace) : ℤ :=
  if t.1 then I.Recovery_private_slackInt x t.2
  else (G.marker : ℤ) * ((I.upper t.2 : ℤ) - I.lower t.2 - I.Recovery_private_slackInt x t.2)

theorem Recovery_private_cast_coefficientsInt (x : G.Site → ℕ) (t : G.TaggedFace) :
    (I.Recovery_private_coefficientsInt x t : ℚ) = I.coefficients (fun v => x v) t := by
  by_cases he : Even (G.freeCount t.2) <;>
    rcases t with ⟨b, e⟩ <;> cases b <;>
    simp [Recovery_private_coefficientsInt, Recovery_private_slackInt, coefficients, slack, width, he, Recovery_private_cast_faceSumInt]

noncomputable def Recovery_private_integralY (x : G.Site → ℕ) : CycleSum ℤ :=
  fromCycles Finset.univ G.period (I.Recovery_private_coefficientsInt x)

theorem Recovery_private_cast_integralY (x : G.Site → ℕ) :
    mapCoeffs (Int.castRingHom ℚ) (I.Recovery_private_integralY x) = I.Y (fun v => x v) := by
  rw [Recovery_private_integralY, mapCoeffs_fromCycles, Y, assemble]
  congr 1
  exact funext (I.Recovery_private_cast_coefficientsInt x)

noncomputable def signedTarget : CycleSum ℤ :=
  multiplyCycles (G.divisorOver ℤ) (I.Recovery_private_integralY 0)

/-- Every target coefficient is integral since it is computed at the zero array. -/
theorem cast_signedTarget (n : ℕ) : (I.signedTarget n : ℚ) = I.target n := by
  have hcast := productCoeff_mapCoeffs (Int.castRingHom ℚ) Int.cast_injective
    (G.divisorOver ℤ) (I.Recovery_private_integralY 0) n
  have ha : mapCoeffs (Int.castRingHom ℚ) (G.divisorOver ℤ) = G.divisorOver ℚ := by
    simp [divisorOver, mapCoeffs_fromCycles]
  rw [ha, I.Recovery_private_cast_integralY] at hcast
  rw [signedTarget, multiplyCycles_apply]
  exact hcast.symm

noncomputable def Recovery_private_naturalize (Z : CycleSum ℤ) : CycleSum ℕ :=
  Finsupp.mapRange Int.toNat (by decide) Z

theorem Recovery_private_cast_naturalize (Z : CycleSum ℤ) (n : ℕ) (h : (0 : ℚ) ≤ (Z n : ℚ)) :
    (Recovery_private_naturalize Z n : ℚ) = (Z n : ℚ) := by
  have hz : 0 ≤ Z n := by exact_mod_cast h
  change (((Z n).toNat : ℕ) : ℚ) = (Z n : ℚ)
  exact_mod_cast Int.toNat_of_nonneg hz

noncomputable def B : CycleSum ℕ := Recovery_private_naturalize I.signedTarget

theorem cast_B (hf : ∃ x, I.Feasible x) (n : ℕ) : (I.B n : ℚ) = I.target n := by
  rw [B, Recovery_private_cast_naturalize, I.cast_signedTarget]
  rw [I.cast_signedTarget]
  exact I.target_nonnegative hf n

theorem B_support (hf : ∃ x, I.Feasible x) (n : ℕ) (hn : 0 < I.B n) :
    G.TargetLength n := by
  apply G.targetLength_of_productCoeff (A := G.divisorOver ℚ) (Y := I.Y 0)
  · intro a ha
    obtain ⟨i, _, rfl⟩ := fromCycles_support _ _ _ ha
    cases i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j, rfl⟩
  · intro b hb
    obtain ⟨t, rfl⟩ := G.assemble_support _ hb
    exact ⟨G.period_dvd_ambient t, G.period_uses_at_most_one t⟩
  · change I.target n ≠ 0
    rw [← I.cast_B hf]
    exact ne_of_gt (by exact_mod_cast hn)

theorem freeCount_site (v : G.Site) : G.freeCount (G.siteFace v) = 0 := by
  simp [freeCount, siteFace, G.group_label_ne_one]

theorem slack_site (x : G.Site → ℚ) (v : G.Site) : I.slack x (G.siteFace v) = x v := by
  simp [slack, freeCount_site, G.faceSum_site, I.lower_site]

theorem B_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    ∃ n, 0 < I.B n := by
  obtain ⟨v, hv⟩ := hc
  refine ⟨G.period (true, G.siteFace v), ?_⟩
  have h : (0 : ℚ) < I.target (G.period (true, G.siteFace v)) := by
    rw [target, Y, G.product_at_marker, I.markerBlock_coefficients, width, I.upper_site,
      I.lower_site]
    simp only [Nat.cast_zero, sub_zero]
    exact mul_pos (by exact_mod_cast G.markerPrime.pos) (by exact_mod_cast hv)
  rw [← I.cast_B hf] at h
  exact_mod_cast h

/-- Read the marked coefficient of each full site. -/
def recover (X : CycleSum ℕ) (v : G.Site) : ℕ := X (G.period (true, G.siteFace v))

theorem Recovery_private_cast_quotient_product (X : CycleSum ℕ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (mapCoeffs (Nat.castRingHom ℚ) X) n =
      ((productCoeff G.divisor X n : ℕ) : ℚ) := by
  have h := productCoeff_mapCoeffs (Nat.castRingHom ℚ) Nat.cast_injective (G.divisorOver ℕ) X n
  have ha : mapCoeffs (Nat.castRingHom ℚ) (G.divisorOver ℕ) = G.divisorOver ℚ := by
    simp [divisorOver, mapCoeffs_fromCycles]
  rw [ha, G.divisorOver_nat] at h
  exact h

theorem Recovery_private_cast_quotient_is_assembled (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x)
    {X : CycleSum ℕ} (hprod : ∀ n, productCoeff G.divisor X n = I.B n) :
    mapCoeffs (Nat.castRingHom ℚ) X = G.assemble (fun t => (X (G.period t) : ℚ)) := by
  ext n
  by_cases h : ∃ t : G.TaggedFace, G.period t = n
  · obtain ⟨t, rfl⟩ := h
    rw [G.assemble_at, mapCoeffs_apply]
    rfl
  · have hX : X n = 0 := by
      by_contra hn
      obtain ⟨e, he, hn⟩ := G.quotient_period_is_face hD (I.B_support hf) hprod
        (Nat.pos_of_ne_zero hn)
      let face : G.Face := fun j => ⟨e j, Finset.mem_insert.mpr (he j)⟩
      rcases hn with hp | hp
      · exact h ⟨(false, face), by simpa [period, tagFactor, faceLength, face] using hp.symm⟩
      · exact h ⟨(true, face), by simpa [period, tagFactor, faceLength, face] using hp.symm⟩
    have hY : G.assemble (fun t => (X (G.period t) : ℚ)) n = 0 := by
      by_contra hn
      exact h (G.assemble_support _ (Finsupp.mem_support_iff.mpr hn))
    simp [hX, hY]

theorem Recovery_private_marked_induction (c d : G.TaggedFace → ℚ)
    (hsite : ∀ v, c (true, G.siteFace v) = d (true, G.siteFace v))
    (hline : ∀ j (e : G.Line j), G.lineBlock c j true e = G.lineBlock d j true e) :
    ∀ e : G.Face, c (true, e) = d (true, e) := by
  suffices h : ∀ n (e : G.Face), G.freeCount e = n → c (true, e) = d (true, e) by
    intro e
    exact h _ e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e he
    by_cases hfree : ∃ j, (e j : ℕ) = 1
    · obtain ⟨j, hj⟩ := hfree
      let line : G.Line j := ⟨e, Subtype.ext hj⟩
      have h := hline j line
      rw [G.lineBlock_split, G.lineBlock_split] at h
      have hs : (∑ p : ↑(G.groups j), (p.val : ℚ) * c (true, G.fill line.1 j p)) =
          ∑ p : ↑(G.groups j), (p.val : ℚ) * d (true, G.fill line.1 j p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hlt : G.freeCount (G.fill line.1 j p) < n := by
          have hcount := G.freeCount_fill j line p
          change G.freeCount line.1 = n at he
          omega
        rw [ih _ hlt _ rfl]
      rw [hs] at h
      exact add_right_cancel h
    · let v : G.Site := fun j => ⟨e j, (G.label_one_or_mem e j).resolve_left
        (fun hj => hfree ⟨j, hj⟩)⟩
      exact hsite v

/-- The inverse direction of Lemma 2(b) in the cycle-sum model.
The recovered integral array is feasible and reproduces every coefficient of X. -/
theorem recover_quotient (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x)
    {X : CycleSum ℕ} (hprod : ∀ n, productCoeff G.divisor X n = I.B n) :
    I.Feasible (fun v => recover X v) ∧
      mapCoeffs (Nat.castRingHom ℚ) X = I.Y (fun v => recover X v) := by
  let x : G.Site → ℚ := fun v => recover X v
  let c : G.TaggedFace → ℚ := fun t => X (G.period t)
  have hcast : mapCoeffs (Nat.castRingHom ℚ) X = G.assemble c :=
    I.Recovery_private_cast_quotient_is_assembled hD hf hprod
  have heq (n : ℕ) : productCoeff (G.divisorOver ℚ) (G.assemble c) n =
      productCoeff (G.divisorOver ℚ) (G.assemble (I.coefficients x)) n := by
    rw [← hcast, Recovery_private_cast_quotient_product, hprod, I.cast_B hf]
    exact (I.product_independent x n).symm
  have hmarker (e : G.Face) : G.markerBlock c e = G.markerBlock (I.coefficients x) e := by
    simpa only [G.product_at_marker] using heq (G.period (true, e))
  have hline (j : Fin D) (e : G.Line j) :
      G.lineBlock c j true e = G.lineBlock (I.coefficients x) j true e := by
    simpa only [G.product_at_line] using heq (G.lineImage j (true, e))
  have hsite (v : G.Site) : c (true, G.siteFace v) = I.coefficients x (true, G.siteFace v) := by
    change x v = I.slack x (G.siteFace v)
    rw [I.slack_site]
  have hmarked := Recovery_private_marked_induction c _ hsite hline
  have hcoeff : c = I.coefficients x := by
    funext t
    rcases t with ⟨b, e⟩
    cases b
    · have h := hmarker e
      simp only [markerBlock, hmarked e] at h
      exact add_right_cancel h
    · exact hmarked e
  refine ⟨(I.coefficients_nonnegative_iff x).mp ?_, ?_⟩
  · rw [← hcoeff]
    intro t
    dsimp [c]
    exact_mod_cast Nat.zero_le (X (G.period t))
  · simpa only [Y, hcoeff] using hcast

/-- The cycle multiplicities of Y(x), read as naturals for a feasible integral x. -/
noncomputable def realize (x : G.Site → ℕ) : CycleSum ℕ := Recovery_private_naturalize (I.Recovery_private_integralY x)

theorem cast_realize {x : G.Site → ℕ} (hx : I.Feasible (fun v => x v)) :
    mapCoeffs (Nat.castRingHom ℚ) (I.realize x) = I.Y (fun v => x v) := by
  ext n
  have h : (I.Recovery_private_integralY x n : ℚ) = I.Y (fun v => x v) n :=
    congrArg (fun Z : CycleSum ℚ => Z n) (I.Recovery_private_cast_integralY x)
  change (Recovery_private_naturalize (I.Recovery_private_integralY x) n : ℚ) = _
  rw [Recovery_private_cast_naturalize, h]
  rw [h]
  exact I.Y_nonnegative hx n

theorem realize_quotient {x : G.Site → ℕ} (hx : I.Feasible (fun v => x v)) (n : ℕ) :
    productCoeff G.divisor (I.realize x) n = I.B n := by
  have h := I.product_independent (fun v => x v) n
  rw [← I.cast_realize hx, Recovery_private_cast_quotient_product, ← I.cast_B ⟨_, hx⟩] at h
  exact_mod_cast h

theorem recover_realize {x : G.Site → ℕ} (hx : I.Feasible (fun v => x v)) :
    recover (I.realize x) = x := by
  funext v
  have h := congrArg (fun Z : CycleSum ℚ => Z (G.period (true, G.siteFace v)))
    (I.cast_realize hx)
  change (recover (I.realize x) v : ℚ) =
    G.assemble (I.coefficients (fun v => x v)) (G.period (true, G.siteFace v)) at h
  rw [G.assemble_at] at h
  change (recover (I.realize x) v : ℚ) = I.slack (fun v => x v) (G.siteFace v) at h
  rw [I.slack_site] at h
  exact_mod_cast h

/-- Lemma 2(b) as a bijection of feasible arrays and natural cycle sums. -/
noncomputable def quotientEquiv (hD : 2 ≤ D) (hf : ∃ x, I.Feasible x) :
    {x : G.Site → ℕ // I.Feasible (fun v => x v)} ≃
    {X : CycleSum ℕ // ∀ n, productCoeff G.divisor X n = I.B n} where
  toFun x := ⟨I.realize x.1, I.realize_quotient x.2⟩
  invFun X := ⟨recover X.1, (I.recover_quotient hD hf X.2).1⟩
  left_inv x := Subtype.ext (I.recover_realize x.2)
  right_inv X := by
    apply Subtype.ext
    ext n
    have h := I.recover_quotient hD hf X.2
    have he := (I.cast_realize h.1).trans h.2.symm
    have hn := congrArg (fun Z : CycleSum ℚ => Z n) he
    change (I.realize (recover X.1) n : ℚ) = (X.1 n : ℚ) at hn
    exact_mod_cast hn

end Intervals
end ExplicitDivision.PrimeGrid
