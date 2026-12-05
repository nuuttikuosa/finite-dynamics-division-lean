module

public import Mathlib
public import ExplicitDivision.CoprimeIntervals
public import ExplicitDivision.SquareMarks

/-! The integral target and the inverse of the interval construction. -/

@[expose] public section

namespace ExplicitDivision.CoprimeGrid

open scoped BigOperators

variable {D : ℕ} {G : CoprimeGrid D}

namespace Intervals

variable (I : G.Intervals)

noncomputable def CoprimeRecovery_private_faceSumInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  ∑ v : G.Site, (G.faceWeight e v : ℤ) * (x v : ℤ)

theorem CoprimeRecovery_private_cast_faceSumInt (x : G.Site → ℕ) (e : G.Face) :
    (CoprimeRecovery_private_faceSumInt x e : ℚ) = G.faceSum e (fun v => x v) := by
  simp [CoprimeRecovery_private_faceSumInt, faceSum]

noncomputable def CoprimeRecovery_private_slackInt (x : G.Site → ℕ) (e : G.Face) : ℤ :=
  if Even (G.freeCount e) then CoprimeRecovery_private_faceSumInt x e - I.lower e
  else I.upper e - CoprimeRecovery_private_faceSumInt x e

noncomputable def CoprimeRecovery_private_coefficientsInt (x : G.Site → ℕ) (t : G.TaggedFace) : ℤ :=
  if t.1 then I.CoprimeRecovery_private_slackInt x t.2
  else (G.marker : ℤ) * ((I.upper t.2 : ℤ) - I.lower t.2 - I.CoprimeRecovery_private_slackInt x t.2)

theorem CoprimeRecovery_private_cast_coefficientsInt (x : G.Site → ℕ) (t : G.TaggedFace) :
    (I.CoprimeRecovery_private_coefficientsInt x t : ℚ) = I.coefficients (fun v => x v) t := by
  by_cases he : Even (G.freeCount t.2) <;>
    rcases t with ⟨b, e⟩ <;> cases b <;>
    simp [CoprimeRecovery_private_coefficientsInt, CoprimeRecovery_private_slackInt, coefficients, slack, width, he, CoprimeRecovery_private_cast_faceSumInt]

noncomputable def CoprimeRecovery_private_integralY (x : G.Site → ℕ) : CycleSum ℤ :=
  fromCycles Finset.univ G.period (I.CoprimeRecovery_private_coefficientsInt x)

theorem CoprimeRecovery_private_cast_integralY (x : G.Site → ℕ) :
    mapCoeffs (Int.castRingHom ℚ) (I.CoprimeRecovery_private_integralY x) = I.Y (fun v => x v) := by
  rw [CoprimeRecovery_private_integralY, mapCoeffs_fromCycles, Y, assemble]
  congr 1
  exact funext (I.CoprimeRecovery_private_cast_coefficientsInt x)

noncomputable def signedTarget : CycleSum ℤ :=
  multiplyCycles (G.divisorOver ℤ) (I.CoprimeRecovery_private_integralY 0)

/-- Every target coefficient is integral since it is computed at the zero array. -/
theorem cast_signedTarget (n : ℕ) : (I.signedTarget n : ℚ) = I.target n := by
  have hcast := productCoeff_mapCoeffs (Int.castRingHom ℚ) Int.cast_injective
    (G.divisorOver ℤ) (I.CoprimeRecovery_private_integralY 0) n
  have ha : mapCoeffs (Int.castRingHom ℚ) (G.divisorOver ℤ) = G.divisorOver ℚ := by
    simp [divisorOver, mapCoeffs_fromCycles]
  rw [ha, I.CoprimeRecovery_private_cast_integralY] at hcast
  rw [signedTarget, multiplyCycles_apply]
  exact hcast.symm

noncomputable def CoprimeRecovery_private_naturalize (Z : CycleSum ℤ) : CycleSum ℕ :=
  Finsupp.mapRange Int.toNat (by decide) Z

theorem CoprimeRecovery_private_cast_naturalize (Z : CycleSum ℤ) (n : ℕ) (h : (0 : ℚ) ≤ (Z n : ℚ)) :
    (CoprimeRecovery_private_naturalize Z n : ℚ) = (Z n : ℚ) := by
  have hz : 0 ≤ Z n := by exact_mod_cast h
  change (((Z n).toNat : ℕ) : ℚ) = (Z n : ℚ)
  exact_mod_cast Int.toNat_of_nonneg hz

noncomputable def B : CycleSum ℕ := CoprimeRecovery_private_naturalize I.signedTarget

theorem cast_B (hf : ∃ x, I.Feasible x) (n : ℕ) : (I.B n : ℚ) = I.target n := by
  rw [B, CoprimeRecovery_private_cast_naturalize, I.cast_signedTarget]
  rw [I.cast_signedTarget]
  exact I.target_nonnegative hf n

theorem CoprimeRecovery_private_gcd_lcm_of_coprime (w a b : ℕ) (h : w.Coprime a) :
    w.gcd (a.lcm b) = w.gcd b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    apply (h.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
    exact (Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd_mul _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right _ _))

theorem B_support (hf : ∃ x, I.Feasible x) {n : ℕ} (hn : 0 < I.B n) :
    ∃ (i : Option (Fin D)) (t : G.TaggedFace), (G.divisorLength i).lcm (G.period t) = n := by
  have hn' : I.target n ≠ 0 := by rw [← I.cast_B hf]; exact_mod_cast hn.ne'
  obtain ⟨a,ha,b,hb,h⟩ := period_of_nonzero_productCoeff hn'
  obtain ⟨i,_,rfl⟩ := fromCycles_support _ _ _ ha
  obtain ⟨t,rfl⟩ := G.assemble_support _ hb
  exact ⟨i,t,h⟩

theorem B_guard_gcd (hf : ∃ x, I.Feasible x) {n : ℕ} (hn : 0 < I.B n) :
    G.marker.gcd n = 1 ∨ G.marker.gcd n = G.marker := by
  obtain ⟨i,t,rfl⟩ := I.B_support hf hn
  cases i with
  | none => exact Or.inr (Nat.gcd_eq_left (Nat.dvd_lcm_left _ _))
  | some j =>
    let d := G.marker.gcd ((G.axisLength j).lcm (G.period t))
    change d = 1 ∨ d = G.marker
    have hd : d = G.tagFactor t.1 :=
      (CoprimeRecovery_private_gcd_lcm_of_coprime _ _ _ (G.marker_coprime_axis j)).trans (G.marker_gcd_period t)
    rw [hd]
    cases t.1 <;> simp [tagFactor]

theorem target_zero_length (hf : ∃ x, I.Feasible x) : I.B 0 = 0 := by
  by_contra hn
  obtain ⟨i,t,ht⟩ := I.B_support hf (Nat.pos_of_ne_zero hn)
  exact Nat.lcm_ne_zero (G.divisorLength_pos i).ne' (G.period_pos t).ne' ht

theorem quotient_zero_length (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) : X 0 = 0 := by
  by_contra hn
  have hp := productCoeff_pos_of_pair G.marker_pos (G.divisorLength_positive none)
    (Nat.pos_of_ne_zero hn)
  change 0 < productCoeff G.divisor X (G.marker.lcm 0) at hp
  rw [Nat.lcm_zero_right, hX, I.target_zero_length hf] at hp
  exact (Nat.lt_irrefl 0) hp

theorem B_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    ∃ n, 0 < I.B n := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨x,hx⟩ := hf
  let e := G.siteFace v
  let n := G.period (true,e)
  have hcoeff := (I.coefficients_nonnegative_iff x).mpr hx
  have hmarker (f : G.Face) : 0 ≤ G.markerBlock (I.coefficients x) f :=
    add_nonneg (hcoeff (false,f)) (mul_nonneg (by positivity) (hcoeff (true,f)))
  have he : 0 < G.markerBlock (I.coefficients x) e := by
    rw [I.markerBlock_coefficients]
    have hw : I.width e = (I.capacity v : ℚ) := by simp [e,width,I.lower_site,I.upper_site]
    rw [hw]
    exact mul_pos (by exact_mod_cast G.marker_pos) (by exact_mod_cast hv)
  have hmain : 0 < ∑ f : G.Face, if G.period (true,f) = n
      then G.markerBlock (I.coefficients x) f else 0 := by
    apply lt_of_lt_of_le he
    simpa [n] using (Finset.single_le_sum (f := fun f : G.Face =>
      if G.period (true,f) = n then G.markerBlock (I.coefficients x) f else 0)
      (fun f _ => by split; exact hmarker f; exact le_rfl) (Finset.mem_univ e))
  have haxis : 0 ≤ ∑ j : Fin D, ∑ t : Bool × G.Line j,
      if G.lineImage j t = n then G.lineBlock (I.coefficients x) j t.1 t.2 else 0 := by
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro t _
    split
    · unfold lineBlock
      exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (hcoeff _))
    · exact le_rfl
  refine ⟨n,?_⟩
  have h : 0 < I.target n := by
    rw [← I.product_independent x n, Y, G.product_assemble]
    exact add_pos_of_pos_of_nonneg hmain haxis
  rw [← I.cast_B ⟨x,hx⟩] at h
  exact_mod_cast h

theorem freeCount_site (v : G.Site) : G.freeCount (G.siteFace v) = 0 := by
  simp [freeCount, siteFace, G.group_label_ne_one]

theorem slack_site (x : G.Site → ℚ) (v : G.Site) : I.slack x (G.siteFace v) = x v := by
  simp [slack, freeCount_site, G.faceSum_site, I.lower_site]

/-- Read the marked coefficient of each full site. -/
def recover (X : CycleSum ℕ) (v : G.Site) : ℕ := X (G.period (true, G.siteFace v))

theorem CoprimeRecovery_private_cast_quotient_product (X : CycleSum ℕ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (mapCoeffs (Nat.castRingHom ℚ) X) n =
      ((productCoeff G.divisor X n : ℕ) : ℚ) := by
  have h := productCoeff_mapCoeffs (Nat.castRingHom ℚ) Nat.cast_injective (G.divisorOver ℕ) X n
  have ha : mapCoeffs (Nat.castRingHom ℚ) (G.divisorOver ℕ) = G.divisorOver ℚ := by
    simp [divisorOver, mapCoeffs_fromCycles]
  rw [ha, G.divisorOver_nat] at h
  exact h

/-- The projections of any integral quotient agree with those of every
rational array, including arrays whose feasibility is not yet known. -/
theorem project_quotient (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) (x : G.Site → ℚ)
    (i : Option (Fin D)) :
    multiplyCycles (Finsupp.single (G.divisorLength i) 1) (mapCoeffs (Nat.castRingHom ℚ) X) =
    multiplyCycles (Finsupp.single (G.divisorLength i) 1) (I.Y x) := by
  apply projection_eq_of_product_eq G.divisorLength G.divisorLength_pos
  · rw [mapCoeffs_apply, I.quotient_zero_length hf hX, map_zero]
  · exact I.Y_zero x
  · ext n
    rw [← divisorOver, multiplyCycles_apply, multiplyCycles_apply, CoprimeRecovery_private_cast_quotient_product,
      hX, I.cast_B hf, I.product_independent]

theorem CoprimeRecovery_private_marker_product (x : G.Site → ℚ) (n : ℕ) :
    productCoeff (Finsupp.single G.marker 1) (I.Y x) n =
      ∑ e : G.Face, if G.period (true, e) = n then (G.marker : ℚ) * I.width e else 0 := by
  have ha : Finsupp.single G.marker (1 : ℚ) =
      fromCycles (Finset.univ : Finset Unit) (fun _ => G.marker) (fun _ => 1) := by
    simp [fromCycles]
  rw [ha, Y, assemble, productCoeff_fromCycles]
  simpa only [Fintype.sum_unique, mul_one, G.marker_sum, I.markerBlock_coefficients]

theorem CoprimeRecovery_private_lcm_marker_is_face (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) {b : ℕ} (hb : 0 < X b) :
    ∃ e : G.Face, G.marker.lcm b = G.period (true, e) := by
  let n := G.marker.lcm b
  let M := Finsupp.single G.marker (1 : ℕ)
  have hpos : 0 < productCoeff M X n :=
    productCoeff_pos_of_pair G.marker_pos (by simp [M]) hb
  have hc := productCoeff_mapCoeffs (Nat.castRingHom ℚ) Nat.cast_injective M X n
  have he : mapCoeffs (Nat.castRingHom ℚ) M = Finsupp.single G.marker 1 := by
    simp [M, mapCoeffs, Finsupp.mapRange_single]
  rw [he] at hc
  change productCoeff
    (Finsupp.single (G.divisorLength none) 1) (mapCoeffs (Nat.castRingHom ℚ) X) n = _ at hc
  rw [← multiplyCycles_apply, I.project_quotient hf hX 0 none, multiplyCycles_apply] at hc
  change productCoeff (Finsupp.single G.marker 1) (I.Y 0) n = _ at hc
  rw [I.CoprimeRecovery_private_marker_product] at hc
  by_contra hn
  have hz : (∑ e : G.Face, if G.period (true,e) = n
      then (G.marker : ℚ) * I.width e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact if_neg (fun eq => hn ⟨e,eq.symm⟩)
  rw [hz] at hc
  exact hpos.ne' (Nat.cast_eq_zero.mp hc.symm)

/-- A quotient may use only the displayed face lengths, in either layer.
The second projection is needed when the guard has proper divisors. -/
theorem support_of_quotient (hD : 0 < D) (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) {b : ℕ} (hb : 0 < X b) :
    ∃ t : G.TaggedFace, G.period t = b := by
  obtain ⟨e,he⟩ := I.CoprimeRecovery_private_lcm_marker_is_face hf hX hb
  have hEq : b = (G.marker.gcd b) * G.faceLength e := by
    apply Nat.eq_of_mul_eq_mul_left G.marker_pos
    calc
      G.marker * b = (G.marker.gcd b) * (G.marker.lcm b) := (Nat.gcd_mul_lcm _ _).symm
      _ = _ := by rw [he]; simp [period, tagFactor, Nat.mul_left_comm]
  let j : Fin D := ⟨0,hD⟩
  have hp := productCoeff_pos_of_pair (G.axisLength_pos j) (G.divisorLength_positive (some j)) hb
  change 0 < productCoeff G.divisor X ((G.axisLength j).lcm b) at hp
  rw [hX] at hp
  have hLayer := I.B_guard_gcd hf hp
  rw [CoprimeRecovery_private_gcd_lcm_of_coprime _ _ _ (G.marker_coprime_axis j)] at hLayer
  rcases hLayer with h | h
  · exact ⟨(false,e),by simpa [period,tagFactor,h] using hEq.symm⟩
  · exact ⟨(true,e),by simpa [period,tagFactor,h] using hEq.symm⟩

theorem CoprimeRecovery_private_single_product_sub (a n : ℕ) (X Y : CycleSum ℚ) :
    productCoeff (Finsupp.single a 1) (X - Y) n =
    productCoeff (Finsupp.single a 1) X n - productCoeff (Finsupp.single a 1) Y n := by
  have he (Z : CycleSum ℚ) : productCoeff (Finsupp.single a 1) Z n =
      Z.sum (fun b v => (pairCoeff a b n : ℚ) * v) := by
    rw [productCoeff_sum, Finsupp.sum_single_index (by simp)]
    simp only [mul_one]
  rw [he (X-Y), he X, he Y]
  exact Finsupp.sum_sub_index (fun _ _ _ => by ring)

/-- If t is the greatest nonzero coefficient and coprime to a, the
coefficient at a*t is contributed by t alone. -/
theorem CoprimeRecovery_private_highest_product (a : ℕ) (ha : 0 < a) (H : CycleSum ℚ) {t : ℕ}
    (ht : t ∈ H.support) (hmax : ∀ s ∈ H.support, s ≤ t)
    (hzero : H 0 = 0) (hcop : a.Coprime t) :
    productCoeff (Finsupp.single a 1) H (a*t) = H t := by
  rw [productCoeff_sum, Finsupp.sum_single_index (by simp)]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single_of_mem t ht]
  · simp [pairCoeff, hcop.gcd_eq_one, hcop.lcm_eq_mul]
  · intro s hs hne
    have hl : a.lcm s ≠ a*t := by
      intro hl
      have hh := Nat.gcd_mul_lcm a s
      rw [hl] at hh
      have he : s = (a.gcd s) * t := by
        apply Nat.eq_of_mul_eq_mul_left ha
        simpa [Nat.mul_left_comm, Nat.mul_assoc] using hh.symm
      have hdiv : t ∣ s := ⟨a.gcd s,by simpa [Nat.mul_comm] using he⟩
      have hspos : 0 < s := by
        by_contra hn
        have hsz : s = 0 := by omega
        exact (Finsupp.mem_support_iff.mp hs) (hsz ▸ hzero)
      exact hne (le_antisymm (hmax s hs) (Nat.le_of_dvd hspos hdiv))
    simp [pairCoeff,hl]

theorem recover_quotient (hD : 0 < D) (hf : ∃ x, I.Feasible x) {X : CycleSum ℕ}
    (hX : ∀ n, productCoeff G.divisor X n = I.B n) :
    I.Feasible (fun v => recover X v) ∧
      mapCoeffs (Nat.castRingHom ℚ) X = I.Y (fun v => recover X v) := by
  let x : G.Site → ℚ := fun v => recover X v
  let H := mapCoeffs (Nat.castRingHom ℚ) X - I.Y x
  have hzero : H 0 = 0 := by simp [H, I.Y_zero, I.quotient_zero_length hf hX]
  have hproj (i : Option (Fin D)) (n : ℕ) :
      productCoeff (Finsupp.single (G.divisorLength i) 1) H n = 0 := by
    change productCoeff _ (mapCoeffs (Nat.castRingHom ℚ) X - I.Y x) n = 0
    rw [CoprimeRecovery_private_single_product_sub, ← multiplyCycles_apply, ← multiplyCycles_apply,
      I.project_quotient hf hX x i, sub_self]
  have hAllowed (n : ℕ) (hn : H n ≠ 0) : ∃ t, G.period t = n := by
    by_cases h : X n = 0
    · have hY : I.Y x n ≠ 0 := by
        intro hz
        exact hn (by simp [H,h,hz])
      exact G.assemble_support _ (Finsupp.mem_support_iff.mpr hY)
    · exact I.support_of_quotient hD hf hX (Nat.pos_of_ne_zero h)
  have hH : H = 0 := by
    by_contra hn
    have hs : H.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
    let t := H.support.max' hs
    have ht : t ∈ H.support := Finset.max'_mem _ _
    have ht' := Finsupp.mem_support_iff.mp ht
    have hm (i : Option (Fin D)) : ¬ (G.divisorLength i).Coprime t := by
      intro hi
      have he := CoprimeRecovery_private_highest_product (G.divisorLength i) (G.divisorLength_pos i)
        H ht (fun s hs' => Finset.le_max' _ _ hs') hzero hi
      rw [hproj] at he
      exact ht' he.symm
    obtain ⟨⟨b,e⟩,he⟩ := hAllowed t ht'
    have htag : b = true := by
      cases b
      · exfalso
        apply hm none
        change G.marker.gcd t = 1
        rw [← he,G.marker_gcd_period]
        rfl
      · rfl
    have hv (j : Fin D) : (e j : ℕ) ∈ G.groups j := by
      rcases G.label_one_or_mem e j with h | h
      · exfalso
        apply hm (some j)
        change (G.axisLength j).gcd t = 1
        rw [← he,G.axis_gcd_period]
        exact h
      · exact h
    let v : G.Site := fun j => ⟨e j,hv j⟩
    have hface : G.siteFace v = e := by funext j; exact Subtype.ext rfl
    have href : G.period (true,G.siteFace v) = t := by rw [hface,← htag]; exact he
    apply ht'
    rw [← href]
    change (X (G.period (true,G.siteFace v)) : ℚ) -
      G.assemble (I.coefficients x) (G.period (true,G.siteFace v)) = 0
    rw [G.assemble_at]
    change (recover X v : ℚ) - I.slack x (G.siteFace v) = 0
    rw [I.slack_site]
    exact sub_self _
  have hx : mapCoeffs (Nat.castRingHom ℚ) X = I.Y x := sub_eq_zero.mp hH
  refine ⟨(I.coefficients_nonnegative_iff x).mp ?_,hx⟩
  intro t
  have ht := congrArg (fun Z : CycleSum ℚ => Z (G.period t)) hx
  change (X (G.period t) : ℚ) = G.assemble (I.coefficients x) (G.period t) at ht
  rw [G.assemble_at] at ht
  rw [← ht]
  positivity

/-- The cycle multiplicities of Y(x), read as naturals for a feasible integral x. -/
noncomputable def realize (x : G.Site → ℕ) : CycleSum ℕ := CoprimeRecovery_private_naturalize (I.CoprimeRecovery_private_integralY x)

theorem cast_realize {x : G.Site → ℕ} (hx : I.Feasible (fun v => x v)) :
    mapCoeffs (Nat.castRingHom ℚ) (I.realize x) = I.Y (fun v => x v) := by
  ext n
  have h : (I.CoprimeRecovery_private_integralY x n : ℚ) = I.Y (fun v => x v) n :=
    congrArg (fun Z : CycleSum ℚ => Z n) (I.CoprimeRecovery_private_cast_integralY x)
  change (CoprimeRecovery_private_naturalize (I.CoprimeRecovery_private_integralY x) n : ℚ) = _
  rw [CoprimeRecovery_private_cast_naturalize, h]
  rw [h]
  exact I.Y_nonnegative hx n

theorem realize_quotient {x : G.Site → ℕ} (hx : I.Feasible (fun v => x v)) (n : ℕ) :
    productCoeff G.divisor (I.realize x) n = I.B n := by
  have h := I.product_independent (fun v => x v) n
  rw [← I.cast_realize hx, CoprimeRecovery_private_cast_quotient_product, ← I.cast_B ⟨_, hx⟩] at h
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
noncomputable def quotientEquiv (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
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
end ExplicitDivision.CoprimeGrid
