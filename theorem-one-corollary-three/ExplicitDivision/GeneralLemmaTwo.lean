module

public import Mathlib
public import ExplicitDivision.CoprimeSize

/-! Lemma 2 in terms of actual permutation classes and state sets. -/

@[expose] public section

namespace ExplicitDivision.CoprimeGrid

open FinitePermutation
open scoped BigOperators

variable {D : ℕ} (G : CoprimeGrid D)

theorem divisor_zero_length : G.divisor 0 = 0 := by
  rw [← G.divisorOver_nat, divisorOver, fromCycles_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  cases i with
  | none => exact G.marker_pos.ne'
  | some j => exact (G.axisLength_pos j).ne'

noncomputable def divisorPerm : FinitePermutation := ofCycles G.divisor

theorem divisorPerm_nonempty : Nonempty G.divisorPerm.State :=
  ofCycles_nonempty _ G.marker_pos (G.divisorLength_positive none)

@[simp] theorem divisorPerm_cycles : G.divisorPerm.cycles = G.divisor :=
  cycles_ofCycles _ G.divisor_zero_length

namespace Intervals

variable {G : CoprimeGrid D} (I : G.Intervals)

noncomputable def targetPerm : FinitePermutation := ofCycles I.B

@[simp] theorem targetPerm_cycles (hf : ∃ x, I.Feasible x) :
    I.targetPerm.cycles = I.B := cycles_ofCycles _ (I.target_zero_length hf)

/-- Lemma 2(a), with the target represented by a finite permutation. -/
theorem targetPerm_product (hf : ∃ x, I.Feasible x) (x : G.Site → ℚ) (n : ℕ) :
    productCoeff (G.divisorOver ℚ) (I.Y x) n = (I.targetPerm.cycles n : ℚ) := by
  rw [I.product_independent, I.targetPerm_cycles hf, I.cast_B hf]

theorem targetPerm_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    Nonempty I.targetPerm.State := by
  obtain ⟨n, hn⟩ := I.B_nonempty hf hc
  have hlen : 0 < n := by
    by_contra h
    have he : n = 0 := by omega
    subst n
    simp [I.target_zero_length hf] at hn
  exact ofCycles_nonempty _ hlen hn

theorem GeneralLemmaTwo_private_class_quotient_iff (hf : ∃ x, I.Feasible x) (C : IsoClass) :
    classProduct (classOf G.divisorPerm) C = classOf I.targetPerm ↔
      ∀ n, productCoeff G.divisor (classEquiv C).val n = I.B n := by
  constructor
  · intro h n
    have he := congrArg (fun Q => (classEquiv Q).val) h
    simp only [classEquiv_classProduct, classEquiv_classOf, G.divisorPerm_cycles,
      I.targetPerm_cycles hf] at he
    rw [← multiplyCycles_apply, he]
  · intro h
    apply classEquiv.injective
    apply Subtype.ext
    simp only [classEquiv_classProduct, classEquiv_classOf, G.divisorPerm_cycles,
      I.targetPerm_cycles hf]
    ext n
    rw [multiplyCycles_apply, h]

noncomputable def GeneralLemmaTwo_private_quotientClassEquiv (hf : ∃ x, I.Feasible x) :
    {X : CycleSum ℕ // ∀ n, productCoeff G.divisor X n = I.B n} ≃
    {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} where
  toFun X := by
    let c : {X : CycleSum ℕ // validCycles X} := ⟨X.1, I.quotient_zero_length hf X.2⟩
    refine ⟨classEquiv.symm c, (I.GeneralLemmaTwo_private_class_quotient_iff hf _).mpr ?_⟩
    rw [classEquiv.apply_symm_apply]
    exact X.2
  invFun C := ⟨(classEquiv C.1).val, (I.GeneralLemmaTwo_private_class_quotient_iff hf C.1).mp C.2⟩
  left_inv X := by
    apply Subtype.ext
    change (classEquiv (classEquiv.symm ⟨X.1, _⟩)).val = _
    rw [classEquiv.apply_symm_apply]
  right_inv C := Subtype.ext (classEquiv.symm_apply_apply C.1)

/-- Lemma 2(b), with quotient isomorphism classes of finite permutations. -/
noncomputable def arrayQuotientClassEquiv (hD : 0 < D) (hf : ∃ x, I.Feasible x) :
    {x : G.Site → ℕ // I.Feasible (fun v => x v)} ≃
    {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} :=
  (I.quotientEquiv hD hf).trans (I.GeneralLemmaTwo_private_quotientClassEquiv hf)

/-- The class equation means isomorphism of the actual synchronous product. -/
theorem quotient_perm_iff (Q : FinitePermutation) :
    classProduct (classOf G.divisorPerm) (classOf Q) = classOf I.targetPerm ↔
      Nonempty (Iso (G.divisorPerm.prod Q) I.targetPerm) := by
  rw [classProduct_classOf, classOf_eq_iff]

theorem quotientPerm_nonempty (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v)
    {Q : FinitePermutation} (h : Nonempty (Iso (G.divisorPerm.prod Q) I.targetPerm)) :
    Nonempty Q.State := by
  obtain ⟨e⟩ := h
  obtain ⟨b⟩ := I.targetPerm_nonempty hf hc
  exact ⟨(e.equiv.symm b).2⟩

/-- The permutation model includes every quotient because a map whose
synchronous product with A is isomorphic to B is itself bijective. -/
theorem quotient_map_bijective {S : Type*} (g : S → S)
    (e : G.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : G.divisorPerm.State × S,
      e (G.divisorPerm.next p.1, g p.2) = I.targetPerm.next (e p)) :
    Function.Bijective g := by
  have hprod : Function.Bijective (fun p : G.divisorPerm.State × S =>
      (G.divisorPerm.next p.1, g p.2)) := by
    have h : (fun p : G.divisorPerm.State × S => (G.divisorPerm.next p.1, g p.2)) =
        fun p => e.symm (I.targetPerm.next (e p)) := by
      funext p
      rw [← he p, e.symm_apply_apply]
    rw [h]
    exact e.symm.bijective.comp (I.targetPerm.next.bijective.comp e.bijective)
  obtain ⟨a⟩ := G.divisorPerm_nonempty
  constructor
  · intro x y heq
    exact congrArg Prod.snd (hprod.1 (a₁ := (a, x)) (a₂ := (a, y)) (by simp [heq]))
  · intro y
    obtain ⟨p, hp⟩ := hprod.2 (a, y)
    exact ⟨p.2, congrArg Prod.snd hp⟩

/-- The inverse in Lemma 2(b) reads the multiplicity at the marked site length. -/
theorem arrayQuotientClassEquiv_symm_apply (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (C : {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm})
    (v : G.Site) :
    ((I.arrayQuotientClassEquiv hD hf).symm C).val v =
      (classEquiv C.val).val (G.period (true, G.siteFace v)) := rfl

/-- Lemma 2(c), stated in terms of cardinalities of the actual state types. -/
theorem targetPerm_size (hf : ∃ x, I.Feasible x) :
    Nat.card I.targetPerm.State = Nat.card G.divisorPerm.State * G.marker *
        (∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e)) ∧
    Nat.card I.targetPerm.State ≤ Nat.card G.divisorPerm.State * G.marker * 2 ^ D *
        ∑ v : G.Site, G.faceLength (G.siteFace v) * I.capacity v := by
  rw [← stateCount_cycles I.targetPerm, ← stateCount_cycles G.divisorPerm,
    I.targetPerm_cycles hf, G.divisorPerm_cycles]
  exact ⟨I.stateCount_B_eq hf, I.stateCount_B_le hf⟩

abbrev IntegralArrays :=
  {x : G.Site → ℕ // I.Feasible (fun v => (x v : ℚ))}

theorem arrayQuotientClassEquiv_apply (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (x : I.IntegralArrays) :
    (I.arrayQuotientClassEquiv hD hf x).val = classOf (ofCycles (I.realize x.val)) := rfl

theorem signedTarget_exact (hf : ∃ x, I.Feasible x) :
    mapCoeffs (Nat.castRingHom ℤ) I.targetPerm.cycles = I.signedTarget := by
  ext n
  rw [mapCoeffs_apply, I.targetPerm_cycles hf]
  have h := (I.cast_B hf n).trans (I.cast_signedTarget n).symm
  exact_mod_cast h

/-- All three parts of Lemma 2 in the revised manuscript. The natural target
has the coefficients computed by signed integer arithmetic at the zero array.
The inverse bijection reads the marked full-site coefficients. -/
theorem lemmaTwo (hD : 0 < D) (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    let E := I.arrayQuotientClassEquiv hD hf
    G.divisorPerm.cycles = G.divisor ∧
    Nonempty I.targetPerm.State ∧
    mapCoeffs (Nat.castRingHom ℤ) I.targetPerm.cycles = I.signedTarget ∧
    (∀ x : G.Site → ℚ, multiplyCycles (G.divisorOver ℚ) (I.Y x) =
      mapCoeffs (Nat.castRingHom ℚ) I.targetPerm.cycles) ∧
    (∀ x : I.IntegralArrays,
      (E x).val = classOf (ofCycles (I.realize x.val)) ∧
      mapCoeffs (Nat.castRingHom ℚ) (I.realize x.val) = I.Y (fun v => (x.val v : ℚ))) ∧
    (∀ C v, (E.symm C).val v = (classEquiv C.val).val (G.period (true, G.siteFace v))) ∧
    (Nat.card I.targetPerm.State = Nat.card G.divisorPerm.State * G.marker *
      (∑ e : G.Face, G.faceLength e * (I.upper e - I.lower e)) ∧
    Nat.card I.targetPerm.State ≤ Nat.card G.divisorPerm.State * G.marker * 2 ^ D *
      ∑ v : G.Site, G.faceLength (G.siteFace v) * I.capacity v) := by
  refine ⟨G.divisorPerm_cycles, I.targetPerm_nonempty hf hc, I.signedTarget_exact hf,
    ?_, ?_, I.arrayQuotientClassEquiv_symm_apply hD hf, I.targetPerm_size hf⟩
  · intro x
    ext n
    rw [multiplyCycles_apply, mapCoeffs_apply]
    exact I.targetPerm_product hf x n
  · intro x
    exact ⟨I.arrayQuotientClassEquiv_apply hD hf x, I.cast_realize x.property⟩

/-- The state type of a candidate quotient can be arbitrary. The product
isomorphism forces finiteness and bijectivity, and the quotient map is
conjugate to the realization of exactly one feasible integral array. -/
theorem unique_array_for_quotient_map (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    {S : Type*} (f : S → S)
    (e : G.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : G.divisorPerm.State × S,
      e (G.divisorPerm.next p.1,f p.2) = I.targetPerm.next (e p)) :
    ∃! x : I.IntegralArrays, ∃ k : S ≃ (ofCycles (I.realize x.val)).State,
      ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s) := by
  obtain ⟨a⟩ := G.divisorPerm_nonempty
  letI : Finite S := Finite.of_injective (fun s : S => e (a,s))
    (fun _ _ h => congrArg Prod.snd (e.injective h))
  letI := Fintype.ofFinite S
  let r := Fintype.equivFin S
  let fPerm := Equiv.ofBijective f (I.quotient_map_bijective f e he)
  let Q : FinitePermutation := ⟨_,(r.symm.trans fPerm).trans r⟩
  have hr (q : Q.State) : r.symm (Q.next q) = f (r.symm q) := r.symm_apply_apply _
  have hQr (s : S) : Q.next (r s) = r (f s) := by
    apply r.symm.injective
    rw [hr,r.symm_apply_apply,r.symm_apply_apply]
  let prodIso : Iso (G.divisorPerm.prod Q) I.targetPerm :=
    ⟨((Equiv.refl G.divisorPerm.State).prodCongr r.symm).trans e,fun p => by
      change e (G.divisorPerm.next p.1,r.symm (Q.next p.2)) = I.targetPerm.next (e (p.1,r.symm p.2))
      rw [hr]
      exact he (p.1,r.symm p.2)⟩
  let C : {C : IsoClass // classProduct (classOf G.divisorPerm) C = classOf I.targetPerm} :=
    ⟨classOf Q,(classProduct_classOf _ _).trans ((classOf_eq_iff _ _).mpr ⟨prodIso⟩)⟩
  let F := I.arrayQuotientClassEquiv hD hf
  have hMatches (x : I.IntegralArrays) :
      (∃ k : S ≃ (ofCycles (I.realize x.val)).State,
        ∀ s, k (f s) = (ofCycles (I.realize x.val)).next (k s)) ↔ F x = C := by
    let R := ofCycles (I.realize x.val)
    have hR : (F x).val = classOf R := I.arrayQuotientClassEquiv_apply hD hf x
    constructor
    · rintro ⟨k,hk⟩
      let a : Iso Q R := ⟨r.symm.trans k,fun q => by
        change k (r.symm (Q.next q)) = R.next (k (r.symm q))
        rw [hr]
        exact hk _⟩
      apply Subtype.ext
      rw [hR]
      exact ((classOf_eq_iff _ _).mpr ⟨a⟩).symm
    · intro h
      have hclass : classOf R = classOf Q := hR.symm.trans (congrArg Subtype.val h)
      obtain ⟨a⟩ := (classOf_eq_iff Q R).mp hclass.symm
      refine ⟨r.trans a.equiv,fun s => ?_⟩
      change a.equiv (r (f s)) = R.next (a.equiv (r s))
      rw [← hQr]
      exact a.commute _
  refine ⟨F.symm C,(hMatches _).mpr (F.apply_symm_apply C),?_⟩
  intro x hx
  apply F.injective
  rw [(hMatches x).mp hx,F.apply_symm_apply]

end Intervals
end ExplicitDivision.CoprimeGrid
