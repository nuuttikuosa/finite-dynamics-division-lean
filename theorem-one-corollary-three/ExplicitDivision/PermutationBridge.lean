module

public import Mathlib
public import ExplicitDivision.FinitePermutations
public import ExplicitDivision.Marks

/-! Cycle multiplicities classify finite permutations and preserve the synchronous product. -/

@[expose] public section

namespace ExplicitDivision.FinitePermutation

open scoped BigOperators

theorem Iso.pow_commute {P Q : FinitePermutation} (e : Iso P Q) (m : ℕ) (x : P.State) :
    e.equiv ((P.next ^ m) x) = (Q.next ^ m) (e.equiv x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow_succ', Equiv.Perm.mul_apply, e.commute, ih]

noncomputable def fixedCount (P : FinitePermutation) (m : ℕ) : ℕ :=
  Nat.card {x : P.State // (P.next ^ m) x = x}

theorem fixedCount_iso {P Q : FinitePermutation} (e : Iso P Q) (m : ℕ) :
    P.fixedCount m = Q.fixedCount m := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.equiv
  intro x
  rw [← e.pow_commute]
  exact e.equiv.injective.eq_iff.symm

theorem fixedCount_zero (P : FinitePermutation) : P.fixedCount 0 = Nat.card P.State := by
  apply Nat.card_congr
  exact Equiv.subtypeUnivEquiv (by simp)

theorem prod_pow (P Q : FinitePermutation) (m : ℕ) (x : P.State × Q.State) :
    ((P.prod Q).next ^ m) x = ((P.next ^ m) x.1, (Q.next ^ m) x.2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (P.next ((P.next ^ m) x.1), Q.next ((Q.next ^ m) x.2)) = _
    simp only [pow_succ', Equiv.Perm.mul_apply]

theorem fixedCount_prod (P Q : FinitePermutation) (m : ℕ) :
    (P.prod Q).fixedCount m = P.fixedCount m * Q.fixedCount m := by
  rw [fixedCount, fixedCount, fixedCount, ← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun x => ?_)).trans Equiv.subtypeProdEquivProd
  rw [prod_pow]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

noncomputable def familyCycles {ι : Type} [Finite ι] (l : ι → ℕ) : CycleSum ℕ := by
  letI := Fintype.ofFinite ι
  exact fromCycles Finset.univ l (fun _ => 1)

theorem familyCycles_apply {ι : Type} [Finite ι] (l : ι → ℕ) (d : ℕ) :
    familyCycles l d = Nat.card {i // l i = d} := by
  classical
  letI := Fintype.ofFinite ι
  rw [familyCycles, fromCycles_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem familyCycles_zero_coeff {ι : Type} [Finite ι] (l : ι → ℕ)
    (hl : ∀ i, 0 < l i) : familyCycles l 0 = 0 := by
  letI := Fintype.ofFinite ι
  rw [familyCycles, fromCycles_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (Nat.ne_of_gt (hl i))

theorem PermutationBridge_private_family_fixed_iff {ι : Type} [Finite ι] (l : ι → ℕ) (m : ℕ)
    (x : (family l).State) : ((family l).next ^ m) x = x ↔ l x.1 ∣ m := by
  rcases x with ⟨i, t⟩
  rw [family_pow]
  have h : (⟨i, (finRotate (l i) ^ m) t⟩ : (family l).State) = ⟨i, t⟩ ↔
      (finRotate (l i) ^ m) t = t := by simp
  exact h.trans (finRotate_pow_fixed t m)

def PermutationBridge_private_fixedFamilyEquiv {ι : Type} [Finite ι] (l : ι → ℕ) (m : ℕ) :
    {x : (family l).State // ((family l).next ^ m) x = x} ≃
      Σ i : ι, {_t : Fin (l i) // l i ∣ m} where
  toFun x := ⟨x.1.1, ⟨x.1.2, (PermutationBridge_private_family_fixed_iff l m x.1).mp x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, (PermutationBridge_private_family_fixed_iff l m _).mpr x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedCount_family {ι : Type} [Finite ι] (l : ι → ℕ) (m : ℕ) :
    (family l).fixedCount m = marks (familyCycles l) m := by
  classical
  letI := Fintype.ofFinite ι
  rw [fixedCount, Nat.card_congr (PermutationBridge_private_fixedFamilyEquiv l m), Nat.card_eq_fintype_card,
    Fintype.card_sigma, familyCycles, marks_fromCycles]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i ∣ m
  · rw [if_pos h, mul_one]
    have hcard := Fintype.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin (l i) => l i ∣ m)
      (fun _ => h))
    simpa using hcard
  · rw [if_neg h]
    haveI : IsEmpty {t : Fin (l i) // l i ∣ m} := ⟨fun t => h t.2⟩
    exact Fintype.card_of_isEmpty

noncomputable def cycles (P : FinitePermutation) : CycleSum ℕ := familyCycles P.orbitLength

theorem cycles_zero_coeff (P : FinitePermutation) : P.cycles 0 = 0 :=
  familyCycles_zero_coeff _ P.orbitLength_pos

theorem marks_cycles (P : FinitePermutation) (m : ℕ) : marks P.cycles m = P.fixedCount m := by
  rw [← fixedCount_iso P.decomposition m, fixedCount_family]
  rfl

theorem stateCount_cycles (P : FinitePermutation) : stateCount P.cycles = Nat.card P.State := by
  rw [← marks_zero, marks_cycles, fixedCount_zero]

theorem cycles_iso {P Q : FinitePermutation} (e : Iso P Q) : P.cycles = Q.cycles := by
  apply eq_of_marks_eq P.cycles_zero_coeff Q.cycles_zero_coeff
  intro m
  rw [marks_cycles, marks_cycles, fixedCount_iso e]

theorem cycles_family {ι : Type} [Finite ι] (l : ι → ℕ) (hl : ∀ i, 0 < l i) :
    (family l).cycles = familyCycles l := by
  apply eq_of_marks_eq (cycles_zero_coeff _) (familyCycles_zero_coeff _ hl)
  intro m
  rw [marks_cycles, fixedCount_family]

theorem PermutationBridge_private_finCongr_rotate {m n : ℕ} (h : m = n) (x : Fin m) :
    finCongr h (finRotate m x) = finRotate n (finCongr h x) := by
  subst n
  rfl

def PermutationBridge_private_familyReindex {ι κ : Type} [Finite ι] [Finite κ] {l : ι → ℕ} {r : κ → ℕ}
    (e : ι ≃ κ) (he : ∀ i, l i = r (e i)) : Iso (family l) (family r) where
  equiv := Equiv.sigmaCongr e (fun i => finCongr (he i))
  commute x := by
    rcases x with ⟨i, t⟩
    exact congrArg (Sigma.mk (e i)) (PermutationBridge_private_finCongr_rotate (he i) t)

theorem PermutationBridge_private_family_iso_of_cycles {ι κ : Type} [Finite ι] [Finite κ]
    (l : ι → ℕ) (r : κ → ℕ) (h : familyCycles l = familyCycles r) :
    Nonempty (Iso (family l) (family r)) := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  let e (d : ℕ) : {i // l i = d} ≃ {j // r j = d} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← familyCycles_apply l d, ← familyCycles_apply r d, h])
  let reindex := (Equiv.sigmaFiberEquiv l).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv r))
  exact ⟨PermutationBridge_private_familyReindex reindex (fun i => (e (l i) ⟨i, rfl⟩).2.symm)⟩

theorem cycles_eq_iff_iso (P Q : FinitePermutation) :
    P.cycles = Q.cycles ↔ Nonempty (Iso P Q) := by
  constructor
  · intro h
    obtain ⟨e⟩ := PermutationBridge_private_family_iso_of_cycles P.orbitLength Q.orbitLength h
    exact ⟨P.decomposition.symm.trans (e.trans Q.decomposition)⟩
  · rintro ⟨e⟩
    exact cycles_iso e

theorem cycles_prod (P Q : FinitePermutation) :
    (P.prod Q).cycles = multiplyCycles P.cycles Q.cycles := by
  apply eq_of_marks_eq (cycles_zero_coeff _) (multiplyCycles_zero_coeff P.cycles_zero_coeff Q.cycles_zero_coeff)
  intro m
  rw [marks_multiply, marks_cycles, marks_cycles, marks_cycles, fixedCount_prod]

def copies (X : CycleSum ℕ) := Σ d : X.support, Fin (X d)

instance (X : CycleSum ℕ) : Finite (copies X) := by unfold copies; infer_instance

/-- Realise each occurrence as a separate finite cycle. -/
def ofCycles (X : CycleSum ℕ) : FinitePermutation := family (fun c : copies X => c.1.val)

theorem cycles_ofCycles (X : CycleSum ℕ) (hX : X 0 = 0) : (ofCycles X).cycles = X := by
  have hl (c : copies X) : 0 < c.1.val := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact Finsupp.mem_support_iff.mp c.1.2 (h0 ▸ hX)
  rw [ofCycles, cycles_family _ hl]
  ext d
  rw [familyCycles_apply]
  by_cases hd : d ∈ X.support
  · let p : X.support := ⟨d, hd⟩
    let e : {c : copies X // c.1.val = d} ≃ Fin (X d) :=
      { toFun := fun c => finCongr (congrArg X c.2) c.1.2
        invFun := fun i => ⟨⟨p, i⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨⟨a, ha⟩, i⟩, e⟩
          change a = d at e
          subst a
          rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  · haveI : IsEmpty {c : copies X // c.1.val = d} := ⟨fun c => hd (c.2 ▸ c.1.1.2)⟩
    letI := Fintype.ofFinite {c : copies X // c.1.val = d}
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Finsupp.notMem_support_iff.mp hd]

/-- Every cycle sum with positive lengths has the canonical cardinality. -/
theorem stateCount_ofCycles (X : CycleSum ℕ) (hX : X 0 = 0) :
    Nat.card (ofCycles X).State = stateCount X := by
  rw [← stateCount_cycles, cycles_ofCycles X hX]

theorem ofCycles_nonempty (X : CycleSum ℕ) {d : ℕ} (hd : 0 < d) (h : 0 < X d) :
    Nonempty (ofCycles X).State := by
  let p : X.support := ⟨d, Finsupp.mem_support_iff.mpr h.ne'⟩
  exact ⟨⟨⟨p, ⟨0, h⟩⟩, ⟨0, hd⟩⟩⟩

end ExplicitDivision.FinitePermutation
