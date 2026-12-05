module

public import ExplicitDivision.SquareGrid

@[expose] public section

namespace ExplicitDivision.SquareGrid

open scoped BigOperators

variable {D : ℕ} (G : SquareGrid D)

noncomputable def assemble {R : Type*} [AddCommMonoid R] (c : TaggedFace D → R) :
    CycleSum R := fromCycles Finset.univ G.period c

theorem assemble_at {R : Type*} [AddCommMonoid R] (c : TaggedFace D → R) (t : TaggedFace D) :
    G.assemble c (G.period t) = c t := by
  classical
  rw [assemble, fromCycles_apply, Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (G.period_injective h))
  · simp

theorem assemble_zero {R : Type*} [AddCommMonoid R] (c : TaggedFace D → R) :
    G.assemble c 0 = 0 := by
  rw [assemble, fromCycles_apply]
  exact Finset.sum_eq_zero fun t _ => if_neg (G.period_pos t).ne'

noncomputable def divisor {R : Type*} [AddCommMonoid R] [One R] : CycleSum R :=
  fromCycles Finset.univ G.anchor (fun _ => 1)

theorem divisor_zero {R : Type*} [AddCommMonoid R] [One R] : G.divisor (R := R) 0 = 0 := by
  rw [divisor, fromCycles_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (G.anchor_pos i).ne'

theorem divisor_pos (i : Coordinate D) : 0 < G.divisor (R := ℕ) (G.anchor i) := by
  classical
  rw [divisor, fromCycles_apply]
  have h := Finset.single_le_sum (f := fun j : Coordinate D =>
    if G.anchor j = G.anchor i then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  exact Nat.succ_le_iff.mp (by simpa only [ite_true] using h)

noncomputable def projection (i : Coordinate D) (Z : CycleSum ℚ) : CycleSum ℚ :=
  multiplyCycles (Finsupp.single (G.anchor i) 1) Z

theorem fromCycles_punit (r : ℕ) :
    fromCycles (Finset.univ : Finset Unit) (fun _ => r) (fun _ => (1:ℚ)) =
      Finsupp.single r 1 := by
  rw [fromCycles, Finset.univ_unique]
  exact Finset.sum_singleton _ _

noncomputable def weightAt (i : Coordinate D) (t : TaggedFace D) : ℚ :=
  ((G.base i) ^ exponents t i : ℕ)

theorem project_assemble_at (i : Coordinate D) (c : TaggedFace D → ℚ) (k : ℕ) :
    G.projection i (G.assemble c) k =
      ∑ t : TaggedFace D, if G.period (merge i t) = k then G.weightAt i t * c t else 0 := by
  rw [projection, multiplyCycles_apply, ← fromCycles_punit, assemble, productCoeff_fromCycles]
  simp only [Fintype.sum_unique, mul_one, pairCoeff, G.lcm_anchor_period, G.gcd_anchor_period, weightAt]
  refine Finset.sum_congr rfl fun t _ => ?_
  split <;> simp

theorem divisor_assemble_at (c : TaggedFace D → ℚ) (k : ℕ) :
    multiplyCycles G.divisor (G.assemble c) k =
      ∑ i : Coordinate D, G.projection i (G.assemble c) k := by
  rw [multiplyCycles_apply, divisor, assemble, productCoeff_fromCycles]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = G.projection i (G.assemble c) k
  rw [project_assemble_at]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_one, pairCoeff, G.lcm_anchor_period, G.gcd_anchor_period, weightAt]
  split <;> simp

theorem project_support (i : Coordinate D) (c : TaggedFace D → ℚ) (k : ℕ)
    (hk : G.projection i (G.assemble c) k ≠ 0) : ∃ t, G.period t = k := by
  by_contra hn
  apply hk
  rw [project_assemble_at]
  exact Finset.sum_eq_zero fun t _ => if_neg (fun h => hn ⟨merge i t,h⟩)

theorem divisor_assemble_support (c : TaggedFace D → ℚ) (k : ℕ)
    (hk : multiplyCycles G.divisor (G.assemble c) k ≠ 0) :
    ∃ t, G.period t = k := by
  by_contra hn
  apply hk
  rw [divisor_assemble_at]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact hn (G.project_support i c k hi)

theorem project_guard (c : TaggedFace D → ℚ) (b : Bool) (e : Face D) :
    G.projection none (G.assemble c) (G.period (b,e)) =
      if b then c (false,e) + 4*c (true,e) else 0 := by
  classical
  rw [project_assemble_at, Fintype.sum_prod_type]
  cases b
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg (by
      intro h
      have hh := congrArg Prod.fst (G.period_injective h)
      cases hh)
  · rw [Fintype.sum_bool,add_comm]
    congr 1
    all_goals
      rw [Finset.sum_eq_single e]
      · simp [merge, weightAt, exponents, base,layer]
      · intro t _ ht
        exact if_neg (fun h => ht (congrArg Prod.snd (G.period_injective h)))
      · simp

theorem update_image {e f : Face D} {i : Fin D} (h : update f i 2 = update e i 2) :
    f = update e i (f i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · have hh := congrFun h j
    simpa only [update_other _ hj] using hh

theorem update_twice (e : Face D) (i : Fin D) (r s : Fin 3) :
    update (update e i r) i s = update e i s := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [update_other _ hj]

theorem sum_update_fiber (e : Face D) (i : Fin D) (f : Face D → ℚ) :
    (∑ e' : Face D, if update e' i 2 = update e i 2 then f e' else 0) =
      ∑ k : Fin 3, f (update e i k) := by
  classical
  let u := fun k : Fin 3 => update e i k
  have hs : (Finset.univ : Finset (Fin 3)).image u =
      (Finset.univ : Finset (Face D)).filter (fun f => update f i 2 = update e i 2) := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact update_twice _ _ _ _
    · intro h
      exact ⟨e' i, (update_image h).symm⟩
  rw [← Finset.sum_filter, ← hs, Finset.sum_image]
  intro k _ l _ h
  exact (update_at e i k).symm.trans ((congrFun h i).trans (update_at e i l))

theorem project_axis (c : TaggedFace D → ℚ) (j : Fin D) (b : Bool) (e : Face D) :
    G.projection (some j) (G.assemble c) (G.period (b,update e j 2)) =
      ∑ k : Fin 3, ((G.prime j)^k.val : ℕ) * c (b,update e j k) := by
  classical
  rw [project_assemble_at, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · calc
      _ = ∑ f : Face D, if update f j 2 = update e j 2 then
            ((G.prime j)^(f j).val : ℕ) * c (b,f) else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp [merge, G.period_injective.eq_iff, weightAt, base, exponents]
      _ = _ := by
        rw [sum_update_fiber]
        simp only [update_at]
  · intro b' _ hb
    exact Finset.sum_eq_zero fun f _ => if_neg (fun h =>
      hb (congrArg Prod.fst (G.period_injective h)))
  · simp

theorem project_axis_other (c : TaggedFace D → ℚ) (j : Fin D) (t : TaggedFace D)
    (ht : t.2 j ≠ 2) : G.projection (some j) (G.assemble c) (G.period t) = 0 := by
  rw [project_assemble_at]
  apply Finset.sum_eq_zero
  intro u _
  apply if_neg
  intro hu
  have he := congrFun (congrArg Prod.snd (G.period_injective hu)) j
  exact ht (by simpa [merge] using he.symm)

end ExplicitDivision.SquareGrid
