module

public import Mathlib
public import ExplicitDivision.Section3Lines

@[expose] public section

namespace ExplicitDivision.Section3.Addresses

open scoped BigOperators

variable {n u g : ℕ} (a : Addresses n u g)

namespace LineTest

variable {a : Addresses n u g} (T : a.LineTest)

def accepts (x : a.primeGrid.Site → ℚ) : Prop :=
  (T.lower : ℚ) ≤ a.primeGrid.faceSum T.face x ∧
  a.primeGrid.faceSum T.face x ≤ (T.upper : ℚ)

theorem half (x : a.primeGrid.Site → ℚ)
    (hx : ∀ z, x (a.site z) = (a.capacity z : ℚ) / 2) :
    T.accepts x := by
  have hoff (z) (h : ¬ a.Active z) : x (a.site z) = 0 := by simp [hx, a.capacity_off h]
  have hs : a.primeGrid.faceSum T.face x = (T.total : ℚ) / 2 := by
    rw [T.sum_eq x hoff, total, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by
      simp [hx, a.capacity_on ((T.ends_exact z).mp hz).1, div_eq_mul_inv]
  rw [accepts, hs]
  have hl : (2 : ℚ) * T.lower ≤ T.total := by exact_mod_cast T.lower_twice_le_total
  have hu : (T.total : ℚ) ≤ 2 * T.upper := by exact_mod_cast T.total_le_upper_twice
  constructor <;> linarith

theorem pair_iff {p q : Node u g} (hne : p ≠ q) (he : T.ends = {p, q})
    (x : a.primeGrid.Site → ℕ) (hx : ∀ z, x (a.site z) ≤ a.capacity z) :
    T.accepts (fun s => x s) ↔ x (a.site p) + x (a.site q) = 1 := by
  classical
  have hp : p ∈ T.ends := by simp [he]
  have hq : q ∈ T.ends := by simp [he]
  have hcard : T.ends.card = 2 := by rw [he, Finset.card_pair hne]
  have hlo := T.lower_pos
  have hLp := T.lower_le_weight hp
  have hLq := T.lower_le_weight hq
  have hUp := T.weight_le_max hp
  have hUq := T.weight_le_max hq
  have hwp := a.weight_pos T.direction p
  have hwq := a.weight_pos T.direction q
  have hmax : T.maxWeight = a.weight T.direction p ∨ T.maxWeight = a.weight T.direction q := by
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp (Finset.max'_mem _ T.weights_nonempty)
    have h : z = p ∨ z = q := by simpa [he] using hz
    rcases h with rfl | rfl
    · exact Or.inl hz'.symm
    · exact Or.inr hz'.symm
  have hxoff (z) (hz : ¬a.Active z) : (x (a.site z) : ℚ) = 0 := by
    have h := hx z
    rw [a.capacity_off hz] at h
    simp [Nat.eq_zero_of_le_zero h]
  have hxp : x (a.site p) ≤ 1 := (hx p).trans (le_of_eq (a.capacity_on ((T.ends_exact p).mp hp).1))
  have hxq : x (a.site q) ≤ 1 := (hx q).trans (le_of_eq (a.capacity_on ((T.ends_exact q).mp hq).1))
  have hsum : a.primeGrid.faceSum T.face (fun s => (x s : ℚ)) =
      (a.weight T.direction p : ℚ) * x (a.site p) +
      (a.weight T.direction q : ℚ) * x (a.site q) := by
    rw [T.sum_eq _ hxoff, he, Finset.sum_pair hne]
  rw [accepts, hsum, upper, if_pos hcard]
  have hcast :
      ((T.lower : ℚ) ≤ (a.weight T.direction p : ℚ) * x (a.site p) +
        (a.weight T.direction q : ℚ) * x (a.site q) ∧
        (a.weight T.direction p : ℚ) * x (a.site p) +
        (a.weight T.direction q : ℚ) * x (a.site q) ≤ (T.maxWeight : ℚ)) ↔
      (T.lower ≤ a.weight T.direction p * x (a.site p) + a.weight T.direction q * x (a.site q) ∧
        a.weight T.direction p * x (a.site p) + a.weight T.direction q * x (a.site q) ≤ T.maxWeight) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have hp01 : x (a.site p) = 0 ∨ x (a.site p) = 1 := by omega
  have hq01 : x (a.site q) = 0 ∨ x (a.site q) = 1 := by omega
  rcases hp01 with hp0 | hp1 <;> rcases hq01 with hq0 | hq1
  · simp [hp0, hq0, Nat.not_le_of_lt hlo]
  · simp [hp0, hq1, hLq, hUq]
  · simp [hp1, hq0, hLp, hUp]
  · simp only [hp1, hq1, mul_one]
    rcases hmax with h | h <;> omega

theorem triple_iff (hcard : T.ends.card = 3)
    (x : a.primeGrid.Site → ℕ) (hx : ∀ z, x (a.site z) ≤ a.capacity z) :
    T.accepts (fun s => x s) ↔ ∃ z ∈ T.ends, x (a.site z) = 1 := by
  classical
  have hxoff (z) (hz : ¬a.Active z) : (x (a.site z) : ℚ) = 0 := by
    have h := hx z
    rw [a.capacity_off hz] at h
    simp [Nat.eq_zero_of_le_zero h]
  have hsmall z (hz : z ∈ T.ends) : x (a.site z) ≤ 1 :=
    (hx z).trans (le_of_eq (a.capacity_on ((T.ends_exact z).mp hz).1))
  rw [accepts, T.sum_eq _ hxoff, upper, if_neg (by omega)]
  have hu : ∑ z ∈ T.ends, (a.weight T.direction z : ℚ) * x (a.site z) ≤ (T.total : ℚ) := by
    unfold total
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun z hz => by
      have hh : (x (a.site z) : ℚ) ≤ 1 := by exact_mod_cast hsmall z hz
      simpa using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (a.weight T.direction z) : (0 : ℚ) ≤ _)
  simp only [hu, and_true]
  constructor
  · intro hl
    by_contra hb
    push Not at hb
    have hz : ∑ z ∈ T.ends, (a.weight T.direction z : ℚ) * x (a.site z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have he : x (a.site z) = 0 := by have := hsmall z hz; have := hb z hz; omega
      simp [he]
    rw [hz] at hl
    have hp : (0 : ℚ) < T.lower := by exact_mod_cast T.lower_pos
    linarith
  · rintro ⟨z, hz, he⟩
    have hw : (T.lower : ℚ) ≤ a.weight T.direction z := by exact_mod_cast T.lower_le_weight hz
    have hh := Finset.single_le_sum (f := fun v => (a.weight T.direction v : ℚ) * x (a.site v))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
    exact hw.trans (by simpa [he] using hh)

end LineTest

/-- Exactly the three kinds of marked-line instructions of Section 3. -/
inductive Instruction (F : List (Triple n))
  | copy (v : Node u g) (l : Lit n) (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l)
  | sign (v : Fin n) (j k : Fin 3) (hne : j ≠ k)
  | clause (c : Triple n) (hc : c ∈ F)

noncomputable def Instruction.test {F : List (Triple n)} : a.Instruction F → a.LineTest
  | .copy v l hc hr => a.copyTest v l hc hr
  | .sign v j k h => a.signTest v j k h
  | .clause c _ => a.clauseTest c

def Marked (F : List (Triple n)) (e : a.primeGrid.Face) : Prop :=
  ∃ t : a.Instruction F, (t.test a).face = e

noncomputable def fullWeight (e : a.primeGrid.Face) : ℕ :=
  ∑ v : a.primeGrid.Site, a.primeGrid.faceWeight e v * a.capacity (a.site.symm v)

theorem fullWeight_eq (e : a.primeGrid.Face) :
    (a.fullWeight e : ℚ) =
      a.primeGrid.faceSum e (fun v => (a.capacity (a.site.symm v) : ℚ)) := by
  simp [fullWeight, PrimeGrid.faceSum]

theorem fullWeight_marked (T : a.LineTest) : a.fullWeight T.face = T.total := by
  have h : (a.fullWeight T.face : ℚ) = (T.total : ℚ) := by
    rw [a.fullWeight_eq, T.sum_eq, LineTest.total, Nat.cast_sum]
    · apply Finset.sum_congr rfl
      intro z hz
      simp [a.capacity_on ((T.ends_exact z).mp hz).1]
    · intro z hz
      simp [a.capacity_off hz]
  exact_mod_cast h

noncomputable def bounds (F : List (Triple n)) (e : a.primeGrid.Face) : ℕ × ℕ := by
  classical
  exact if h : a.Marked F e then
    let T := ((Classical.choose h).test a)
    (T.lower, T.upper)
  else (0, a.fullWeight e)

theorem bounds_test {F : List (Triple n)} (t : a.Instruction F) :
    a.bounds F (t.test a).face = ((t.test a).lower, (t.test a).upper) := by
  classical
  have h : a.Marked F (t.test a).face := ⟨t, rfl⟩
  rw [bounds, dif_pos h]
  obtain ⟨_, _, hL, hU⟩ := ((Classical.choose h).test a).no_conflict _ (Classical.choose_spec h)
  exact Prod.ext hL hU

theorem unmarked_site (F : List (Triple n)) (v : a.primeGrid.Site) :
    ¬ a.Marked F (a.primeGrid.siteFace v) := by
  rintro ⟨t, ht⟩
  exact a.line_ne_site (t.test a).direction (t.test a).base v ht

noncomputable def intervals (F : List (Triple n)) : a.primeGrid.Intervals where
  capacity v := a.capacity (a.site.symm v)
  lower e := (a.bounds F e).1
  upper e := (a.bounds F e).2
  ordered e := by
    classical
    by_cases h : a.Marked F e
    · obtain ⟨t, rfl⟩ := h
      rw [a.bounds_test t]
      have hL := (t.test a).lower_twice_le_total
      have hU := (t.test a).total_le_upper_twice
      omega
    · simp [bounds, h]
  upper_bound e := by
    classical
    rw [← a.fullWeight_eq]
    by_cases h : a.Marked F e
    · obtain ⟨t, rfl⟩ := h
      rw [a.bounds_test t, a.fullWeight_marked]
      exact_mod_cast (t.test a).upper_le_total
    · simp [bounds, h]
  lower_site v := by simp [bounds, a.unmarked_site]
  upper_site v := by
    simp only [bounds, a.unmarked_site, dite_false]
    have h : (a.fullWeight (a.primeGrid.siteFace v) : ℚ) = (a.capacity (a.site.symm v) : ℚ) := by
      rw [a.fullWeight_eq, PrimeGrid.faceSum_site]
    exact_mod_cast h

theorem feasible_iff (F : List (Triple n)) (x : a.primeGrid.Site → ℚ) :
    (a.intervals F).Feasible x ↔
      (∀ v, 0 ≤ x v ∧ x v ≤ (a.capacity (a.site.symm v) : ℚ)) ∧
      ∀ t : a.Instruction F, (t.test a).accepts x := by
  classical
  constructor
  · intro h
    constructor
    · intro v
      have hh := h (a.primeGrid.siteFace v)
      simp only [PrimeGrid.faceSum_site, (a.intervals F).lower_site,
        (a.intervals F).upper_site, Nat.cast_zero] at hh
      exact hh
    · intro t
      simpa only [LineTest.accepts, intervals, a.bounds_test t] using h (t.test a).face
  · rintro ⟨hx, htests⟩ e
    change ((a.bounds F e).1 : ℚ) ≤ _ ∧ _ ≤ ((a.bounds F e).2 : ℚ)
    by_cases h : a.Marked F e
    · obtain ⟨t, rfl⟩ := h
      rw [a.bounds_test t]
      exact htests t
    · rw [bounds, dif_neg h, a.fullWeight_eq]
      constructor
      · simp only [Nat.cast_zero, PrimeGrid.faceSum]
        exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hx v).1
      · exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx v).2 (Nat.cast_nonneg _)

noncomputable def halfArray (v : a.primeGrid.Site) : ℚ := (a.capacity (a.site.symm v) : ℚ) / 2

/-- No hypothesis about satisfiability is used. -/
theorem half_feasible (F : List (Triple n)) : (a.intervals F).Feasible a.halfArray := by
  apply (a.feasible_iff F _).mpr
  constructor
  · intro v
    unfold halfArray
    have h : (0 : ℚ) ≤ a.capacity (a.site.symm v) := Nat.cast_nonneg _
    constructor <;> linarith
  · intro t
    apply (t.test a).half
    intro z
    simp [halfArray]

theorem clauseTest_card (c : Triple n) : (a.clauseTest c).ends.card = 3 := by
  classical
  let v (i : Fin 3) := a.onPlane (some ∘ c) i
  have hn {i j : Fin 3} (h : i ≠ j) : v i ≠ v j := fun e => h (congrArg Prod.fst e)
  have h01 : v 0 ≠ v 1 := hn (by decide)
  have h02 : v 0 ≠ v 2 := hn (by decide)
  have h12 : v 1 ≠ v 2 := hn (by decide)
  change ({v 0, v 1, v 2} : Finset (Node u g)).card = 3
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

theorem integral_feasible_iff (F : List (Triple n)) (x : a.primeGrid.Site → ℕ) :
    (a.intervals F).Feasible (fun s => x s) ↔ a.Admissible F (x ∘ a.site) := by
  classical
  have hcap : (∀ v, (0 : ℚ) ≤ x v ∧ (x v : ℚ) ≤ a.capacity (a.site.symm v)) ↔
      ∀ v, x (a.site v) ≤ a.capacity v := by
    constructor
    · intro h v
      have hv := (h (a.site v)).2
      rw [Equiv.symm_apply_apply] at hv
      exact_mod_cast hv
    · intro h v
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have he := h (a.site.symm v)
      rw [Equiv.apply_symm_apply] at he
      exact_mod_cast he
  rw [a.feasible_iff, hcap]
  change ((∀ v, x (a.site v) ≤ a.capacity v) ∧ _) ↔ _
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro v l hc hr
      have he : v ≠ (a.parent v l hc hr).node := by
        intro h
        have hh := (a.parent v l hc hr).descends
        rw [← h] at hh
        omega
      exact ((a.copyTest v l hc hr).pair_iff he rfl x hb).mp (ht (.copy v l hc hr))
    · intro v j k h
      have he : a.onPlane (signTuple v j k) j ≠ a.onPlane (signTuple v j k) k :=
        fun e => h (congrArg Prod.fst e)
      exact ((a.signTest v j k h).pair_iff he rfl x hb).mp (ht (.sign v j k h))
    · intro c hc
      obtain ⟨z, hz, he⟩ := ((a.clauseTest c).triple_iff (a.clauseTest_card c) x hb).mp (ht (.clause c hc))
      change z ∈ ({a.onPlane (some ∘ c) 0, a.onPlane (some ∘ c) 1,
        a.onPlane (some ∘ c) 2} : Finset (Node u g)) at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, he⟩
      · exact ⟨1, he⟩
      · exact ⟨2, he⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro t
    cases t with
    | copy v l hc hr =>
      have he : v ≠ (a.parent v l hc hr).node := by
        intro h
        have hh := (a.parent v l hc hr).descends
        rw [← h] at hh
        omega
      exact ((a.copyTest v l hc hr).pair_iff he rfl x h.1).mpr (h.2.1 v l hc hr)
    | sign v j k hne =>
      have he : a.onPlane (signTuple v j k) j ≠ a.onPlane (signTuple v j k) k :=
        fun e => hne (congrArg Prod.fst e)
      exact ((a.signTest v j k hne).pair_iff he rfl x h.1).mpr (h.2.2.1 v j k hne)
    | clause c hc =>
      apply ((a.clauseTest c).triple_iff (a.clauseTest_card c) x h.1).mpr
      obtain ⟨j, hj⟩ := h.2.2.2 c hc
      refine ⟨a.onPlane (some ∘ c) j, ?_, hj⟩
      apply ((a.clauseTest c).ends_exact _).mpr
      exact (a.clause_support c _).mpr (by fin_cases j <;> simp)

noncomputable def feasibleArrayEquiv (F : List (Triple n)) :
    {x : Node u g → ℕ // a.Admissible F x} ≃
      {x : a.primeGrid.Site → ℕ // (a.intervals F).Feasible (fun v => x v)} where
  toFun x := ⟨x.1 ∘ a.site.symm, (a.integral_feasible_iff F _).mpr (by
    simpa [Function.comp_def] using x.2)⟩
  invFun x := ⟨x.1 ∘ a.site, (a.integral_feasible_iff F _).mp x.2⟩
  left_inv x := Subtype.ext (funext fun v => by simp)
  right_inv x := Subtype.ext (funext fun v => by simp)

noncomputable def satisfyingFeasibleEquiv (F : List (Triple n)) :
    {b : Assignment n // TripleSat F b} ≃
      {x : a.primeGrid.Site → ℕ // (a.intervals F).Feasible (fun v => x v)} :=
  (a.assignmentArrayEquiv F).trans (a.feasibleArrayEquiv F)

end ExplicitDivision.Section3.Addresses
