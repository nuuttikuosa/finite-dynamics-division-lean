module

public import Mathlib
public import ExplicitDivision.Section3Bits
public import Mathlib.Data.Nat.Prime.Nth

@[expose] public section

namespace ExplicitDivision.Section3

open scoped BigOperators

def identifierCount (n : ℕ) := 2 * n + 1

theorem Section3Grid_private_alphabet_exists (n : ℕ) :
    ∃ u : ℕ, 3 ≤ u ∧ identifierCount n ≤ u ^ u := by
  let k := identifierCount n + 3
  have hk : 3 ≤ k := by dsimp [k]; omega
  refine ⟨k, hk, ?_⟩
  calc
    identifierCount n ≤ k ^ 1 := by simp [k]
    _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) (by omega)

def alphabetSize (n : ℕ) : ℕ := Nat.find (Section3Grid_private_alphabet_exists n)

theorem alphabetSize_spec (n : ℕ) :
    3 ≤ alphabetSize n ∧ identifierCount n ≤ alphabetSize n ^ alphabetSize n :=
  Nat.find_spec (Section3Grid_private_alphabet_exists n)

theorem Section3Grid_private_digits_exists (n : ℕ) :
    ∃ g : ℕ, 1 ≤ g ∧ identifierCount n ≤ alphabetSize n ^ g :=
  ⟨alphabetSize n, (by have := (alphabetSize_spec n).1; omega), (alphabetSize_spec n).2⟩

def digitCount (n : ℕ) : ℕ := Nat.find (Section3Grid_private_digits_exists n)

theorem digitCount_spec (n : ℕ) :
    1 ≤ digitCount n ∧ identifierCount n ≤ alphabetSize n ^ digitCount n :=
  Nat.find_spec (Section3Grid_private_digits_exists n)

theorem digitCount_le_alphabetSize (n : ℕ) : digitCount n ≤ alphabetSize n :=
  Nat.find_min' (Section3Grid_private_digits_exists n) ⟨by have := (alphabetSize_spec n).1; omega, (alphabetSize_spec n).2⟩

/-- Literal codes occupy consecutive pairs of indices; the padding code is last. -/
def identifierCode {n : ℕ} : Identifier n → ℕ
  | none => 2 * n
  | some (v, s) => 2 * v.val + s.toNat

theorem identifierCode_lt {n : ℕ} (a : Identifier n) : identifierCode a < identifierCount n := by
  rcases a with _ | ⟨v, s⟩
  · simp [identifierCode, identifierCount]
  · have := v.isLt
    cases s <;> simp [identifierCode, identifierCount, Bool.toNat]

theorem identifierCode_injective (n : ℕ) :
    Function.Injective (identifierCode (n := n)) := by
  rintro (_ | ⟨x, b⟩) (_ | ⟨y, c⟩) h
  · rfl
  · have := y.isLt
    cases c <;> simp [identifierCode, Bool.toNat] at h <;> omega
  · have := x.isLt
    cases b <;> simp [identifierCode, Bool.toNat] at h <;> omega
  · cases b <;> cases c <;> simp [identifierCode, Bool.toNat] at h
    · exact congrArg some (Prod.ext (Fin.ext (by omega)) rfl)
    · omega
    · omega
    · exact congrArg some (Prod.ext (Fin.ext (by omega)) rfl)

def digitValue (base x i : ℕ) : ℕ := x / base ^ i % base

theorem digits_unique (base : ℕ) (hb : 0 < base) (g x y : ℕ)
    (hx : x < base ^ g) (hy : y < base ^ g)
    (h : ∀ i < g, digitValue base x i = digitValue base y i) : x = y := by
  induction g generalizing x y with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx hy
    exact hx.trans hy.symm
  | succ g ih =>
    have hmod : x % base = y % base := by
      simpa [digitValue] using (h 0 (Nat.zero_lt_succ g))
    have hx' : x / base < base ^ g :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hx)
    have hy' : y / base < base ^ g :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hy)
    have hdiv : x / base = y / base := ih _ _ hx' hy' (fun i hi => by
      simpa only [digitValue, Nat.div_div_eq_div_mul, ← pow_succ'] using h (i + 1) (by omega))
    calc
      x = x % base + base * (x / base) := (Nat.mod_add_div _ _).symm
      _ = y % base + base * (y / base) := by rw [hmod, hdiv]
      _ = y := Nat.mod_add_div _ _

/-- A computable choice of distinct address words allowed in Section 3.
The diagonal duplication is performed by `Addresses.diagonal`. -/
def standardAddresses (n : ℕ) : Addresses n (alphabetSize n) (digitCount n) where
  alphabet := (by have := (alphabetSize_spec n).1; omega)
  digits := (digitCount_spec n).1
  word := {
    toFun := fun a i =>
      ⟨digitValue (alphabetSize n) (identifierCode a) i.val,
        Nat.mod_lt _ (by have := (alphabetSize_spec n).1; omega)⟩
    inj' := by
      intro a b h
      apply identifierCode_injective n
      apply digits_unique (alphabetSize n) (by have := (alphabetSize_spec n).1; omega) (digitCount n)
      · exact (identifierCode_lt a).trans_le (digitCount_spec n).2
      · exact (identifierCode_lt b).trans_le (digitCount_spec n).2
      · intro i hi
        exact congrArg (fun w : Word (alphabetSize n) (digitCount n) => (w ⟨i, hi⟩).val) h }

def arity (u : ℕ) {g : ℕ} : Axis g → ℕ
  | none => 3
  | some _ => u

def get {u g : ℕ} (v : Node u g) : (i : Axis g) → Fin (arity u i)
  | none => v.1
  | some (d, false) => (v.2 d).1
  | some (d, true) => (v.2 d).2

theorem get_val {u g : ℕ} (v : Node u g) (i : Axis g) :
    (get v i : ℕ) = label v i := by
  rcases i with _ | ⟨d, b⟩
  · rfl
  · cases b <;> rfl

def nodeEquiv (u g : ℕ) : Node u g ≃ ((i : Axis g) → Fin (arity u i)) where
  toFun := get
  invFun v := (v none, fun d => (v (some (d, false)), v (some (d, true))))
  left_inv v := by
    exact Prod.ext rfl (funext fun d => Prod.ext rfl rfl)
  right_inv v := by
    funext i
    rcases i with _ | ⟨d, b⟩
    · rfl
    · cases b <;> rfl

abbrev Dimension (g : ℕ) := 6 * g + 1

theorem card_addressAxes (g : ℕ) : Fintype.card (Place g × Bool) = 6 * g := by
  simp [Place]
  omega

def Section3Grid_private_boolDigit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def addressAxes (g : ℕ) : (Place g × Bool) ≃ Fin (6 * g) :=
  ((finProdFinEquiv.prodCongr Section3Grid_private_boolDigit).trans finProdFinEquiv).trans
    (finCongr (show (3 * g) * 2 = 6 * g by omega))

def axisNumber (g : ℕ) : Axis g ≃ Fin (Dimension g) where
  toFun i := match i with
    | none => Fin.last (6 * g)
    | some a => (addressAxes g a).castSucc
  invFun j := if h : j.val < 6 * g then some ((addressAxes g).symm ⟨j.val, h⟩) else none
  left_inv i := by
    cases i with
    | none => simp
    | some a => simp [(addressAxes g a).isLt]
  right_inv j := by
    by_cases h : j.val < 6 * g
    · simp [h]
    · have hlast : j = Fin.last (6 * g) := Fin.ext (by
        have := j.isLt
        change j.val < 6 * g + 1 at this
        change j.val = 6 * g
        omega)
      subst j
      simp

/-- Labels are consecutive primes after 2, one coordinate at a time,
with the three plane labels last. -/
def labelIndex {u g : ℕ} (i : Axis g) (p : Fin (arity u i)) : Fin (6 * g * u + 3) :=
  finSumFinEquiv (match i with
  | none => Sum.inr p
  | some c => Sum.inl (finProdFinEquiv (addressAxes g c, p)))

noncomputable def labelPrime {u g : ℕ} (i : Axis g) (p : Fin (arity u i)) : ℕ :=
  Nat.nth Nat.Prime ((labelIndex i p : ℕ) + 1)

theorem labelPrime_prime {u g : ℕ} (i : Axis g) (p : Fin (arity u i)) :
    Nat.Prime (labelPrime i p) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem labelPrime_ne_two {u g : ℕ} (i : Axis g) (p : Fin (arity u i)) :
    labelPrime i p ≠ 2 := by
  intro h
  have hz := Nat.nth_injective Nat.infinite_setOf_prime (h.trans Nat.nth_prime_zero_eq_two.symm)
  change (labelIndex i p : ℕ) + 1 = 0 at hz
  omega

theorem Section3Grid_private_labelIndex_axis {u g : ℕ} {i j : Axis g}
    {p : Fin (arity u i)} {q : Fin (arity u j)}
    (h : labelIndex i p = labelIndex j q) : i = j := by
  unfold labelIndex at h
  have h := finSumFinEquiv.injective h
  cases i with
  | none => cases j <;> simp_all
  | some x =>
    cases j with
    | none => simp at h
    | some y =>
      have h := finProdFinEquiv.injective (Sum.inl.inj h)
      have h := (addressAxes g).injective (congrArg Prod.fst h)
      exact congrArg some h

theorem labelPrime_axis {u g : ℕ} {i j : Axis g} {p : Fin (arity u i)}
    {q : Fin (arity u j)} (h : labelPrime i p = labelPrime j q) : i = j := by
  have h := Nat.nth_injective Nat.infinite_setOf_prime h
  apply Section3Grid_private_labelIndex_axis (p := p) (q := q)
  exact Fin.ext (Nat.add_right_cancel h)

theorem labelPrime_injective {u g : ℕ} (i : Axis g) :
    Function.Injective (labelPrime (u := u) i) := by
  intro p q he
  have hi : labelIndex i p = labelIndex i q :=
    Fin.ext (Nat.add_right_cancel (Nat.nth_injective Nat.infinite_setOf_prime he))
  unfold labelIndex at hi
  have hi := finSumFinEquiv.injective hi
  cases i with
  | none => exact Sum.inr.inj hi
  | some x => exact congrArg Prod.snd (finProdFinEquiv.injective (Sum.inl.inj hi))

noncomputable def primeGroup (u : ℕ) {g : ℕ} (i : Axis g) : Finset ℕ :=
  Finset.univ.image (labelPrime (u := u) i)

noncomputable def grid (u g : ℕ) (hu : 2 ≤ u) : PrimeGrid (Dimension g) where
  groups k := primeGroup u ((axisNumber g).symm k)
  groupPrime k p hp := by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
    exact labelPrime_prime _ d
  disjointGroups {j k} h := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hp
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hq
    exact h ((axisNumber g).symm.injective (labelPrime_axis (hd.trans he.symm)))
  groupSize j := by
    dsimp only [primeGroup]
    rw [Finset.card_image_of_injective _ (labelPrime_injective _), Finset.card_univ, Fintype.card_fin]
    cases (axisNumber g).symm j <;> simp [arity]
    omega
  marker := 2
  markerPrime := Nat.prime_two
  markerOutside k h := by
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
    exact labelPrime_ne_two _ d hd

noncomputable def gridDigit {u g : ℕ} (hu : 2 ≤ u) (i : Axis g) :
    Fin (arity u i) ≃ ↑((grid u g hu).groups (axisNumber g i)) := by
  have hg : (grid u g hu).groups (axisNumber g i) = primeGroup u i := by simp [grid]
  refine Equiv.ofBijective (fun p => ⟨labelPrime i p, hg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) ?_
  constructor
  · intro x y he
    exact labelPrime_injective i (congrArg Subtype.val he)
  · intro q
    have hm : (q : ℕ) ∈ primeGroup u i := hg ▸ q.2
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
    exact ⟨p, Subtype.ext hp⟩

theorem gridDigit_val {u g : ℕ} (hu : 2 ≤ u) (i : Axis g) (p : Fin (arity u i)) :
    (gridDigit hu i p : ℕ) = labelPrime i p := by
  rfl

noncomputable def gridSite {u g : ℕ} (hu : 2 ≤ u) : Node u g ≃ (grid u g hu).Site :=
  (nodeEquiv u g).trans ((axisNumber g).piCongr (gridDigit hu))

theorem gridSite_val {u g : ℕ} (hu : 2 ≤ u) (v : Node u g) (i : Axis g) :
    (gridSite hu v (axisNumber g i) : ℕ) = labelPrime i (get v i) := by
  simp only [gridSite, Equiv.trans_apply, Equiv.piCongr_apply_apply, gridDigit_val]
  rfl

theorem gridSite_same_label {u g : ℕ} (hu : 2 ≤ u) (v w : Node u g) (i : Axis g) :
    ((gridSite hu v (axisNumber g i) : ℕ) = gridSite hu w (axisNumber g i)) ↔
      label v i = label w i := by
  rw [gridSite_val, gridSite_val, ← get_val, ← get_val]
  exact ⟨fun h => congrArg Fin.val (labelPrime_injective i h),
    fun h => congrArg (labelPrime i) (Fin.ext h)⟩

/-- Least alphabet size of the published construction. -/
theorem alphabetSize_min (n u : ℕ) (hu : 3 ≤ u) (ht : identifierCount n ≤ u ^ u) :
    alphabetSize n ≤ u :=
  Nat.find_min' (Section3Grid_private_alphabet_exists n) ⟨hu, ht⟩

/-- Least positive word length of the published construction. -/
theorem digitCount_min (n g : ℕ) (hg : 1 ≤ g)
    (ht : identifierCount n ≤ alphabetSize n ^ g) : digitCount n ≤ g :=
  Nat.find_min' (Section3Grid_private_digits_exists n) ⟨hg, ht⟩

end ExplicitDivision.Section3
