module

public import ExplicitDivision.SquareMarks
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace ExplicitDivision

open scoped BigOperators

/-- Prime-square axes together with the distinguished base two. -/
structure SquareGrid (D : ℕ) where
  prime : Fin D → ℕ
  isPrime : ∀ j, (prime j).Prime
  distinct : Function.Injective prime
  odd : ∀ j, prime j ≠ 2

namespace SquareGrid

variable {D : ℕ} (G : SquareGrid D)

abbrev Coordinate (D : ℕ) := Option (Fin D)
abbrev Face (D : ℕ) := Fin D → Fin 3
abbrev Site (D : ℕ) := Fin D → Fin 2
abbrev TaggedFace (D : ℕ) := Bool × Face D

def base : Coordinate D → ℕ
  | none => 2
  | some j => G.prime j

theorem base_prime (i : Coordinate D) : (G.base i).Prime := by
  cases i with
  | none => exact Nat.prime_two
  | some j => exact G.isPrime j

theorem base_injective : Function.Injective G.base := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (G.odd _ h.symm).elim
  · exact (G.odd _ h).elim
  · exact congrArg some (G.distinct h)

def length (e : Coordinate D → ℕ) : ℕ := ∏ j, (G.base j) ^ e j

theorem length_pos (e : Coordinate D → ℕ) : 0 < G.length e :=
  Finset.prod_pos fun j _ => pow_pos (G.base_prime j).pos _

theorem factorization_pow_other {p q k : ℕ} (hp : p.Prime) (hne : q ≠ p) :
    (p ^ k).factorization q = 0 := by
  simp [Nat.factorization_pow, hp.factorization, Finsupp.single_apply, hne]

theorem length_factorization (e : Coordinate D → ℕ) (j : Coordinate D) :
    (G.length e).factorization (G.base j) = e j := by
  classical
  rw [length, Nat.factorization_prod_apply (fun i _ => (pow_pos (G.base_prime i).pos _).ne')]
  rw [Finset.sum_eq_single j]
  · exact Nat.factorization_pow_self (G.base_prime j)
  · intro i _ hi
    exact factorization_pow_other (G.base_prime i) (fun h => hi (G.base_injective h.symm))
  · simp

theorem length_factorization_zero (e : Coordinate D → ℕ) {q : ℕ}
    (h : ∀ i, G.base i ≠ q) : (G.length e).factorization q = 0 := by
  classical
  rw [length, Nat.factorization_prod_apply (fun i _ => (pow_pos (G.base_prime i).pos _).ne')]
  exact Finset.sum_eq_zero fun i _ => factorization_pow_other (G.base_prime i) (h i).symm

theorem length_injective : Function.Injective G.length := by
  intro e f h
  funext j
  have he := congrArg (fun t : ℕ => t.factorization (G.base j)) h
  simpa only [G.length_factorization] using he

theorem length_lcm (e f : Coordinate D → ℕ) :
    (G.length e).lcm (G.length f) = G.length (fun j => max (e j) (f j)) := by
  apply Nat.eq_of_factorization_eq
    (Nat.lcm_ne_zero (G.length_pos e).ne' (G.length_pos f).ne')
    (G.length_pos _).ne'
  intro q
  rw [Nat.factorization_lcm (G.length_pos e).ne' (G.length_pos f).ne']
  change max ((G.length e).factorization q) ((G.length f).factorization q) = _
  by_cases h : ∃ j, G.base j = q
  · obtain ⟨j,rfl⟩ := h
    simp only [length_factorization]
  · push_neg at h
    simp only [G.length_factorization_zero _ h, max_self]

theorem length_gcd (e f : Coordinate D → ℕ) :
    (G.length e).gcd (G.length f) = G.length (fun j => min (e j) (f j)) := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (G.length_pos e)).ne' (G.length_pos _).ne'
  intro q
  rw [Nat.factorization_gcd (G.length_pos e).ne' (G.length_pos f).ne']
  change min ((G.length e).factorization q) ((G.length f).factorization q) = _
  by_cases h : ∃ j, G.base j = q
  · obtain ⟨j,rfl⟩ := h
    simp only [length_factorization]
  · push_neg at h
    simp only [G.length_factorization_zero _ h, min_self]

theorem length_dvd {e f : Coordinate D → ℕ} (h : ∀ j, e j ≤ f j) :
    G.length e ∣ G.length f := by
  apply (Nat.factorization_le_iff_dvd (G.length_pos e).ne' (G.length_pos f).ne').mp
  intro q
  by_cases hq : ∃ j, G.base j = q
  · obtain ⟨j,rfl⟩ := hq
    simpa only [length_factorization] using h j
  · push_neg at hq
    simp only [G.length_factorization_zero _ hq, le_refl]

def lone (i : Coordinate D) (k : ℕ) : Coordinate D → ℕ :=
  fun j => if j = i then k else 0

theorem length_lone (i : Coordinate D) (k : ℕ) :
    G.length (lone i k) = (G.base i)^k := by
  classical
  unfold length
  rw [Finset.prod_eq_single i]
  · simp [lone]
  · intro j _ hj
    simp [lone, hj]
  · simp

def layer (b : Bool) : ℕ := if b then 2 else 0

def exponents (t : TaggedFace D) : Coordinate D → ℕ
  | none => layer t.1
  | some j => t.2 j

def period (t : TaggedFace D) : ℕ := G.length (exponents t)

def faceLength (e : Face D) : ℕ := G.period (false,e)

def anchor (i : Coordinate D) : ℕ := (G.base i)^2

@[simp] theorem anchor_none : G.anchor none = 4 := rfl
@[simp] theorem anchor_some (j : Fin D) : G.anchor (some j) = (G.prime j)^2 := rfl

theorem period_pos (t : TaggedFace D) : 0 < G.period t := G.length_pos _
theorem anchor_pos (i : Coordinate D) : 0 < G.anchor i := pow_pos (G.base_prime i).pos _

theorem period_injective : Function.Injective G.period := by
  rintro ⟨b,e⟩ ⟨c,f⟩ h
  have hh := G.length_injective h
  have hb : b = c := by
    have := congrFun hh none
    cases b <;> cases c <;> simp_all [exponents,layer]
  have hf : e = f := by
    funext j
    apply Fin.ext
    exact congrFun hh (some j)
  exact Prod.ext hb hf

def update (e : Face D) (i : Fin D) (k : Fin 3) : Face D := Function.update e i k

@[simp] theorem update_at (e : Face D) (i : Fin D) (k : Fin 3) :
    update e i k i = k := Function.update_self _ _ _
theorem update_other (e : Face D) {i j : Fin D} (h : j ≠ i) (k : Fin 3) :
    update e i k j = e j := Function.update_of_ne h _ _

def merge (i : Coordinate D) (t : TaggedFace D) : TaggedFace D :=
  match i with
  | none => (true,t.2)
  | some j => (t.1,update t.2 j 2)

theorem lcm_anchor_period (i : Coordinate D) (t : TaggedFace D) :
    (G.anchor i).lcm (G.period t) = G.period (merge i t) := by
  rw [anchor, ← G.length_lone, period, G.length_lcm]
  apply congrArg G.length
  funext j
  rcases i with _ | i <;> rcases j with _ | j
  · change max 2 (layer t.1) = 2
    rw [max_eq_left]
    unfold layer
    split <;> omega
  · simp [merge, exponents, lone]
  · simp [merge, exponents, lone]
  · by_cases h : j = i
    · subst j
      rw [show lone (some i) 2 (some i) = 2 by simp [lone]]
      change max 2 (t.2 i).val = (update t.2 i 2 i).val
      rw [update_at]
      change max 2 (t.2 i).val = 2
      exact max_eq_left (Nat.le_of_lt_succ (t.2 i).isLt)
    · simp [merge, exponents, lone, h, update_other _ h]

theorem gcd_anchor_period (i : Coordinate D) (t : TaggedFace D) :
    (G.anchor i).gcd (G.period t) = (G.base i) ^ exponents t i := by
  rw [anchor, ← G.length_lone, period, G.length_gcd, ← G.length_lone]
  apply congrArg G.length
  funext j
  by_cases h : j = i
  · subst j
    simp only [lone,if_true]
    apply min_eq_right
    rcases i with _ | i
    · change layer t.1 ≤ 2
      unfold layer
      split <;> omega
    · exact Nat.le_of_lt_succ (t.2 i).isLt
  · simp [lone, h]

theorem period_tag (e : Face D) : G.period (true,e) = 4 * G.faceLength e := by
  change G.length (exponents (true,e)) = 4 * G.length (exponents (false,e))
  rw [show (4 : ℕ) = G.length (lone none 2) by rw [length_lone]; rfl]
  unfold length
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add]
  cases i <;> simp [exponents,layer,lone]

def limit : ℕ := G.length (fun _ => 2)

theorem period_dvd_limit (t : TaggedFace D) : G.period t ∣ G.limit := by
  apply G.length_dvd
  rintro (_ | j)
  · change layer t.1 ≤ 2
    unfold layer
    split <;> omega
  · exact Nat.le_of_lt_succ (t.2 j).isLt

theorem period_factorization_guard (t : TaggedFace D) :
    (G.period t).factorization 2 = layer t.1 := G.length_factorization _ none

theorem anchor_factorization_guard (j : Fin D) :
    (G.anchor (some j)).factorization 2 = 0 := by
  rw [anchor_some]
  exact factorization_pow_other (G.isPrime j) (G.odd j).symm

theorem period_of_dvd_limit (b : ℕ) (hb : b ≠ 0) (hd : b ∣ G.limit)
    (hguard : b.factorization 2 ≠ 1) : ∃ t : TaggedFace D, G.period t = b := by
  have hl := (Nat.factorization_le_iff_dvd hb (G.length_pos _).ne').mpr hd
  have hle (i : Coordinate D) : b.factorization (G.base i) ≤ 2 := by
    have h := hl (G.base i)
    simpa [limit, length_factorization] using h
  let e : Face D := fun j => ⟨b.factorization (G.base (some j)), by have := hle (some j); omega⟩
  let tag := decide (b.factorization 2 = 2)
  refine ⟨(tag,e), Nat.eq_of_factorization_eq (G.period_pos _).ne' hb ?_⟩
  intro q
  by_cases h : ∃ i, G.base i = q
  · obtain ⟨i,rfl⟩ := h
    rw [period,length_factorization]
    rcases i with _ | j
    · have h2 := hle none
      change b.factorization 2 ≤ 2 at h2
      change layer tag = b.factorization 2
      simp only [tag,layer,decide_eq_true_eq]
      split <;> omega
    · rfl
  · push_neg at h
    rw [period,G.length_factorization_zero _ h]
    have hz := hl q
    change b.factorization q ≤ (G.length (fun _ => 2)).factorization q at hz
    rw [G.length_factorization_zero _ h] at hz
    omega

end SquareGrid
end ExplicitDivision
