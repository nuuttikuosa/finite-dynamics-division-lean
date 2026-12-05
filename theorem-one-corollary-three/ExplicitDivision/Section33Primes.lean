module

public import Mathlib
public import ExplicitDivision.Section3Grid
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.PrimeCounting

/-! A coarse, unconditional prime bound for the Section 3 construction. -/

@[expose] public section

namespace ExplicitDivision.Section33

open scoped BigOperators

theorem Section33Primes_private_centralBinom_le_prime_count (n : ℕ) (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.count Nat.Prime (2 * n + 1) := by
  classical
  rw [Nat.count_eq_card_filter_range, ← Nat.prod_pow_factorization_centralBinom]
  let s := (Finset.range (2 * n + 1)).filter Nat.Prime
  change _ ≤ (2 * n) ^ s.card
  have he : (∏ p ∈ s, p ^ (Nat.centralBinom n).factorization p) =
      ∏ p ∈ Finset.range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hs
    have hn' : ¬Nat.Prime p := fun h => hs (Finset.mem_filter.mpr ⟨hp, h⟩)
    simp [Nat.factorization_eq_zero_of_not_prime _ hn']
  rw [← he]
  calc
    _ ≤ ∏ _p ∈ s, 2 * n :=
      Finset.prod_le_prod' (fun p _ => Nat.pow_factorization_choose_le (by omega))
    _ = _ := by simp

theorem Section33Primes_private_nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ n := by positivity
    omega

/-- An elementary quadratic upper bound for the zero-indexed primes.
No asymptotic prime number theorem is needed. -/
theorem nth_prime_le (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 1) ^ 2 := by
  let r := k + 1
  let n := 8 * r ^ 2
  have hr : 1 ≤ r := by omega
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hn : 4 ≤ n := by dsimp [n]; nlinarith
  have hcount : r ≤ Nat.count Nat.Prime (2 * n + 1) := by
    by_contra h
    have hc : Nat.count Nat.Prime (2 * n + 1) ≤ r := by omega
    have hb : 2 * n ≤ (2 : ℕ) ^ (4 + 2 * r) := by
      dsimp [n]
      rw [pow_add, mul_comm 2 r, pow_mul]
      rw [← Nat.mul_assoc]
      norm_num only [show (2 : ℕ) * 8 = 16 by decide, show (2 : ℕ)^4 = 16 by decide]
      gcongr
      exact Section33Primes_private_nat_le_two_pow r
    have hexp : (4 + 2 * r) * r ≤ n := by dsimp [n]; nlinarith
    have hBinom : Nat.centralBinom n ≤ 2 ^ n := by
      calc
        Nat.centralBinom n ≤ (2 * n) ^ Nat.count Nat.Prime (2 * n + 1) :=
          Section33Primes_private_centralBinom_le_prime_count n (by omega)
        _ ≤ (2 * n) ^ r := Nat.pow_le_pow_right (by omega) hc
        _ ≤ ((2 : ℕ) ^ (4 + 2 * r)) ^ r := Nat.pow_le_pow_left hb _
        _ ≤ 2 ^ n := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) hexp
    have hh := Nat.four_pow_lt_mul_centralBinom n hn
    have hMul := Nat.mul_le_mul (Section33Primes_private_nat_le_two_pow n) hBinom
    rw [← mul_pow] at hMul
    change n * Nat.centralBinom n ≤ 4 ^ n at hMul
    exact (not_lt_of_ge hMul) hh
  have hlt : Nat.nth Nat.Prime k < 2 * n + 1 := by
    exact Nat.nth_lt_of_lt_count (by omega)
  change Nat.nth Nat.Prime k ≤ 16 * r ^ 2
  dsimp [n] at hlt
  omega

end ExplicitDivision.Section33
