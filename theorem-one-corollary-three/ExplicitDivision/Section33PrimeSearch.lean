module

public import Mathlib
public import ExplicitDivision.Section33Primes

@[expose] public section

namespace ExplicitDivision.Section33

/-- Bounded trial division. The bound is on the numeric candidate, which
is polynomial in the requested prime index for this reduction. -/
def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem trialPrime_iff (p : ℕ) : trialPrime p = true ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt']
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h d hd hp he
    rcases h d hp with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd he)
  · intro h d hp
    by_cases hd : d < 2
    · exact Or.inl hd
    · exact Or.inr (fun he => h d (by omega) hp (Nat.dvd_of_mod_eq_zero he))

def trialRank (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun d => trialPrime d = true).card

theorem trialRank_eq (p : ℕ) : trialRank p = Nat.count Nat.Prime p := by
  rw [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext d
  simp [trialPrime_iff]

def primeSearchBound (k : ℕ) : ℕ := 16 * (k + 1) ^ 2

def nthPrimeExec (k : ℕ) : ℕ :=
  ((List.range (primeSearchBound k + 1)).find? (fun p =>
    trialPrime p && decide (trialRank p = k))).getD 2

theorem nthPrimeExec_correct (k : ℕ) : nthPrimeExec k = Nat.nth Nat.Prime k := by
  let f := fun p => trialPrime p && decide (trialRank p = k)
  let ls := List.range (primeSearchBound k + 1)
  let p := Nat.nth Nat.Prime k
  have hp : p ∈ ls := List.mem_range.mpr (Nat.lt_succ_of_le (nth_prime_le k))
  have hf : f p = true := by
    simp [f, p, trialPrime_iff, trialRank_eq, Nat.nth_mem_of_infinite Nat.infinite_setOf_prime,
      Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  unfold nthPrimeExec
  change (ls.find? f).getD 2 = p
  cases h : ls.find? f with
  | none =>
    have hfalse := List.find?_eq_none.mp h p hp
    simp [hf] at hfalse
  | some d =>
    have hd := List.find?_some h
    change f d = true at hd
    simp only [f, Bool.and_eq_true, trialPrime_iff, decide_eq_true_eq, trialRank_eq] at hd
    change d = Nat.nth Nat.Prime k
    rw [← hd.2]
    exact (Nat.nth_count hd.1).symm

/-- Return the requested number of odd prime labels, in order. -/
def generatePrimeLabels (count : ℕ) : List ℕ :=
  (List.range count).map (fun i => nthPrimeExec (i + 1))

theorem generatePrimeLabels_entry (count : ℕ) (i : Fin count) :
    (generatePrimeLabels count)[i.val]'(by simp [generatePrimeLabels, i.isLt]) =
      Nat.nth Nat.Prime (i.val + 1) := by
  simp [generatePrimeLabels, nthPrimeExec_correct]

end ExplicitDivision.Section33
