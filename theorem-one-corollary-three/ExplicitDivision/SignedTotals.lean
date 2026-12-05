module

public import Mathlib
public import ExplicitDivision.FormulaCompiler

/-! Relate split natural counters to the integer multiplicities in a
numerical plan. Feasibility of the half assignment applies to every formula. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler

def positiveTotal (xs : List ℤ) : ℕ := (xs.map Int.toNat).sum

def negativeTotal (xs : List ℤ) : ℕ := (xs.map fun x => (-x).toNat).sum

theorem splitTotal_sub (xs : List ℤ) :
    (positiveTotal xs : ℤ) - (negativeTotal xs : ℤ) = xs.sum := by
  induction xs with
  | nil => simp [positiveTotal, negativeTotal]
  | cons x xs ih =>
    have h : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega
    change (↑(x.toNat + positiveTotal xs) : ℤ) - (↑((-x).toNat + negativeTotal xs) : ℤ) =
      x+xs.sum
    push_cast
    omega

theorem splitTotal_le (xs : List ℤ) (M : ℕ) (h : ∀ x ∈ xs, x.natAbs ≤ M) :
    positiveTotal xs ≤ xs.length*M ∧ negativeTotal xs ≤ xs.length*M := by
  induction xs with
  | nil => simp [positiveTotal, negativeTotal]
  | cons x xs ih =>
    obtain ⟨hp, hn⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    have hxp : x.toNat ≤ M := by omega
    have hxn : (-x).toNat ≤ M := by omega
    change x.toNat+positiveTotal xs ≤ (xs.length+1)*M ∧
      (-x).toNat+negativeTotal xs ≤ (xs.length+1)*M
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem splitTotal_toNat (xs : List ℤ) (h : 0 ≤ xs.sum) :
    negativeTotal xs ≤ positiveTotal xs ∧
      positiveTotal xs-negativeTotal xs = xs.sum.toNat := by
  have he := splitTotal_sub xs
  omega

theorem compileTriples_coefficient_nonnegative {n : ℕ} (F : List (Triple n)) (d : ℕ) :
    0 ≤ (compileTriples F).coefficient d := by
  let I := standardIntervals F
  have hh : ∃ x, I.Feasible x := ⟨_, standard_half_feasible F⟩
  have hn : 0 ≤ (I.signedTarget d : ℚ) := by
    rw [I.cast_signedTarget d]
    exact I.target_nonnegative hh d
  rw [compileTriples_coefficient F d]
  exact_mod_cast hn

end ExplicitDivision.TheoremOne
