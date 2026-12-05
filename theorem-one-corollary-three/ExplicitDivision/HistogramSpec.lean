module

public import Mathlib
public import ExplicitDivision.AccumulateDivisors
public import ExplicitDivision.SignedTotals

/-! Match the natural-number histogram to the original signed coefficient. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler

def SignedCycleTerm.ofInteger (x : ℕ × ℤ) : SignedCycleTerm :=
  ⟨x.1, if x.2 < 0 then 1 else 0, x.2.natAbs⟩

theorem HistogramSpec_private_contribution_sub (a d : ℕ) (x : ℕ × ℤ) :
    ((SignedCycleTerm.ofInteger x).contribution a d 0 : ℤ)
      - ((SignedCycleTerm.ofInteger x).contribution a d 1 : ℤ)
      = (pairCoeff a x.1 d : ℤ)*x.2 := by
  have hg (b : ℕ) : (b : ℤ)*(x.2.natAbs : ℤ) = (b : ℤ)*x.2 ∨
      x.2 < 0 := by
    by_cases h : x.2 < 0
    · exact Or.inr h
    · exact Or.inl (congrArg ((b : ℤ)*·) (by omega))
  by_cases h : Nat.lcm a x.1 = d
  · by_cases hr : x.2 < 0
    · have hcast : (x.2.natAbs : ℤ) = -x.2 := by omega
      simp [SignedCycleTerm.contribution, SignedCycleTerm.ofInteger, hr, h,
        pairCoeff, hcast, mul_neg]
    · have hcast : (x.2.natAbs : ℤ) = x.2 := by omega
      simp [SignedCycleTerm.contribution, SignedCycleTerm.ofInteger, hr, h,
        pairCoeff, hcast]
  · simp [SignedCycleTerm.contribution, SignedCycleTerm.ofInteger, h, pairCoeff]

theorem HistogramSpec_private_termTotal_sub (a d : ℕ) (xs : List (ℕ × ℤ)) :
    (termTotal (xs.map SignedCycleTerm.ofInteger) a d 0 : ℤ)
      - (termTotal (xs.map SignedCycleTerm.ofInteger) a d 1 : ℤ)
      = (xs.map fun x => (pairCoeff a x.1 d : ℤ)*x.2).sum := by
  induction xs with
  | nil => simp [termTotal]
  | cons x xs ih =>
    simp only [List.map_cons, termTotal, List.sum_cons, Nat.cast_add] at ih ⊢
    have h := HistogramSpec_private_contribution_sub a d x
    omega

theorem divisorTotal_sub (P : NumericalPlan) (d : ℕ) :
    (divisorTotal P.divisor (P.signedTerms.map SignedCycleTerm.ofInteger) d 0 : ℤ)
      - (divisorTotal P.divisor (P.signedTerms.map SignedCycleTerm.ofInteger) d 1 : ℤ)
      = P.coefficient d := by
  unfold NumericalPlan.coefficient
  induction P.divisor with
  | nil => simp [divisorTotal]
  | cons a as ih =>
    simp only [divisorTotal, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    have h := HistogramSpec_private_termTotal_sub a d P.signedTerms
    omega

theorem histogram_target_multiplicity {n : ℕ} (F : List (Triple n)) (d : ℕ) :
    let P := compileTriples F
    let plus := divisorTotal P.divisor (P.signedTerms.map SignedCycleTerm.ofInteger) d 0
    let minus := divisorTotal P.divisor (P.signedTerms.map SignedCycleTerm.ofInteger) d 1
    minus ≤ plus ∧ plus-minus = (P.coefficient d).toNat := by
  dsimp only
  have h := divisorTotal_sub (compileTriples F) d
  have hn := compileTriples_coefficient_nonnegative F d
  omega

end ExplicitDivision.TheoremOne
