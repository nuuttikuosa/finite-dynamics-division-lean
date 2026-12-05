module

public import Mathlib
public import ExplicitDivision.MarkedIntervalsSpec

/-! Clause interval endpoints depend only on the three plane primes.
This avoids another site enumeration when generating clause marks. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses Compiler

def planePrimes (u g : ℕ) : Fin 3 → ℕ :=
  fun j => primeAt (u := u) (primeTable u g) (none : Axis g) j

def clausePrimeLimits (p : Fin 3 → ℕ) : ℕ × ℕ :=
  (min (p 0) (min (p 1) (p 2)), p 0+p 1+p 2)

theorem computeClauseMark_limits {n u g : ℕ} (a : Addresses n u g)
    {F : List (Triple n)} (c : Triple n) (hc : c ∈ F) :
    (computeMark a (primeTable u g) (activeNodes a) (.clause c hc)).limits =
      clausePrimeLimits (planePrimes u g) := by
  classical
  let v := a.onPlane (some ∘ c)
  let f := rawLine none (v 0)
  have hl : (computeMark a (primeTable u g) (activeNodes a) (.clause c hc)).limits.1 =
      (clausePrimeLimits (planePrimes u g)).1 := rfl
  have hW : (a.clauseTest c).total = (clausePrimeLimits (planePrimes u g)).2 := by
    change (∑ z ∈ ({v 0,v 1,v 2} : Finset (Node u g)), a.weight none z) = _
    have h01 : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)
    have h02 : v 0 ≠ v 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)
    have h12 : v 1 ≠ v 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
    have hw (j : Fin 3) : a.weight none (v j) = planePrimes u g j := by
      rw [weight,Addresses.site,gridSite_val,planePrimes,primeAt_correct]
      rfl
    simp [Finset.sum_insert,h01,h02,h12,hw,clausePrimeLimits,Nat.add_assoc]
  have hu : (computeMark a (primeTable u g) (activeNodes a) (.clause c hc)).limits.2 =
      (clausePrimeLimits (planePrimes u g)).2 := by
    change fullWeight (primeTable u g) (activeNodes a) f = _
    rw [fullWeight_correct a f,rawLine_correct a none (v 0)]
    change a.fullWeight (a.clauseTest c).face = _
    rw [a.fullWeight_marked,hW]
  exact Prod.ext hl hu

theorem computeSignMark_limits {n u g : ℕ} (a : Addresses n u g)
    {F : List (Triple n)} (v : Fin n) (j k : Fin 3) (h : j ≠ k) :
    (computeMark a (primeTable u g) (activeNodes a) (.sign v j k h : a.Instruction F)).limits =
      (min (planePrimes u g j) (planePrimes u g k),max (planePrimes u g j) (planePrimes u g k)) :=
  rfl

end ExplicitDivision.TheoremOne
