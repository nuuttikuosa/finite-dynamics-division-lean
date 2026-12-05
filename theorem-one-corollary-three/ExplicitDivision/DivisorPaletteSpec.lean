module

public import Mathlib
public import ExplicitDivision.AxisCyclesMachine
public import ExplicitDivision.BoundedWhilePrimes

/-! The palette's flat order matches the groups used by the paper's divisor.
The group at index `6*g` is the plane group. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler BoundedWhileInput BoundedWhilePrimes

def axisPrimeBlock (u g : ℕ) (j : Fin (Dimension g)) : List ℕ :=
  let axis := (axisNumber g).symm j
  (List.finRange (arity u axis)).map (primeAt (primeTable u g) axis)

def axisPrimeBlocks (u g : ℕ) : List (List ℕ) :=
  (List.finRange (Dimension g)).map (axisPrimeBlock u g)

@[simp] theorem axisPrimeBlocks_length (u g : ℕ) :
    (axisPrimeBlocks u g).length = Dimension g := by simp [axisPrimeBlocks]

theorem compileTriples_divisor_axisPrimeBlocks {n : ℕ} (F : List (Triple n)) :
    (compileTriples F).divisor = 2 :: (axisPrimeBlocks (alphabetSize n) (digitCount n)).map List.prod := by
  let u := alphabetSize n
  let g := digitCount n
  unfold compileTriples
  change (none :: (List.finRange (Dimension g)).map some).map
    (fun j : Option (Fin (Dimension g)) =>
      j.elim 2 (fun k => axisProduct (u := u) (primeTable u g) ((axisNumber g).symm k))) =
    2 :: (axisPrimeBlocks u g).map List.prod
  simp only [List.map_cons, Option.elim, axisPrimeBlocks, List.map_map, Function.comp_def]
  rfl

theorem axisPrimeBlock_length (u g : ℕ) (j : Fin (Dimension g)) :
    (axisPrimeBlock u g j).length = if j.val+1 = Dimension g then 3 else u := by
  change (axisPrimeBlock u g j).length = if j.val+1 = 6*g+1 then 3 else u
  have hlt : j.val < 6*g+1 := j.isLt
  by_cases hj : j.val < 6*g
  · have hn : j.val+1 ≠ 6*g+1 := by omega
    have hne : j.val ≠ 6*g := by omega
    simp [axisPrimeBlock, axisNumber, hj, hn, hne, arity]
  · have he : j.val = 6*g := by omega
    simp [axisPrimeBlock, axisNumber, hj, he, arity]

theorem labelIndex_axisBlock {u g : ℕ} (j : Fin (Dimension g))
    (x : Fin (arity u ((axisNumber g).symm j))) :
    (labelIndex ((axisNumber g).symm j) x).val = u*j.val+x.val := by
  generalize he : (axisNumber g).symm j = i at x ⊢
  have hj : axisNumber g i = j := by rw [← he, Equiv.apply_symm_apply]
  cases i with
  | none =>
    have h : j.val = 6*g := congrArg Fin.val hj.symm
    change 6*g*u+x.val = u*j.val+x.val
    rw [h, Nat.mul_comm u]
  | some i =>
    have h : j.val = (addressAxes g i).val := congrArg Fin.val hj.symm
    simp [labelIndex, finSumFinEquiv, finProdFinEquiv, h, Nat.add_comm, Nat.mul_comm]

theorem axisPrimeBlock_window (u g : ℕ) (j : Fin (Dimension g)) :
    u*j.val+(axisPrimeBlock u g j).length ≤ 6*g*u+3 := by
  rw [axisPrimeBlock_length]
  change u*j.val+(if j.val+1 = 6*g+1 then 3 else u) ≤ _
  have hlt : j.val < 6*g+1 := j.isLt
  by_cases h : j.val+1 = 6*g+1
  · have hj : j.val = 6*g := by omega
    simp [h,hj,Nat.mul_comm]
  · have hj : j.val+1 ≤ 6*g := by omega
    have hm : u*(j.val+1) ≤ 6*g*u := (Nat.mul_le_mul_left _ hj).trans_eq (Nat.mul_comm _ _)
    simp only [ite_eq_right h,Nat.mul_succ] at *
    omega

theorem axisPrimeBlock_positive (u g : ℕ) (j : Fin (Dimension g)) :
    ∀ x ∈ axisPrimeBlock u g j, 0 < x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [primeAt_correct]
  exact (labelPrime_prime _ _).pos

theorem axisPrimeBlock_prod_le (n : ℕ) (j : Fin (Dimension (digitCount n))) :
    (axisPrimeBlock (alphabetSize n) (digitCount n) j).prod ≤ scale n^12 := by
  change axisProduct (primeTable (alphabetSize n) (digitCount n)) ((axisNumber _).symm j) ≤ _
  rw [axisProduct_correct (standardAddresses n), Equiv.apply_symm_apply]
  exact divisor_length_le n (some j)

theorem paletteCompiler_axisPrimeBlock (f : ValidThreeCNF)
    (j : Fin (Dimension (digitCount f.val.numVars))) :
    NatWords (paletteCompiler.eval (bitInputStore f.encode))
      (paletteBase f+1+(alphabetSize f.val.numVars)*j.val)
      (axisPrimeBlock (alphabetSize f.val.numVars) (digitCount f.val.numVars) j) := by
  let n := f.val.numVars
  let u := alphabetSize n
  let g := digitCount n
  let a := (axisNumber g).symm j
  intro k hk
  have hh : k < arity u a := by
    simpa only [axisPrimeBlock,List.length_map,List.length_finRange,a,u,g,n] using hk
  let x : Fin (arity u a) := ⟨k,hh⟩
  have hidx : (labelIndex a x).val = u*j.val+k := labelIndex_axisBlock j x
  have hs := paletteCompiler_labels f (labelIndex a x)
  have hprime : (axisPrimeBlock u g j)[k] = primeAt (primeTable u g) a x := by
    simp [axisPrimeBlock,a,x]
  have hv : (primeTable u g)[(labelIndex a x).val]? =
      some ((generatePrimeLabels (labelCount n))[(labelIndex a x).val]'(by
        simp [generatePrimeLabels,labelCount,(labelIndex a x).isLt,u,g])) := by
    have h := (labelIndex a x).isLt
    simp [primeTable,labelCount,u,g,List.getElem?_eq_getElem,h]
  rw [hprime, primeAt, hv]
  have he : paletteBase f+1+u*j.val+k = paletteBase f+((labelIndex a x).val+1) := by
    rw [hidx]
    omega
  change (paletteCompiler.eval (bitInputStore f.encode)) (paletteBase f+1+u*j.val+k) = _
  rw [he, Option.getD_some]
  exact hs

end ExplicitDivision.TheoremOne
