module

public import Mathlib
public import ExplicitDivision.HistogramBounds
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Products of consecutive labels in the computed prime palette. The
input pointer and count are in registers 65 and 66. The result is in 67. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def NatWords (s : Store) (p : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), s (p+i) = xs[i]

theorem NatWords.frame {s t : Store} {p : ℕ} {xs : List ℕ}
    (h : NatWords s p xs) (hf : ∀ i < xs.length, t (p+i) = s (p+i)) :
    NatWords t p xs :=
  fun i hi => (hf i hi).trans (h i hi)

theorem NatWords.append {s : Store} {p : ℕ} {xs ys : List ℕ}
    (hx : NatWords s p xs) (hy : NatWords s (p+xs.length) ys) :
    NatWords s p (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · have hh : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    rw [List.getElem_append_right (by omega)]
    simpa only [show p+xs.length+(i-xs.length) = p+i by omega] using hy _ hh

def nextPaletteFactor : Expr := .regInd (.add (.reg 65) (.reg 68))

def paletteProductStep : Program := .assign 67 (.mul (.reg 67) nextPaletteFactor)

def paletteProduct : Program :=
  .seq (.assign 67 (.const 1)) (forCnt 68 66 paletteProductStep)

theorem paletteProduct_scanFree : ScanFree paletteProduct :=
  ⟨trivial, ScanFree_forCnt trivial⟩

theorem product_prefix_le (xs : List ℕ) (hpos : ∀ x ∈ xs, 0 < x)
    (k : ℕ) : (xs.take k).prod ≤ xs.prod := by
  have h : 0 < (xs.drop k).prod := List.prod_pos (fun x hx => hpos x (List.mem_of_mem_drop hx))
  calc
    _ = (xs.take k).prod * 1 := (mul_one _).symm
    _ ≤ (xs.take k).prod * (xs.drop k).prod := Nat.mul_le_mul_left _ h
    _ = xs.prod := by rw [← List.prod_append, List.take_append_drop]

theorem paletteProduct_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hs : StoreValuesLe B s) (hbase : 68 < s 65) (hlen : s 66 = xs.length)
    (hcap : s 65+xs.length ≤ B) (hdata : NatWords s (s 65) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hprod : xs.prod ≤ B) :
    let t := paletteProduct.eval s
    (t 67 = xs.prod ∧ ∀ r, r ≠ 67 → r ≠ 68 → t r = s r) ∧
      ProgramBoundedIn B s paletteProduct := by
  let base := s 65
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 67 → r ≠ 68 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 67 = (xs.take k).prod
  have hB : 69 ≤ B := by omega
  have h65 {t : Store} (ht : Q t) : t 65 = s 65 := ht _ (by decide) (by decide)
  have h66 {t : Store} (ht : Q t) : t 66 = n := (ht _ (by decide) (by decide)).trans hlen
  have hRead {t : Store} {i : ℕ} (hi : i < n) (ht : Q t) (h68 : t 68 = i) :
      nextPaletteFactor.eval t = xs[i] := by
    simp only [nextPaletteFactor, Expr.eval, h65 ht, h68]
    rw [ht _ (by omega) (by omega)]
    exact hdata i hi
  have hProd (i : ℕ) (hi : i < n) :
      (xs.take (i+1)).prod = (xs.take i).prod * xs[i] := by
    rw [List.take_succ_eq_append_getElem hi, List.prod_append]
    simp only [List.prod_cons, List.prod_nil, mul_one]
  have hStep : CntStep 68 66 paletteProductStep n B Q P := by
    refine ⟨by decide, by omega, by omega, by omega, trivial, ?_, ?_, fun _ => h66, ?_, ?_⟩
    · intro t v ht r hr hr'
      rw [writeReg_diff _ _ _ _ hr', ht _ hr hr']
    · intro j t v ht
      change (writeReg t 68 v) 67 = _
      rw [writeReg_diff _ _ _ _ (by decide : (67 : ℕ) ≠ 68)]
      exact ht
    · intro i hi t h68 ht hp _
      have he : paletteProductStep.eval t = writeReg t 67 ((xs.take i).prod * xs[i]) := by
        have hf : t 67 = (xs.take i).prod := hp
        simp only [paletteProductStep, eval_assign, Expr.eval, hf, hRead hi ht h68]
      rw [he]
      refine ⟨fun r hr hr' => (writeReg_diff _ _ _ _ hr).trans (ht _ hr hr'),
        (writeReg_diff _ _ _ _ (by decide)).trans h68, ?_⟩
      change writeReg t 67 ((xs.take i).prod * xs[i]) 67 = _
      rw [writeReg_same, hProd i hi]
    · intro i hi t h68 ht hp _
      have ha : t 65+t 68 ≤ B := by rw [h65 ht, h68]; omega
      have hmul : t 67 * nextPaletteFactor.eval t ≤ B := by
        rw [show t 67 = (xs.take i).prod from hp, hRead hi ht h68, ← hProd i hi]
        exact (product_prefix_le xs hpos _).trans hprod
      have hfactor : ExprBoundedIn B t nextPaletteFactor :=
        ⟨⟨show 65 ≤ B by omega, show 68 ≤ B by omega, ha⟩, ha⟩
      exact ⟨show 67 ≤ B by omega, show 67 ≤ B by omega, hfactor, hmul⟩
  let t := writeReg s 67 1
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hs _ (by omega)
  have htQ : Q t := fun _ h _ => writeReg_diff _ _ _ _ h
  have htP : P 0 t := by simp [P,t]
  have h := forCnt_eval hStep t htQ htP htS
  have hd := forCnt_bounded hStep t htQ htP htS
  have hh := h.2.1
  change _ = (xs.take xs.length).prod at hh
  rw [List.take_length] at hh
  simp only [paletteProduct, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  exact ⟨⟨hh,h.1⟩, ⟨show 67 ≤ B by omega, show 1 ≤ B by omega⟩, hd⟩

end ExplicitDivision.TheoremOne
