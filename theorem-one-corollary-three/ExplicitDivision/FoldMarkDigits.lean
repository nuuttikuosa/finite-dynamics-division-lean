module

public import Mathlib
public import ExplicitDivision.MarkKeyLayout
public import ExplicitDivision.PaletteProduct

/-! Read coordinate digits once in increasing axis order. The multiplier
can also append a pair of equal coordinate digits in one iteration. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def foldMarkDigits (base scale seed : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun a x => base*a+scale*x) seed

def markDigits (xs : List ℕ) (free : ℕ) : List ℕ :=
  (xs.map (·+1)).set free 0

theorem markDigits_length (xs : List ℕ) (free : ℕ) : (markDigits xs free).length = xs.length := by
  simp [markDigits]

theorem markDigits_at (xs : List ℕ) (free i : ℕ) (hi : i < xs.length) :
    (markDigits xs free)[i]'(by rwa [markDigits_length]) = if i = free then 0 else xs[i]+1 := by
  simp [markDigits,List.getElem_set,eq_comm]

def markDigitWord : Expr := .regInd (.add (.reg 65) (.reg 68))

def readMarkDigit : Expr :=
  .mul (.sub (.const 1) (.eq (.reg 68) (.reg 64))) (.add markDigitWord (.const 1))

def foldMarkStep : Program :=
  .assign 69 (.add (.mul (.reg 67) (.reg 69)) (.mul (.reg 70) readMarkDigit))

def foldMarkProgram : Program := forCnt 68 66 foldMarkStep

theorem foldMarkProgram_scanFree : ScanFree foldMarkProgram := ScanFree_forCnt trivial

theorem foldMarkProgram_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hS : StoreValuesLe B s) (hbase : 95 < s 65) (hlen : s 66 = xs.length)
    (hspan : s 65+xs.length ≤ B) (hdata : NatWords s (s 65) xs)
    (hfit : ∀ i (hi : i < xs.length),
      s 67 * foldMarkDigits (s 67) (s 70) (s 69) ((markDigits xs (s 64)).take i)
        + s 70*(xs[i]+1) ≤ B)
    (hdigits : ∀ x ∈ xs, x+1 ≤ B) :
    let t := foldMarkProgram.eval s
    (t 69 = foldMarkDigits (s 67) (s 70) (s 69) (markDigits xs (s 64)) ∧
      ∀ r, r ≠ 68 → r ≠ 69 → t r = s r) ∧
    ProgramBoundedIn B s foldMarkProgram := by
  let n := xs.length
  let ds := markDigits xs (s 64)
  let Q (t : Store) := ∀ r, r ≠ 68 → r ≠ 69 → t r = s r
  let P (i : ℕ) (t : Store) := t 69 = foldMarkDigits (s 67) (s 70) (s 69) (ds.take i)
  have hB : 95 ≤ B := by omega
  have h66 (t : Store) (ht : Q t) : t 66 = n := (ht _ (by decide) (by decide)).trans hlen
  have hRead (t : Store) (ht : Q t) (i : ℕ) (hi : i < n) (h68 : t 68 = i) :
      markDigitWord.eval t = xs[i] := by
    simp only [markDigitWord,Expr.eval,ht 65 (by decide) (by decide),h68]
    rw [ht _ (by omega) (by omega)]
    exact hdata i hi
  have hDigits (t : Store) (ht : Q t) (i : ℕ) (hi : i < n) (h68 : t 68 = i) :
      readMarkDigit.eval t = ds[i]'(by rw [markDigits_length]; exact hi) := by
    rw [show ds[i]'(by rw [markDigits_length]; exact hi) =
      (if i = s 64 then 0 else xs[i]+1) from markDigits_at xs (s 64) i hi]
    by_cases h : i = s 64 <;>
      simp [readMarkDigit,Expr.eval,h68,ht 64 (by decide) (by decide),hRead t ht i hi h68,h]
  have hloop : CntStep 68 66 foldMarkStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,trivial,?_,?_,h66,?_,?_⟩
    · intro t j ht r h1 h2
      rw [writeReg_diff _ _ _ _ h1,ht _ h1 h2]
    · intro j t v ht
      exact (writeReg_diff _ _ _ _ (by decide : (69 : ℕ) ≠ 68)).trans ht
    · intro i hi t h68 ht hP _
      let a := s 67 * t 69 + s 70 * (readMarkDigit.eval t)
      have he : foldMarkStep.eval t = writeReg t 69 a := by
        simp only [foldMarkStep,eval_assign,Expr.eval,ht 67 (by decide) (by decide),
          ht 70 (by decide) (by decide),a]
      rw [he]
      refine ⟨fun r hir hjr => (writeReg_diff _ _ _ _ hjr).trans (ht _ hir hjr),
        (writeReg_diff _ _ _ _ (by decide)).trans h68,?_⟩
      change writeReg t 69 a 69 = foldMarkDigits (s 67) (s 70) (s 69) (ds.take (i+1))
      change t 69 = _ at hP
      have hi' : i < ds.length := by rw [markDigits_length]; exact hi
      rw [writeReg_same,List.take_succ_eq_append_getElem hi',show a =
        s 67 * (foldMarkDigits (s 67) (s 70) (s 69) (ds.take i)) + s 70*ds[i] by
          dsimp only [a]; rw [hP,hDigits t ht i hi h68]]
      simp only [foldMarkDigits,List.foldl_append,List.foldl_cons,List.foldl_nil]
    · intro i hi t h68 ht hP _
      have ha : t 65+t 68 ≤ B := by rw [ht 65 (by decide) (by decide),h68]; omega
      have hw : markDigitWord.eval t + 1 ≤ B := by
        rw [hRead t ht i hi h68]
        exact hdigits _ (List.getElem_mem hi)
      have Hword : ExprBoundedIn B t markDigitWord :=
        ⟨⟨show 65 ≤ B by omega,show 68 ≤ B by omega,ha⟩,ha⟩
      have hv : readMarkDigit.eval t ≤ xs[i]+1 := by
        rw [hDigits t ht i hi h68,show ds[i]'(by rw [markDigits_length]; exact hi) =
          (if i = s 64 then 0 else xs[i]+1) from markDigits_at xs (s 64) i hi]
        split <;> omega
      have Hread : ExprBoundedIn B t readMarkDigit :=
        ⟨⟨show 1 ≤ B by omega,⟨show 68 ≤ B by omega,show 64 ≤ B by omega⟩,show 1 ≤ B by omega⟩,
          ⟨Hword,show 1 ≤ B by omega,hw⟩,hv.trans (hdigits _ (List.getElem_mem hi))⟩
      have hsum : t 67*t 69+t 70*readMarkDigit.eval t ≤ B := by
        rw [ht 67 (by decide) (by decide),ht 70 (by decide) (by decide)]
        change t 69 = _ at hP
        rw [hP]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans (hfit i hi)
      exact ⟨show 69 ≤ B by omega,
        ⟨show 67 ≤ B by omega,show 69 ≤ B by omega,(Nat.le_add_right _ _).trans hsum⟩,
        ⟨show 70 ≤ B by omega,Hread,(Nat.le_add_left _ _).trans hsum⟩,hsum⟩
  have hQ : Q s := fun _ _ _ => rfl
  have hP : P 0 s := rfl
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hloop s hQ hP hS
  have hbound := forCnt_bounded hloop s hQ hP hS
  change _ = foldMarkDigits (s 67) (s 70) (s 69) (ds.take n) at hp
  have he : ds.take n = ds := by rw [← show ds.length = n from markDigits_length xs (s 64),List.take_length]
  rw [he] at hp
  exact ⟨⟨hp,hq⟩,hbound⟩

end ExplicitDivision.TheoremOne
