module

public import Mathlib
public import ExplicitDivision.PaletteProduct
public import ExplicitDivision.FacePlanSpec

/-! Resolve the interval of one face from the default capacity sum and
the list of marked lines. Repeated marks are safe because they agree. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section3 Compiler

structure NumericMark where
  key : ℕ
  lower : ℕ
  upper : ℕ

def NumericMark.words (x : NumericMark) : List ℕ := [x.key, x.lower, x.upper]

def NumericMarksAt (s : Store) (p : ℕ) (xs : List NumericMark) : Prop :=
  ∀ i (hi : i < xs.length), NatWords s (p+3*i) xs[i].words

def selectLimits (xs : List NumericMark) (k defaultUpper : ℕ) : ℕ × ℕ :=
  xs.foldl (fun p x => if x.key = k then (x.lower,x.upper) else p) (0,defaultUpper)

def readMark (j : ℕ) : Expr :=
  .regInd (.add (.add (.reg 76) (.mul (.const 3) (.reg 79))) (.const j))

def scanMarkStep : Program :=
  .ifNZ (.eq (readMark 0) (.reg 78))
    (.seq (.assign 72 (readMark 1)) (.assign 73 (readMark 2))) .skip

def scanMarkedIntervals : Program :=
  .seq (.assign 72 (.const 0)) (forCnt 79 77 scanMarkStep)

theorem scanMarkedIntervals_scanFree : ScanFree scanMarkedIntervals :=
  ⟨trivial,ScanFree_forCnt ⟨⟨trivial,trivial⟩,trivial⟩⟩

theorem MarkedIntervalsMachine_private_scanMarkStep_eval (s : Store) (x : NumericMark) (hb : 95 < s 76)
    (hd : NatWords s (s 76+3*s 79) x.words) :
    scanMarkStep.eval s = if x.key = s 78 then
      writeReg (writeReg s 72 x.lower) 73 x.upper else s := by
  have h (j : ℕ) (hj : j < 3) : (readMark j).eval s = x.words[j]'(by simpa [NumericMark.words]) :=
    hd j (by simpa [NumericMark.words])
  have h0 : (readMark 0).eval s = x.key := h 0 (by decide)
  have h1 : (readMark 1).eval s = x.lower := h 1 (by decide)
  have h2 : (readMark 2).eval s = x.upper := h 2 (by decide)
  have he : (readMark 2).eval (writeReg s 72 x.lower) = (readMark 2).eval s := by
    simp only [readMark, Expr.eval, writeReg_diff _ _ _ _ (by decide : (76 : ℕ) ≠ 72),
      writeReg_diff _ _ _ _ (by decide : (79 : ℕ) ≠ 72)]
    rw [writeReg_diff _ _ _ _ (by omega)]
  by_cases hk : x.key = s 78 <;>
    simp [scanMarkStep,eval_seq,eval_assign,Expr.eval,h0,h1,h2,he,hk]

theorem MarkedIntervalsMachine_private_scanMarkStep_bounded (B : ℕ) (s : Store) (hb : 95 < s 76)
    (ha : s 76+3*s 79+3 ≤ B) :
    ProgramBoundedIn B s scanMarkStep := by
  have hB : 95 ≤ B := by omega
  have hRead (t : Store) (h76 : t 76 = s 76) (h79 : t 79 = s 79) (j : ℕ) (hj : j < 3) :
      ExprBoundedIn B t (readMark j) := by
    have h : t 76+3*t 79+j ≤ B := by omega
    exact ⟨⟨⟨show 76 ≤ B by omega,⟨show 3 ≤ B by omega,show 79 ≤ B by omega,
        show 3*t 79 ≤ B by omega⟩,show t 76+3*t 79 ≤ B by omega⟩,
      show j ≤ B by omega,h⟩,h⟩
  have hh : ProgramBoundedIn B ((Program.assign 72 (readMark 1)).eval s)
      (.assign 73 (readMark 2)) := by
    simp only [eval_assign]
    exact ⟨show 73 ≤ B by omega,hRead _
      (writeReg_diff _ _ _ _ (by decide)) (writeReg_diff _ _ _ _ (by decide)) 2 (by decide)⟩
  have hl : ProgramBoundedIn B s (.assign 72 (readMark 1)) :=
    ⟨show 72 ≤ B by omega,hRead _ rfl rfl 1 (by decide)⟩
  exact ⟨⟨hRead _ rfl rfl 0 (by decide),show 78 ≤ B by omega⟩,⟨hl,hh⟩,trivial⟩

theorem scanMarkedIntervals_correct_bounded (B : ℕ) (s : Store) (xs : List NumericMark)
    (hS : StoreValuesLe B s) (hbase : 95 < s 76) (hn : s 77 = xs.length)
    (hspan : s 76+3*xs.length ≤ B) (hdata : NumericMarksAt s (s 76) xs) :
    let t := scanMarkedIntervals.eval s
    (t 72 = (selectLimits xs (s 78) (s 73)).1 ∧ t 73 = (selectLimits xs (s 78) (s 73)).2 ∧
      ∀ r, r ≠ 72 → r ≠ 73 → r ≠ 79 → t r = s r) ∧
    ProgramBoundedIn B s scanMarkedIntervals := by
  let base := s 76
  let key := s 78
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 72 → r ≠ 73 → r ≠ 79 → t r = s r
  let P (k : ℕ) (t : Store) : Prop :=
    (t 72,t 73) = selectLimits (xs.take k) key (s 73)
  have hB : 95 ≤ B := by omega
  have h76 {t : Store} (ht : Q t) : t 76 = s 76 := ht _ (by decide) (by decide) (by decide)
  have h77 {t : Store} (ht : Q t) : t 77 = n :=
    (ht _ (by decide) (by decide) (by decide)).trans hn
  have h78 {t : Store} (ht : Q t) : t 78 = key := ht _ (by decide) (by decide) (by decide)
  have hWords (i : ℕ) (hi : i < n) (t : Store) (ht : Q t) (h79 : t 79 = i) :
      NatWords t (t 76+3*t 79) xs[i].words := by
    rw [h76 ht,h79]
    apply (hdata i hi).frame
    intro j hj
    exact ht _ (by omega) (by omega) (by omega)
  have hLoop : CntStep 79 77 scanMarkStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,⟨⟨trivial,trivial⟩,trivial⟩,?_,?_,
      fun _ => h77,?_,?_⟩
    · intro t j ht r h1 h2 h3
      rw [writeReg_diff _ _ _ _ h3,ht _ h1 h2 h3]
    · intro j t v ht
      change ((writeReg t 79 v) 72,(writeReg t 79 v) 73) = _
      rwa [writeReg_diff _ _ _ _ (by decide : (72 : ℕ) ≠ 79),
        writeReg_diff _ _ _ _ (by decide : (73 : ℕ) ≠ 79)]
    · intro i hi t h79 ht hp _
      have h := MarkedIntervalsMachine_private_scanMarkStep_eval t xs[i] (by rwa [h76 ht]) (hWords i hi t ht h79)
      rw [h78 ht] at h
      have he : selectLimits (xs.take (i+1)) key (s 73) =
          if xs[i].key = key then (xs[i].lower,xs[i].upper) else selectLimits (xs.take i) key (s 73) := by
        rw [List.take_succ_eq_append_getElem hi]
        simp only [selectLimits,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [h]
      by_cases hc : xs[i].key = key
      · rw [ite_eq_left hc]
        let u := writeReg (writeReg t 72 xs[i].lower) 73 xs[i].upper
        have hf (r : ℕ) (hr : r ≠ 72) (hr' : r ≠ 73) : u r = t r :=
          (writeReg_diff _ _ _ _ hr').trans (writeReg_diff _ _ _ _ hr)
        refine ⟨fun r h1 h2 h3 => (hf r h1 h2).trans (ht _ h1 h2 h3),
          (hf _ (by decide) (by decide)).trans h79,?_⟩
        change (u 72,u 73) = selectLimits _ key _
        rw [he,ite_eq_left hc]
        simp [u,writeReg_diff]
      · rw [ite_eq_right hc]
        refine ⟨ht,h79,?_⟩
        change (t 72,t 73) = selectLimits _ key _
        rwa [he,ite_eq_right hc]
    · intro i hi t h79 ht _ _
      exact MarkedIntervalsMachine_private_scanMarkStep_bounded B t (by rwa [h76 ht]) (by rw [h76 ht,h79]; omega)
  let t := writeReg s 72 0
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (Nat.zero_le B)
  have htQ : Q t := fun _ h _ _ => writeReg_diff _ _ _ _ h
  have htP : P 0 t := by simp [P,t,selectLimits,writeReg_diff]
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hLoop t htQ htP htS
  have hbound := forCnt_bounded hLoop t htQ htP htS
  change (_,_) = selectLimits (xs.take n) key (s 73) at hp
  simp only [n,List.take_length] at hp
  simp only [scanMarkedIntervals,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  exact ⟨⟨congrArg Prod.fst hp,congrArg Prod.snd hp,hq⟩,
    ⟨show 72 ≤ B by omega,show 0 ≤ B by omega⟩,hbound⟩

end ExplicitDivision.TheoremOne
