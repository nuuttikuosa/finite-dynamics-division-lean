module

public import Mathlib
public import ExplicitDivision.DivideDigits
public import ExplicitDivision.ExpandCycles

/-! Decode the equal-radix coordinates of one face or site. After handling
the plane separately (radix four for faces and three for sites), the
remaining digits all have the same radix. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def fixedRadixDigits (b x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => x % b :: fixedRadixDigits b (x / b) k

@[simp] theorem fixedRadixDigits_length (b x k : ℕ) :
    (fixedRadixDigits b x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [fixedRadixDigits, ih]

def storeDigit : Program :=
  .seq divideDigit
    (.seq (.assignInd (.reg 47) (.reg 24)) (.seq (.assign 7 (.reg 8)) (incr 47)))

def storeDigits : Program := .forN (.reg 49) storeDigit

theorem storeDigit_scanFree : ScanFree storeDigit := ⟨divideDigit_scanFree,trivial,trivial,trivial⟩

theorem storeDigits_scanFree : ScanFree storeDigits := storeDigit_scanFree

abbrev StoreDigitRun (r : ℕ) : Prop := r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 47

theorem storeDigit_correct_bounded (B : ℕ) (s : Store)
    (hs : StoreValuesLe B s) (hpos : 0 < s 6) (hbase : 63 < s 47) (hcap : s 47 + 1 ≤ B) :
    let t := storeDigit.eval s
    (t 47 = s 47+1 ∧ t (s 47) = s 7 % s 6 ∧ t 7 = s 7 / s 6 ∧
      ∀ r, StoreDigitRun r → r ≠ s 47 → t r = s r) ∧ ProgramBoundedIn B s storeDigit := by
  have hB : 64 ≤ B := by omega
  let t := divideDigit.eval s
  let u := writeReg t (s 47) (s 7 % s 6)
  let v := writeReg u 7 (s 7 / s 6)
  let w := writeReg v 47 (s 47+1)
  obtain ⟨⟨ht8, ht24, htF⟩, htBound⟩ := divideDigit_correct_bounded B s (by omega) hs hpos
  change t 8 = s 7 / s 6 at ht8
  change t 24 = s 7 % s 6 at ht24
  have ht47 : t 47 = s 47 := htF _ (by decide) (by decide) (by decide)
  have hu : (Program.assignInd (.reg 47) (.reg 24)).eval t = u := by
    simp only [eval_assignInd, Expr.eval, u, ht47, ht24]
  have hU (r : ℕ) (hr : r ≠ s 47) : u r = t r := writeReg_diff _ _ _ _ hr
  have hv : (Program.assign 7 (.reg 8)).eval u = v := by
    simp only [eval_assign, Expr.eval, v, hU 8 (by omega), ht8]
  have hv47 : v 47 = s 47 := (writeReg_diff _ _ _ _ (by decide)).trans ((hU _ (by omega)).trans ht47)
  have hw : (incr 47).eval v = w := by simp only [incr, eval_assign, Expr.eval, w, hv47]
  have hUbound : ProgramBoundedIn B t (.assignInd (.reg 47) (.reg 24)) :=
    ⟨show 47 ≤ B by omega, show 24 ≤ B by omega, show t 47 ≤ B by omega⟩
  have hVbound : ProgramBoundedIn B u (.assign 7 (.reg 8)) :=
    ⟨show 7 ≤ B by omega, show 8 ≤ B by omega⟩
  have hWbound : ProgramBoundedIn B v (incr 47) :=
    ⟨show 47 ≤ B by omega, show 47 ≤ B by omega, show 1 ≤ B by omega, show v 47+1 ≤ B by omega⟩
  simp only [storeDigit, eval_seq, programBoundedIn_seq_iff]
  change ((incr 47).eval ((Program.assign 7 (.reg 8)).eval
    ((Program.assignInd (.reg 47) (.reg 24)).eval t)) 47 = _ ∧ _ ∧ _ ∧ _) ∧
    (ProgramBoundedIn B s divideDigit ∧ _)
  rw [hu, hv, hw]
  refine ⟨⟨writeReg_same _ _ _, ?_, ?_, ?_⟩, htBound, hUbound, hVbound, hWbound⟩
  · exact (writeReg_diff _ _ _ _ (by omega : s 47 ≠ 47)).trans
      ((writeReg_diff _ _ _ _ (by omega : s 47 ≠ 7)).trans (writeReg_same _ _ _))
  · exact (writeReg_diff _ _ _ _ (by decide : (7 : ℕ) ≠ 47)).trans (writeReg_same _ _ _)
  · intro r hr hr'
    exact (writeReg_diff _ _ _ _ hr.2.2.2.2).trans
      ((writeReg_diff _ _ _ _ hr.1).trans ((hU r hr').trans (htF r hr.2.1 hr.2.2.1 hr.2.2.2.1)))

theorem FaceDigitRows_private_storeDigits_loop (B k : ℕ) (s : Store) (hs : StoreValuesLe B s)
    (hpos : 0 < s 6) (hbase : 63 < s 47) (hcap : s 47+k ≤ B) :
    let t := loopEval storeDigit k s
    (t 47 = s 47+k ∧
      (∀ i (hi : i < k), t (s 47+i) = (fixedRadixDigits (s 6) (s 7) k)[i]'(by simpa)) ∧
      (∀ r, StoreDigitRun r → r < s 47 ∨ s 47+k ≤ r → t r = s r)) ∧
    ∀ j, j < k → ProgramBoundedIn B (loopEval storeDigit j s) storeDigit := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    let t := storeDigit.eval s
    obtain ⟨⟨ht47, htRow, ht7, htFrame⟩, htB⟩ :=
      storeDigit_correct_bounded B s hs hpos hbase (by omega)
    change t 47 = s 47+1 at ht47
    change t (s 47) = s 7 % s 6 at htRow
    change t 7 = s 7 / s 6 at ht7
    have ht6 : t 6 = s 6 := htFrame 6 (by decide) (by omega)
    have htS := program_eval_storeValuesLe s storeDigit (by omega) hs htB storeDigit_scanFree
    obtain ⟨⟨huAddr, huRead, huFrame⟩, huB⟩ := ih t htS (by omega) (by omega) (by omega)
    simp only [loopEval_succ]
    refine ⟨⟨by rw [huAddr,ht47]; omega, ?_, ?_⟩, ?_⟩
    · intro i hi
      change loopEval storeDigit k t (s 47+i) = _
      cases i with
      | zero =>
        rw [Nat.add_zero, huFrame _ ⟨by omega,by omega,by omega,by omega,by omega⟩ (Or.inl (by omega))]
        exact htRow
      | succ i =>
        have he : s 47+(i+1) = t 47+i := by omega
        have hRead := huRead i (by omega)
        rw [he, hRead]
        simp only [fixedRadixDigits, List.getElem_cons_succ, ht6, ht7]
    · intro r hr hr'
      have h' : r < t 47 ∨ t 47+k ≤ r := by rcases hr' with h|h <;> omega
      have hne : r ≠ s 47 := by rcases hr' with h|h <;> omega
      exact (huFrame r hr h').trans (htFrame _ hr hne)
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using htB
      | succ j => rw [loopEval_succ]; exact huB _ (by omega)

theorem storeDigits_correct_bounded (B : ℕ) (s : Store) (hs : StoreValuesLe B s)
    (hpos : 0 < s 6) (hbase : 63 < s 47) (hcap : s 47+s 49 ≤ B) :
    let t := storeDigits.eval s
    (t 47 = s 47+s 49 ∧
      (∀ i (hi : i < s 49), t (s 47+i) = (fixedRadixDigits (s 6) (s 7) (s 49))[i]'(by simpa)) ∧
      (∀ r, StoreDigitRun r → r < s 47 ∨ s 47+s 49 ≤ r → t r = s r)) ∧
    ProgramBoundedIn B s storeDigits := by
  obtain ⟨h, hb⟩ := FaceDigitRows_private_storeDigits_loop B (s 49) s hs hpos hbase hcap
  simp only [storeDigits, eval_forN, Expr.eval, programBoundedIn_forN_iff]
  exact ⟨h, show 49 ≤ B by omega, hb⟩

end ExplicitDivision.TheoremOne
