module

public import Mathlib
public import ExplicitDivision.CopySiteCursor

/-! Scan the sites in catalog order. The copy prefix is appended once
per active non-root site. The frame includes both divisor arrays and
their counters. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

def buildCopyMarks : Program := forCnt 88 81 appendCopySite

theorem buildCopyMarks_scanFree : ScanFree buildCopyMarks := ScanFree_forCnt appendCopySite_scanFree

abbrev CopyLoopKeeps (r : ℕ) : Prop := CopySiteKeeps r ∧ r ≠ 88

theorem copyMarksAtSite_length_le_one {n : ℕ} (F : List (Triple n))
    (v : Node (alphabetSize n) (digitCount n)) : (copyMarksAtSite F v).length ≤ 1 := by
  by_cases h : (standardAddresses n).Active v
  · obtain ⟨l,hc⟩ := h
    by_cases hr : v = (standardAddresses n).root v.1 l
    · simp [copyMarksAtSite_root F v l hc hr]
    · simp [copyMarksAtSite_nonroot F v l hc hr]
  · simp [copyMarksAtSite_inactive F v h]

theorem CopyMarkLoop_private_copyMarks_length_le {n : ℕ} (F : List (Triple n))
    (vs : List (Node (alphabetSize n) (digitCount n))) :
    (vs.flatMap (copyMarksAtSite F)).length ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have := copyMarksAtSite_length_le_one F v
    omega

set_option maxHeartbeats 2300000 in
theorem buildCopyMarks_correct_bounded {n : ℕ} (F : List (Triple n)) (B a : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hBase : 95 < s 80) (hG : s 49 = 6*digitCount n)
    (h40 : s 40 = digitCount n) (hScratch : 95 < s 42) (hScratchSep : s 42+9*digitCount n ≤ s 80)
    (hA : s 80+s 81*(6*digitCount n+2) ≤ a) (hCap : a+3*s 81+3 ≤ B)
    (hNS : s 81 = (nodeEnumeration (alphabetSize n) (digitCount n)).values.length)
    (hSites : SiteCatalogAt n s (s 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values)
    (hU : s 84 = alphabetSize n) (hUB : 2*alphabetSize n ≤ B)
    (hPal : 95 < s 83) (hPalSep : s 83+6*digitCount n*alphabetSize n+3 ≤ s 42)
    (hp : AxisPaletteAt s (alphabetSize n) (digitCount n))
    (hPower : 4*(alphabetSize n+1)^(6*digitCount n) ≤ B)
    (hPtr : s 74 = a) (hCount : s 75 = 0) :
    let out := buildCopyMarks.eval s
    let ys := compilerCopyMarks F
    (NumericMarksAt out a ys ∧ out 74 = a+3*ys.length ∧ out 75 = ys.length ∧
      ∀ r, CopyLoopKeeps r → (r < s 42 ∨ s 42+9*digitCount n ≤ r) →
        (r < a ∨ a+3*ys.length ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s buildCopyMarks := by
  let g := digitCount n
  change s 80+s 81*(6*g+2) ≤ a at hA
  change s 42+9*g ≤ s 80 at hScratchSep
  let u := alphabetSize n
  let vs := (nodeEnumeration u g).values
  let k := vs.length
  let ys := compilerCopyMarks F
  let copies (i : ℕ) := (vs.take i).flatMap (copyMarksAtSite F)
  have hcEnd : copies k = ys := by
    change (vs.take vs.length).flatMap (copyMarksAtSite F) = ys
    rw [List.take_length]
    exact (compilerCopyMarks_scan_sites F).symm
  have hcLen (i : ℕ) : (copies i).length ≤ i := by
    apply (CopyMarkLoop_private_copyMarks_length_le F (vs.take i)).trans
    simp
  have hcTotal (i : ℕ) : (copies i).length ≤ ys.length := by
    change (copies i).length ≤ (compilerCopyMarks F).length
    rw [compilerCopyMarks_scan_sites]
    change (copies i).length ≤ (vs.flatMap (copyMarksAtSite F)).length
    conv_rhs => rw [← List.take_append_drop i vs]
    rw [List.flatMap_append,List.length_append]
    exact Nat.le_add_right _ _
  have hB : 95 ≤ B := by omega
  have ha : 95 < a := by omega
  let P (i : ℕ) (t : Store) :=
    NumericMarksAt t a (copies i) ∧ t 74 = a+3*(copies i).length ∧ t 75 = (copies i).length
  let Q (t : Store) :=
    ∀ r, CopyLoopKeeps r → (r < s 42 ∨ s 42+9*g ≤ r) →
      (r < a ∨ a+3*ys.length ≤ r) → t r = s r
  have hiKeep (r : ℕ) (hr : 95 < r) : CopyLoopKeeps r := by
    unfold CopyLoopKeeps CopySiteKeeps ActiveCopyKeeps LoadCopySiteKeeps SelectSiteKeeps
      SelectedCopyKeeps CopyMarkKeeps CopyKeyKeeps ClauseLimitsKeeps TripleWriterKeeps
    omega
  have lo (t : Store) (ht : Q t) (r : ℕ) (hr : r ≤ 95) (hk : CopyLoopKeeps r) : t r = s r :=
    ht r hk (Or.inl (by omega)) (Or.inl (by omega))
  have hData (i : ℕ) (hi : i < k) (t : Store) (ht : Q t) (h88 : t 88 = i) :
      NatWords t (t 80+t 88*(6*g+2)) ((canonicalSiteActive n vs[i]).toNat::siteCode vs[i]) := by
    have H80 := lo t ht 80 (by decide) (by decide)
    rw [H80,h88]
    apply (hSites i hi).frame
    intro j hj
    have hw : j < 6*g+2 := by
      simpa only [List.length_cons,siteCode_length,Nat.add_assoc] using hj
    have H : (i+1)*(6*g+2) ≤ s 81*(6*g+2) := Nat.mul_le_mul_right _ (by rw [hNS]; exact hi)
    rw [Nat.add_mul,one_mul] at H
    change t (s 80+i*(6*g+2)+j) = s (s 80+i*(6*g+2)+j)
    exact ht _ (hiKeep _ (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  have hPalData (t : Store) (ht : Q t) : AxisPaletteAt t u g := by
    intro j
    rw [lo t ht 83 (by decide) (by decide),lo t ht 84 (by decide) (by decide)]
    apply (hp j).frame
    intro d hd
    have H := axisPrimeBlock_window u g j
    change d < (axisPrimeBlock u g j).length at hd
    have hIdx := (Nat.add_lt_add_left hd (u*j.val)).trans_le H
    have hAddr : s 83+s 84*j.val+d < s 42 := by
      rw [hU]; change s 83+u*j.val+d < s 42
      change s 83+6*g*u+3 ≤ s 42 at hPalSep
      omega
    exact ht _ (hiKeep _ (by omega)) (Or.inl hAddr) (Or.inl (by omega))
  have hStep (i : ℕ) (hi : i < k) (t : Store) (h88 : t 88 = i) (ht : Q t)
      (hP : P i t) (htS : StoreValuesLe B t) :
      let out := appendCopySite.eval t
      Q out ∧ out 88 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t appendCopySite := by
    have t80 := lo t ht 80 (by decide) (by decide)
    have t49 := lo t ht 49 (by decide) (by decide)
    have t40 := lo t ht 40 (by decide) (by decide)
    have t42 := lo t ht 42 (by decide) (by decide)
    have t83 := lo t ht 83 (by decide) (by decide)
    have t84 := lo t ht 84 (by decide) (by decide)
    have hi' : i < s 81 := by rw [hNS]; exact hi
    have hspan : t 80+t 88*(6*g+2)+(6*g+2) ≤ B := by
      rw [t80,h88]
      have H := Nat.mul_le_mul_right (6*g+2) (Nat.succ_le_of_lt hi')
      change (i+1)*(6*g+2) ≤ s 81*(6*g+2) at H
      rw [Nat.add_mul,one_mul] at H
      omega
    have hRoom : t 74+3 ≤ B := by
      rw [hP.2.1]
      have := hcLen i
      omega
    have h := appendCopySite_correct_bounded F B a t vs[i] (copies i) htS
      (t80.symm ▸ hBase) (t49.trans hG) (t40.trans h40) (t42.symm ▸ hScratch)
      (t42.symm ▸ t80.symm ▸ hScratchSep) hspan (hData i hi t ht h88)
      (t84.trans hU) hUB (t83.symm ▸ hPal) (t83.symm ▸ t42.symm ▸ hPalSep)
      (hPalData t ht) hPower ha (t42.symm ▸ (show s 42+9*g ≤ a by omega))
      hP.2.1 hP.2.2 hRoom hP.1
    have hE : copies i ++ copyMarksAtSite F vs[i] = copies (i+1) := by
      simp only [copies,List.take_succ_eq_append_getElem hi,List.flatMap_append,List.flatMap_singleton]
    have hNew := h.1.1
    have hPtr' := h.1.2.1
    have hCount' := h.1.2.2.1
    rw [hE] at hNew hPtr' hCount'
    refine ⟨?_,?_,⟨hNew,hPtr',hCount'⟩,h.2⟩
    · intro r hr hx hm
      have hm' : r < t 74 ∨ a+3*(copies (i+1)).length ≤ r := by
        have := hcTotal (i+1)
        rw [hP.2.1]
        omega
      exact (h.1.2.2.2 r hr.1 (t42.symm ▸ hx) (hE.symm ▸ hm')).trans (ht r hr hx hm)
    · exact (h.1.2.2.2 88 (by decide) (Or.inl (by rw [t42]; omega))
        (Or.inl (by rw [hP.2.1]; omega))).trans h88
  have hc : k = s 81 := hNS.symm
  have hLoop : CntStep 88 81 appendCopySite k B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,appendCopySite_scanFree,?_,?_,?_,?_,?_⟩
    · intro t j ht r hr hx hm
      exact (writeReg_diff _ _ _ _ hr.2).trans (ht r hr hx hm)
    · intro j t v ht
      exact ⟨fun i hi => (ht.1 i hi).frame (fun k hk => writeReg_diff _ _ _ _ (by omega)),
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.1,
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.2⟩
    · intro t ht
      exact (lo t ht 81 (by decide) (by decide)).trans hNS
    · intro i hi t h88 ht hp hV
      have H := hStep i hi t h88 ht hp hV
      exact ⟨H.1,H.2.1,H.2.2.1⟩
    · intro i hi t h88 ht hp hV
      exact (hStep i hi t h88 ht hp hV).2.2.2
  have hQ : Q s := fun _ _ _ _ => rfl
  have hP : P 0 s := by
    refine ⟨?_,?_,?_⟩
    · intro i hi; simp [copies] at hi
    · simpa [copies] using hPtr
    · simpa [copies] using hCount
  obtain ⟨hf,hs,_,_⟩ := forCnt_eval hLoop s hQ hP hS
  have hb := forCnt_bounded hLoop s hQ hP hS
  change NumericMarksAt _ a (copies k) ∧ _ = a+3*(copies k).length ∧ _ = (copies k).length at hs
  rw [hcEnd] at hs
  exact ⟨⟨hs.1,hs.2.1,hs.2.2,hf⟩,hb⟩

end ExplicitDivision.TheoremOne
