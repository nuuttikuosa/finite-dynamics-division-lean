module

public import Mathlib
public import ExplicitDivision.SelectedCopyMark

/-! Emit the canonical copy mark for an active site. The bound of the
one-iteration guard is zero at the root, so no palette lookup occurs there. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section3.Addresses Compiler

theorem skipZeroFor (B : ℕ) (s : Store) (e : Expr) (body : Program)
    (h : e.eval s = 0) (hb : ExprBoundedIn B s e) :
    (Program.forN e body).eval s = s ∧ ProgramBoundedIn B s (.forN e body) := by
  refine ⟨?_,hb,?_⟩
  · simp [Program.eval,h,loopEval_zero]
  · intro j hj
    rw [h] at hj
    omega

theorem runOneFor (B : ℕ) (s : Store) (e : Expr) (body : Program)
    (h : e.eval s = 1) (hb : ExprBoundedIn B s e) (hBody : ProgramBoundedIn B s body) :
    (Program.forN e body).eval s = body.eval s ∧ ProgramBoundedIn B s (.forN e body) := by
  refine ⟨?_,hb,?_⟩
  · simp [Program.eval,h,loopEval_succ,loopEval_zero]
  · intro j hj
    rw [h] at hj
    have H : j = 0 := by omega
    subst j
    simpa only [loopEval_zero] using hBody

def copyHasParent : Expr := .lt (.reg 57) (.reg 54)

def appendActiveCopy : Program :=
  .seq selectSiteCopySlot (.forN copyHasParent appendSelectedCopy)

theorem appendActiveCopy_scanFree : ScanFree appendActiveCopy :=
  ⟨selectSiteCopySlot_scanFree,appendSelectedCopy_scanFree⟩

abbrev ActiveCopyKeeps (r : ℕ) : Prop := SelectSiteKeeps r ∧ SelectedCopyKeeps r

set_option maxHeartbeats 1500000 in
theorem appendActiveCopy_correct_bounded {n : ℕ} (F : List (Triple n)) (B a : ℕ)
    (s : Store) (v : Node (alphabetSize n) (digitCount n)) (xs : List NumericMark)
    (hActive : (standardAddresses n).Active v) (hS : StoreValuesLe B s)
    (hSrc : 95 < s 65) (hDst : 95 < s 66)
    (h6 : s 6 = digitCount n) (h69 : s 69 = 3*digitCount n) (h49 : s 49 = 6*digitCount n)
    (hD : NatWords s (s 65) (siteCode v))
    (hSep : s 66+9*digitCount n ≤ s 65)
    (hSpan : max (s 65+6*digitCount n+1) (s 66+9*digitCount n) ≤ B)
    (hU : s 84 = alphabetSize n) (hUB : 2*alphabetSize n ≤ B)
    (hPal : 95 < s 83) (hPalSep : s 83+6*digitCount n*alphabetSize n+3 ≤ s 66)
    (hp : AxisPaletteAt s (alphabetSize n) (digitCount n))
    (hPower : 4*(alphabetSize n+1)^(6*digitCount n) ≤ B)
    (hA : 95 < a) (hMarkSep : s 66+9*digitCount n ≤ a)
    (hPtr : s 74 = a+3*xs.length) (hCount : s 75 = xs.length)
    (hCap : s 74+3 ≤ B) (hMarks : NumericMarksAt s a xs) :
    let out := appendActiveCopy.eval s
    let ys := xs++copyMarksAtSite F v
    (NumericMarksAt out a ys ∧ out 74 = a+3*ys.length ∧ out 75 = ys.length ∧
      ∀ r, ActiveCopyKeeps r → (r < s 66 ∨ s 66+9*digitCount n ≤ r) →
        (r < s 74 ∨ a+3*ys.length ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s appendActiveCopy := by
  let g := digitCount n
  let u := alphabetSize n
  let t := selectSiteCopySlot.eval s
  have hB : 95 ≤ B := by omega
  have ht := selectSiteCopySlot_correct_bounded B s v hS hSrc hDst (digitCount_spec n).1
    h6 h69 hD (Or.inr hSep) hSpan hUB
  have hTF (r : ℕ) (hk : SelectSiteKeeps r) (ha : r < s 66 ∨ s 66+9*g ≤ r) : t r = s r :=
    ht.1.2.2.2.2.2 r hk ha
  have low (r : ℕ) (hr : r ≤ 95) (hk : SelectSiteKeeps r) : t r = s r :=
    hTF r hk (Or.inl (by omega))
  have t65 := low 65 (by decide) (by decide)
  have t49 := low 49 (by decide) (by decide)
  have t83 := low 83 (by decide) (by decide)
  have t84 := low 84 (by decide) (by decide)
  have t74 := low 74 (by decide) (by decide)
  have t75 := low 75 (by decide) (by decide)
  have t53 : t 53 = s 66 := ht.1.2.1
  have t54 : t 54 = 3*g := ht.1.2.2.1
  have t55 : t 55 = v.1.val := ht.1.2.2.2.1
  have tD : SlotData t (t 53) (packedSitePairs v) := ht.1.2.2.2.2.1
  have hFirst : IsFirstCopySlot (packedSitePairs v) v.1.val (t 57) := ht.1.1
  have hTest : ExprBoundedIn B t copyHasParent := ⟨show 57 ≤ B by omega,show 54 ≤ B by omega⟩
  obtain ⟨l,hv⟩ := hActive
  have hOut : appendActiveCopy.eval s = (Program.forN copyHasParent appendSelectedCopy).eval t := by
    simp only [appendActiveCopy,eval_seq,t]
  have hBounds : ProgramBoundedIn B s appendActiveCopy ↔
      ProgramBoundedIn B s selectSiteCopySlot ∧ ProgramBoundedIn B t (.forN copyHasParent appendSelectedCopy) :=
    programBoundedIn_seq_iff _ _ _ _
  rw [hOut,hBounds]
  by_cases hr : v = (standardAddresses n).root v.1 l
  · have H := hFirst
    rw [hr] at H
    have hNo := copySlot_none_at_root (standardAddresses n) v.1 l (t 57) H
    rw [packedSitePairs_length] at hNo
    change t 57 = 3*g at hNo
    have hFalse : copyHasParent.eval t = 0 := by simp [copyHasParent,Expr.eval,hNo,t54]
    obtain ⟨he,hb⟩ := skipZeroFor B t copyHasParent appendSelectedCopy hFalse hTest
    have hEmpty := copyMarksAtSite_root F v l hv hr
    rw [he,hEmpty,List.append_nil]
    have hM : NumericMarksAt t a xs := by
      intro i hi
      exact (hMarks i hi).frame fun j hj =>
        hTF _ (by unfold SelectSiteKeeps; omega) (Or.inr (by omega))
    exact ⟨⟨hM,t74.trans hPtr,t75.trans hCount,fun r h ha _ => hTF r h.1 ha⟩,ht.2,hb⟩
  · obtain ⟨hi,_⟩ := packedCopySlot_parent (standardAddresses n) v l hv hr (t 57) hFirst
    rw [places_length] at hi
    change t 57 < 3*g at hi
    have hRoom : t 53+3*(t 57+1) ≤ B := by
      have H : s 66+9*g ≤ B := (le_max_right _ _).trans hSpan
      rw [t53]
      omega
    have hReady : copyHasParent.eval t = 1 := by simp [copyHasParent,Expr.eval,t54,hi]
    have htS := program_eval_storeValuesLe s selectSiteCopySlot (show 1 ≤ B by omega) hS ht.2
      selectSiteCopySlot_scanFree
    have htD : NatWords t (t 65) (siteCode v) := by
      rw [t65]
      exact hD.frame fun j hj => hTF _ (by unfold SelectSiteKeeps; omega) (Or.inr (by omega))
    have htPal : AxisPaletteAt t u g := by
      intro j
      rw [t83,t84]
      apply (hp j).frame
      intro d hd
      have H := axisPrimeBlock_window u g j
      change d < (axisPrimeBlock u g j).length at hd
      have hR : s 83+s 84*j.val+d < s 66 := by
        rw [hU]
        change s 83+u*j.val+d < s 66
        change s 83+6*g*u+3 ≤ s 66 at hPalSep
        omega
      exact hTF _ (by unfold SelectSiteKeeps; omega) (Or.inl hR)
    have htM : NumericMarksAt t a xs := by
      intro i hi
      exact (hMarks i hi).frame fun j hj =>
        hTF _ (by unfold SelectSiteKeeps; omega) (Or.inr (by omega))
    have hsp : t 65+6*g ≤ B := by
      have H : s 65+6*g+1 ≤ B := (le_max_left _ _).trans hSpan
      rw [t65]
      omega
    have hps : t 83+6*g*u+3 ≤ B := by
      have H : s 66+9*g ≤ B := (le_max_right _ _).trans hSpan
      rw [t83]
      exact hPalSep.trans (by omega)
    have h := appendSelectedCopy_correct_bounded F B a t v xs l hv hr htS
      (t65.symm ▸ hSrc) htD (t49.trans h49) hsp (t53.symm ▸ hDst) hRoom
      (t83.symm ▸ hPal) hps (t84.trans hU) htPal tD hFirst t55 (by omega) hPower hA
      (t74.trans hPtr) (t75.trans hCount) (t74.symm ▸ hCap) htM
    obtain ⟨he,hb⟩ := runOneFor B t copyHasParent appendSelectedCopy hReady hTest h.2
    rw [he]
    refine ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,?_⟩,ht.2,hb⟩
    intro r hk ha hm
    have hm' : r < t 74 ∨ t 74+3 ≤ r := by
      have hL : (xs++copyMarksAtSite F v).length = xs.length+1 := by
        rw [copyMarksAtSite_nonroot F v l hv hr]
        simp
      rw [hL] at hm
      rw [t74,hPtr]
      omega
    exact (h.1.2.2.2 r hk.2 hm').trans (hTF r hk.1 ha)

end ExplicitDivision.TheoremOne
