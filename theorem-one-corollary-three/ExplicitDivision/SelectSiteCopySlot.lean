module

public import Mathlib
public import ExplicitDivision.WriteActiveSite

/-! Select the first eligible duplicated digit pair of a site. The pair
packing loop borrows the mark cursor and count, so save and restore them. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def saveMarkCursor : Program := .seq (.assign 38 (.reg 74)) (.assign 39 (.reg 75))

def restoreMarkCursor : Program := .seq (.assign 74 (.reg 38)) (.assign 75 (.reg 39))

def selectSiteCopySlot : Program :=
  .seq saveMarkCursor (.seq packSitePairs
    (.seq loadActiveInput (.seq firstCopySlot restoreMarkCursor)))

theorem selectSiteCopySlot_scanFree : ScanFree selectSiteCopySlot :=
  ⟨⟨trivial,trivial⟩,packSitePairs_scanFree,⟨trivial,trivial,trivial⟩,
    firstCopySlot_scanFree,⟨trivial,trivial⟩⟩

abbrev SelectSiteKeeps (r : ℕ) : Prop :=
  r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 23 ∧ r ≠ 38 ∧ r ≠ 39 ∧ r ≠ 53 ∧ r ≠ 54 ∧
  r ≠ 55 ∧ r ≠ 56 ∧ r ≠ 57 ∧ r ≠ 68 ∧ r ≠ 89 ∧ r ≠ 90 ∧ r ≠ 91

def IsFirstCopySlot (xs : List CopySlot) (plane i : ℕ) : Prop :=
  (i = xs.length ∧ ∀ j (hj : j < xs.length), ¬slotEligible plane xs[j]) ∨
    ∃ hj : i < xs.length, slotEligible plane xs[i] ∧
      ∀ j (hj' : j < xs.length), j < i → ¬slotEligible plane xs[j]

set_option maxHeartbeats 1300000 in
theorem selectSiteCopySlot_correct_bounded (B : ℕ) (s : Store)
    {u g : ℕ} (v : Node u g) (hS : StoreValuesLe B s)
    (hsrc : 95 < s 65) (hdst : 95 < s 66)
    (hg : 0 < g) (hradix : s 6 = g) (hn : s 69 = 3*g)
    (hmem : NatWords s (s 65) (siteCode v))
    (hsep : s 65+6*g+1 ≤ s 66 ∨ s 66+9*g ≤ s 65)
    (hcap : max (s 65+6*g+1) (s 66+9*g) ≤ B) (hU : 2*u ≤ B) :
    let t := selectSiteCopySlot.eval s
    (IsFirstCopySlot (packedSitePairs v) v.1.val (t 57) ∧
      t 53 = s 66 ∧ t 54 = 3*g ∧ t 55 = v.1.val ∧
      SlotData t (t 53) (packedSitePairs v) ∧
      ∀ r, SelectSiteKeeps r → (r < s 66 ∨ s 66+9*g ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s selectSiteCopySlot := by
  let a := s 65
  let b := s 66
  let ss := saveMarkCursor.eval s
  let x := packSitePairs.eval ss
  let y := loadActiveInput.eval x
  let z := firstCopySlot.eval y
  let t := restoreMarkCursor.eval z
  have hB : 95 ≤ B := by omega
  have hSave : ProgramBoundedIn B s saveMarkCursor := by
    exact ⟨⟨show 38 ≤ B by omega,show 74 ≤ B by omega⟩,
      ⟨show 39 ≤ B by omega,show 75 ≤ B by omega⟩⟩
  have hSF (r : ℕ) (h38 : r ≠ 38) (h39 : r ≠ 39) : ss r = s r := by
    simp [ss,saveMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff,h38,h39]
  have hs38 : ss 38 = s 74 := by simp [ss,saveMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have hs39 : ss 39 = s 75 := by simp [ss,saveMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have hss65 : ss 65 = a := hSF _ (by decide) (by decide)
  have hss66 : ss 66 = b := hSF _ (by decide) (by decide)
  have hssD : NatWords ss (ss 65) (siteCode v) := by
    rw [hss65]
    exact hmem.frame fun j hj => hSF _ (by omega) (by omega)
  have hssS := program_eval_storeValuesLe s saveMarkCursor (show 1 ≤ B by omega) hS hSave
    (by exact ⟨trivial,trivial⟩)
  have hBsrc : 95 < ss 65 := hss65.symm ▸ hsrc
  have hBdst : 95 < ss 66 := hss66.symm ▸ hdst
  have hSsep : ss 65+6*g+1 ≤ ss 66 ∨ ss 66+9*g ≤ ss 65 := hss65.symm ▸ hss66.symm ▸ hsep
  have hScap : max (ss 65+6*g+1) (ss 66+9*g) ≤ B := hss65.symm ▸ hss66.symm ▸ hcap
  have hP := packSitePairs_correct_bounded B ss v hssS hBsrc hBdst hg
    ((hSF _ (by decide) (by decide)).trans hradix) ((hSF _ (by decide) (by decide)).trans hn)
    hssD hSsep hScap
  have hPFrame (r : ℕ) (hk : PackPairsKeeps r) (ha : r < b ∨ b+9*g ≤ r) : x r = ss r :=
    hP.1.2 r hk (hss66.symm ▸ ha)
  have hLow (r : ℕ) (hr : r ≤ 95) (hk : PackPairsKeeps r) : x r = ss r :=
    hPFrame r hk (Or.inl (by omega))
  have hx65 : x 65 = a := (hLow _ (by decide) (by decide)).trans hss65
  have hx66 : x 66 = b := (hLow _ (by decide) (by decide)).trans hss66
  have hx69 : x 69 = 3*g := (hLow _ (by decide) (by decide)).trans
    ((hSF _ (by decide) (by decide)).trans hn)
  have hxPlane : x (a+6*g) = v.1.val := by
    refine (hPFrame _ (by unfold PackPairsKeeps; omega) ?_).trans
      ((hSF _ (by omega) (by omega)).trans
        ((hmem _ (by rw [siteCode_length]; omega)).trans (siteCode_plane v)))
    rcases hsep with h|h <;> dsimp only [a,b] <;> omega
  have hXP := hP.1.1
  rw [hss66] at hXP
  have hxS := program_eval_storeValuesLe ss packSitePairs (show 1 ≤ B by omega) hssS hP.2
    packSitePairs_scanFree
  have haCap : a+6*g+1 ≤ B := (le_max_left _ _).trans hcap
  have hbCap : b+9*g ≤ B := (le_max_right _ _).trans hcap
  have hyB : ProgramBoundedIn B x loadActiveInput := by
    bounded_simp [loadActiveInput]
    all_goals try rw [hx65,hx69]
    all_goals omega
  have hyF (r : ℕ) (h53 : r ≠ 53) (h54 : r ≠ 54) (h55 : r ≠ 55) : y r = x r := by
    simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,h53,h54,h55]
  have hy53 : y 53 = b := by simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx66]
  have hy54 : y 54 = 3*g := by simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx69]
  have hy55 : y 55 = v.1.val := by
    simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx65,hx69]
    rw [show a+2*(3*g) = a+6*g by omega]
    rw [writeReg_diff _ _ _ _ (by omega : a+6*g ≠ 54),
      writeReg_diff _ _ _ _ (by omega : a+6*g ≠ 53)]
    exact hxPlane
  have hyD : SlotData y (y 53) (packedSitePairs v) := by
    rw [hy53]
    intro i hi
    have H := hXP i hi
    change NatWords x (b+3*i) (KeyTriple.words (packedSitePairs v)[i]) at H
    have haddr (j : ℕ) : y (b+3*i+j) = x (b+3*i+j) :=
      hyF _ (by omega) (by omega) (by omega)
    have h0 := H 0 (by simp [KeyTriple.words])
    have h1 := H 1 (by simp [KeyTriple.words])
    have h2 := H 2 (by simp [KeyTriple.words])
    rw [← Nat.add_zero (b+3*i),haddr 0,haddr 1,haddr 2]
    simp only [Nat.add_zero,KeyTriple.words,List.getElem_cons_zero,List.getElem_cons_succ] at h0 h1 h2
    simp only [Nat.add_zero,h0,h1,h2]
  have hyS := program_eval_storeValuesLe x loadActiveInput (show 1 ≤ B by omega)
    hxS hyB (by exact ⟨trivial,trivial,trivial⟩)
  have hyBase : 63 < y 53 := hy53.symm ▸ (show 63 < b by omega)
  have hyCount : y 54 = (packedSitePairs v).length := hy54.trans (packedSitePairs_length v).symm
  have hyCap : y 53+3*(packedSitePairs v).length ≤ B := by
    rw [hy53,packedSitePairs_length]
    omega
  have hSel := firstCopySlot_correct_bounded B (2*u) y (packedSitePairs v) hyS hyBase
    hyCount hyCap hyD (by
      intro q hq
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
      have := (v.2 d).1.isLt
      have := (v.2 d).2.isLt
      change (v.2 d).1.val+(v.2 d).2.val ≤ 2*u
      omega) hU
  have hz38 : z 38 = s 74 := (hSel.2.1 _ (by decide) (by decide)).trans
    ((hyF _ (by decide) (by decide) (by decide)).trans ((hLow _ (by decide) (by decide)).trans hs38))
  have hz39 : z 39 = s 75 := (hSel.2.1 _ (by decide) (by decide)).trans
    ((hyF _ (by decide) (by decide) (by decide)).trans ((hLow _ (by decide) (by decide)).trans hs39))
  have ht (r : ℕ) (h74 : r ≠ 74) (h75 : r ≠ 75) : t r = z r := by
    simp [t,restoreMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff,h74,h75]
  have t74 : t 74 = s 74 := by
    simp [t,restoreMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff,hz38]
  have t75 : t 75 = s 75 := by
    simp [t,restoreMarkCursor,eval_seq,eval_assign,Expr.eval,writeReg_diff,hz39]
  have hty (r : ℕ) (h74 : r ≠ 74) (h75 : r ≠ 75) (h56 : r ≠ 56) (h57 : r ≠ 57) :
      t r = y r := (ht r h74 h75).trans (hSel.2.1 r h56 h57)
  have t53 : t 53 = b := (hty _ (by decide) (by decide) (by decide) (by decide)).trans hy53
  have t54 : t 54 = 3*g := (hty _ (by decide) (by decide) (by decide) (by decide)).trans hy54
  have t55 : t 55 = v.1.val := (hty _ (by decide) (by decide) (by decide) (by decide)).trans hy55
  have hTD : SlotData t (t 53) (packedSitePairs v) := by
    rw [t53]
    have HH := hyD
    rw [hy53] at HH
    intro i hi
    have hr (j : ℕ) : t (b+3*i+j) = y (b+3*i+j) := hty _ (by omega) (by omega) (by omega) (by omega)
    rw [← Nat.add_zero (b+3*i),hr 0,hr 1,hr 2]
    simpa using HH i hi
  have hSel' : IsFirstCopySlot (packedSitePairs v) v.1.val (t 57) := by
    rw [ht _ (by decide) (by decide),← hy55]
    exact hSel.1
  have hF (r : ℕ) (hk : SelectSiteKeeps r) (ha : r < b ∨ b+9*g ≤ r) : t r = s r := by
    by_cases h74 : r = 74
    · simpa [h74] using t74
    by_cases h75 : r = 75
    · simpa [h75] using t75
    unfold SelectSiteKeeps at hk
    have kp : PackPairsKeeps r := by unfold PackPairsKeeps; tauto
    exact (hty r h74 h75 (by tauto) (by tauto)).trans
      ((hyF r (by tauto) (by tauto) (by tauto)).trans
        ((hPFrame r kp ha).trans (hSF r (by tauto) (by tauto))))
  have hRestore : ProgramBoundedIn B z restoreMarkCursor :=
    ⟨⟨show 74 ≤ B by omega,show 38 ≤ B by omega⟩,
      ⟨show 75 ≤ B by omega,show 39 ≤ B by omega⟩⟩
  simp only [selectSiteCopySlot,eval_seq,programBoundedIn_seq_iff]
  exact ⟨⟨hSel',t53,t54,t55,hTD,hF⟩,hSave,hP.2,hyB,hSel.2.2,hRestore⟩

end ExplicitDivision.TheoremOne
