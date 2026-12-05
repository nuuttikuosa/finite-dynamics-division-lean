module

public import Mathlib
public import ExplicitDivision.MarkRankArithmetic
public import ExplicitDivision.SiteCatalogLayout
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! A copy line has one free duplicated coordinate and a fixed plane.
Compute its rank directly from the site's digits and that coordinate. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

def copyBodyKey (u axis plane : ℕ) (digits : List ℕ) : ℕ :=
  4*foldMarkDigits (u+1) 1 0 (markDigits digits axis)+(plane+1)

theorem copyBodyKey_rawLine {u g : ℕ} (a : Place g × Bool) (v : Node u g) :
    numericFaceKey (rawLine (some a) v) =
      copyBodyKey u (axisNumber g (some a)).val v.1.val
        ((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])) := by
  let ds := (packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])
  let i := (axisNumber g (some a)).val
  have hd : ds.length = 6*g := by
    dsimp [ds]
    simp [List.length_flatMap,packedSitePairs_length,Nat.mul_comm]
    omega
  have hi : i < ds.length := by
    rw [hd]
    exact (addressAxes g a).isLt
  have he : faceCode (rawLine (some a) v) = markDigits ds i ++ [v.1.val+1] := by
    rw [faceCode_rawLine,siteCode_as_packedPairs,List.map_append,List.map_singleton]
    have hdi : i < (ds.map (·+1)).length := by simpa using hi
    rw [List.set_append_left _ _ hdi]
    rfl
  unfold numericFaceKey copyBodyKey
  rw [he,axisRadices,← show (markDigits ds i).length = 6*g from (markDigits_length _ _).trans hd,
    ordinal_of_digits,foldMarkDigits_encode]
  simp
  rfl

def copyKeyInit : Program :=
  .seq (.assign 66 (.reg 49)) (.seq (.assign 67 (.add (.reg 84) (.const 1)))
    (.seq (.assign 69 (.const 0)) (.assign 70 (.const 1))))

def copyKeyProgram : Program :=
  .seq copyKeyInit (.seq foldMarkProgram
    (.assign 78 (.add (.mul (.const 4) (.reg 69)) (.add (.reg 55) (.const 1)))))

theorem copyKeyProgram_scanFree : ScanFree copyKeyProgram :=
  ⟨⟨trivial,trivial,trivial,trivial⟩,foldMarkProgram_scanFree,trivial⟩

abbrev CopyKeyKeeps (r : ℕ) : Prop :=
  r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 68 ∧ r ≠ 69 ∧ r ≠ 70 ∧ r ≠ 78

theorem copyKeyProgram_correct_bounded (B : ℕ) (s : Store) (ds : List ℕ)
    (hS : StoreValuesLe B s) (hbase : 95 < s 65) (hlen : s 49 = ds.length)
    (hspan : s 65+ds.length ≤ B) (hD : NatWords s (s 65) ds)
    (hDigits : ∀ d ∈ ds, d < s 84) (hRadix : s 84+1 ≤ B)
    (hPlane : s 55 < 3) (hP : 4*(s 84+1)^ds.length ≤ B) :
    let t := copyKeyProgram.eval s
    (t 78 = copyBodyKey (s 84) (s 64) (s 55) ds ∧
      ∀ r, CopyKeyKeeps r → t r = s r) ∧ ProgramBoundedIn B s copyKeyProgram := by
  let u := s 84
  let b := u+1
  let t := copyKeyInit.eval s
  let w := foldMarkProgram.eval t
  have hl (r : ℕ) (h1 : r ≠ 66) (h2 : r ≠ 67) (h3 : r ≠ 69) (h4 : r ≠ 70) : t r = s r := by
    simp [t,copyKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,h1,h2,h3,h4]
  have hB : 95 ≤ B := by omega
  have htB : ProgramBoundedIn B s copyKeyInit := by
    bounded_simp [copyKeyInit]
    omega
  have htS := program_eval_storeValuesLe s copyKeyInit (by omega) hS htB (by
    exact ⟨trivial,trivial,trivial,trivial⟩)
  have ht65 := hl 65 (by decide) (by decide) (by decide) (by decide)
  have ht64 := hl 64 (by decide) (by decide) (by decide) (by decide)
  have ht66 : t 66 = ds.length := by
    simpa [t,copyKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff] using hlen
  have ht67 : t 67 = b := by simp [t,copyKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,b,u]
  have ht69 : t 69 = 0 := by simp [t,copyKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have ht70 : t 70 = 1 := by simp [t,copyKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have htD : NatWords t (t 65) ds := by
    rw [ht65]
    exact hD.frame fun j hj => hl _ (by omega) (by omega) (by omega) (by omega)
  have hds : ∀ y ∈ markDigits ds (s 64), y < b := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < ds.length := by rwa [markDigits_length] at hi
    rw [markDigits_at ds _ i hi']
    have hh := hDigits _ (List.getElem_mem hi')
    change ds[i] < u at hh
    split <;> omega
  have hfit (i : ℕ) (hi : i < ds.length) :
      t 67*foldMarkDigits (t 67) (t 70) (t 69) ((markDigits ds (t 64)).take i)
        + t 70*(ds[i]+1) ≤ B := by
    rw [ht67,ht70,ht69,ht64]
    let xs := (markDigits ds (s 64)).take i
    have hlen : (xs++[ds[i]+1]).length = i+1 := by
      simp [xs,markDigits_length,Nat.min_eq_left hi.le]
    have h := foldMarkDigits_lt b 0 0 (by omega) (by simp) (xs++[ds[i]+1]) (by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact hds y (List.mem_of_mem_take hy)
      · have hh := hDigits _ (List.getElem_mem hi)
        simp only [List.mem_singleton] at hy
        rw [hy]
        change ds[i] < u at hh
        omega)
    rw [hlen,Nat.zero_add,foldMarkDigits_append] at h
    have hh := Nat.pow_le_pow_right (show 0 < b by omega) (show i+1 ≤ ds.length by omega)
    have hPow := Nat.mul_le_mul_right (b^ds.length) (show 1 ≤ 4 by decide)
    simp only [Nat.one_mul] at hPow
    exact h.le.trans (hh.trans (hPow.trans hP))
  have h := foldMarkProgram_correct_bounded B t ds htS (by rwa [ht65]) ht66 (by rwa [ht65])
    htD hfit (by intro x hx; have := hDigits x hx; omega)
  have hw69 : w 69 = foldMarkDigits b 1 0 (markDigits ds (s 64)) := by
    have hh := h.1.1
    rwa [ht67,ht69,ht70,ht64] at hh
  have hw55 : w 55 = s 55 := (h.1.2 _ (by decide) (by decide)).trans
    (hl _ (by decide) (by decide) (by decide) (by decide))
  have hVal : 4*w 69+(w 55+1) ≤ B := by
    have hz := foldMarkDigits_lt b 0 0 (by omega) (by simp) (markDigits ds (s 64)) hds
    rw [Nat.zero_add,markDigits_length,← hw69] at hz
    rw [hw55]
    have hPP : 4*b^ds.length ≤ B := hP
    omega
  simp only [copyKeyProgram,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_⟩,htB,h.2,⟨show 78 ≤ B by omega,?_⟩⟩
  · change writeReg w 78 (4*w 69+(w 55+1)) 78 = _
    rw [writeReg_same,hw69,hw55]
    rfl
  · intro r hr
    rcases hr with ⟨h66,h67,h68,h69,h70,h78⟩
    exact (writeReg_diff _ _ _ _ h78).trans ((h.1.2 _ h68 h69).trans (hl _ h66 h67 h69 h70))
  · change (4 ≤ B ∧ 69 ≤ B ∧ 4*w 69 ≤ B) ∧
      (55 ≤ B ∧ 1 ≤ B ∧ w 55+1 ≤ B) ∧ 4*w 69+(w 55+1) ≤ B
    omega

end ExplicitDivision.TheoremOne
