module

public import Mathlib
public import ExplicitDivision.ActiveCopyMark
public import ExplicitDivision.SiteCatalog

/-! Address a site by its row index and guard the copy operation with the
active flag written by the verified site catalog. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

def copySiteBaseExpr : Expr :=
  .add (.reg 80) (.mul (.reg 88) (.add (.reg 49) (.const 2)))

def loadCopySite : Program :=
  .seq (.assign 65 (.add copySiteBaseExpr (.const 1)))
    (.seq (.assign 87 (.regInd (.sub (.reg 65) (.const 1))))
      (.seq (.assign 66 (.reg 42))
        (.seq (.assign 6 (.reg 40)) (.assign 69 (.mul (.const 3) (.reg 40))))))

theorem loadCopySite_scanFree : ScanFree loadCopySite :=
  ⟨trivial,trivial,trivial,trivial,trivial⟩

abbrev LoadCopySiteKeeps (r : ℕ) : Prop :=
  r ≠ 65 ∧ r ≠ 87 ∧ r ≠ 66 ∧ r ≠ 6 ∧ r ≠ 69

set_option maxHeartbeats 1000000 in
theorem loadCopySite_correct_bounded_radix {u g : ℕ} (B : ℕ) (s : Store)
    (v : Node u g) (flag : Bool)
    (hBase : 95 < s 80) (hG : s 49 = 6*g) (h40 : s 40 = g)
    (hspan : s 80+s 88*(6*g+2)+(6*g+2) ≤ B)
    (hD : NatWords s (s 80+s 88*(6*g+2)) (flag.toNat::siteCode v)) :
    let p := s 80+s 88*(6*g+2)
    let t := loadCopySite.eval s
    (t 65 = p+1 ∧ t 87 = flag.toNat ∧ t 66 = s 42 ∧
      t 6 = g ∧ t 69 = 3*g ∧ NatWords t (t 65) (siteCode v) ∧
      ∀ r, LoadCopySiteKeeps r → t r = s r) ∧ ProgramBoundedIn B s loadCopySite := by
  let p := s 80+s 88*(6*g+2)
  let a := writeReg s 65 (p+1)
  let b := writeReg a 87 flag.toNat
  let c := writeReg b 66 (s 42)
  let d := writeReg c 6 g
  let e := writeReg d 69 (3*g)
  have hB : 95 ≤ B := by omega
  have hp : 95 < p := by dsimp [p]; omega
  have hp0 : s p = flag.toNat := by simpa [p] using hD 0 (by simp)
  have e0 : (Program.assign 65 (.add copySiteBaseExpr (.const 1))).eval s = a := by
    simp [eval_assign,Expr.eval,copySiteBaseExpr,hG,a,p]
  have e1 : (Program.assign 87 (.regInd (.sub (.reg 65) (.const 1)))).eval a = b := by
    simp [eval_assign,Expr.eval,a,b,writeReg_diff,show p ≠ 65 by omega,hp0]
  have e2 : (Program.assign 66 (.reg 42)).eval b = c := by simp [eval_assign,Expr.eval,a,b,c,writeReg_diff]
  have e3 : (Program.assign 6 (.reg 40)).eval c = d := by
    simp [eval_assign,Expr.eval,a,b,c,d,writeReg_diff,h40]
  have e4 : (Program.assign 69 (.mul (.const 3) (.reg 40))).eval d = e := by
    simp [eval_assign,Expr.eval,a,b,c,d,e,writeReg_diff,h40]
  have h0 : ProgramBoundedIn B s (.assign 65 (.add copySiteBaseExpr (.const 1))) := by
    change 65 ≤ B ∧ (80 ≤ B ∧ (88 ≤ B ∧ (49 ≤ B ∧ 2 ≤ B ∧ s 49+2 ≤ B) ∧
      s 88*(s 49+2) ≤ B) ∧ s 80+s 88*(s 49+2) ≤ B) ∧ 1 ≤ B ∧ s 80+s 88*(s 49+2)+1 ≤ B
    rw [hG]; omega
  have h1 : ProgramBoundedIn B a (.assign 87 (.regInd (.sub (.reg 65) (.const 1)))) := by
    change 87 ≤ B ∧ (65 ≤ B ∧ 1 ≤ B ∧ a 65 ≤ B) ∧ a 65-1 ≤ B
    rw [show a 65 = p+1 from writeReg_same _ _ _]
    change p+(6*g+2) ≤ B at hspan
    omega
  have h2 : ProgramBoundedIn B b (.assign 66 (.reg 42)) := ⟨by omega,show 42 ≤ B by omega⟩
  have h3 : ProgramBoundedIn B c (.assign 6 (.reg 40)) := ⟨by omega,show 40 ≤ B by omega⟩
  have h4 : ProgramBoundedIn B d (.assign 69 (.mul (.const 3) (.reg 40))) := by
    change 69 ≤ B ∧ 3 ≤ B ∧ 40 ≤ B ∧ 3*d 40 ≤ B
    have H : d 40 = g := by simp [a,b,c,d,writeReg_diff,h40]
    rw [H]
    change p+(6*g+2) ≤ B at hspan
    omega
  have hF (r : ℕ) (hk : LoadCopySiteKeeps r) : e r = s r := by
    rcases hk with ⟨h65,h87,h66,h6,h69⟩
    simp [a,b,c,d,e,writeReg_diff,h65,h87,h66,h6,h69]
  have hW : NatWords e (p+1) (siteCode v) := by
    intro i hi
    have hAddr : 95 < p+1+i := by omega
    rw [hF _ (by unfold LoadCopySiteKeeps; omega),show p+1+i = p+(i+1) by omega]
    exact hD (i+1) (by simp; omega)
  simp only [loadCopySite,eval_seq,programBoundedIn_seq_iff,e0,e1,e2,e3,e4]
  refine ⟨⟨by simp [e,d,c,b,a,writeReg_diff,p],by simp [e,d,c,b,writeReg_diff],
    by simp [e,d,c,writeReg_diff],by simp [e,d,writeReg_diff],by simp [e],?_,hF⟩,h0,h1,h2,h3,h4⟩
  have he : e 65 = p+1 := by simp [e,d,c,b,a,writeReg_diff]
  exact he.symm ▸ hW

theorem loadCopySite_correct_bounded {n : ℕ} (B : ℕ) (s : Store)
    (v : Node (alphabetSize n) (digitCount n))
    (hBase : 95 < s 80) (hG : s 49 = 6*digitCount n) (h40 : s 40 = digitCount n)
    (hspan : s 80+s 88*(6*digitCount n+2)+(6*digitCount n+2) ≤ B)
    (hD : NatWords s (s 80+s 88*(6*digitCount n+2)) ((canonicalSiteActive n v).toNat::siteCode v)) :
    let p := s 80+s 88*(6*digitCount n+2)
    let t := loadCopySite.eval s
    (t 65 = p+1 ∧ t 87 = (canonicalSiteActive n v).toNat ∧ t 66 = s 42 ∧
      t 6 = digitCount n ∧ t 69 = 3*digitCount n ∧ NatWords t (t 65) (siteCode v) ∧
      ∀ r, LoadCopySiteKeeps r → t r = s r) ∧ ProgramBoundedIn B s loadCopySite :=
  loadCopySite_correct_bounded_radix B s v (canonicalSiteActive n v) hBase hG h40 hspan hD

def appendCopySite : Program := .seq loadCopySite (.forN (.reg 87) appendActiveCopy)

theorem appendCopySite_scanFree : ScanFree appendCopySite :=
  ⟨loadCopySite_scanFree,appendActiveCopy_scanFree⟩

abbrev CopySiteKeeps (r : ℕ) : Prop := LoadCopySiteKeeps r ∧ ActiveCopyKeeps r

set_option maxHeartbeats 1300000 in
theorem appendCopySite_correct_bounded {n : ℕ} (F : List (Triple n)) (B a : ℕ)
    (s : Store) (v : Node (alphabetSize n) (digitCount n)) (xs : List NumericMark)
    (hS : StoreValuesLe B s) (hBase : 95 < s 80) (hG : s 49 = 6*digitCount n)
    (h40 : s 40 = digitCount n) (hScratch : 95 < s 42) (hScratchSep : s 42+9*digitCount n ≤ s 80)
    (hspan : s 80+s 88*(6*digitCount n+2)+(6*digitCount n+2) ≤ B)
    (hD : NatWords s (s 80+s 88*(6*digitCount n+2)) ((canonicalSiteActive n v).toNat::siteCode v))
    (hU : s 84 = alphabetSize n) (hUB : 2*alphabetSize n ≤ B)
    (hPal : 95 < s 83) (hPalSep : s 83+6*digitCount n*alphabetSize n+3 ≤ s 42)
    (hp : AxisPaletteAt s (alphabetSize n) (digitCount n))
    (hPower : 4*(alphabetSize n+1)^(6*digitCount n) ≤ B)
    (hA : 95 < a) (hMarkSep : s 42+9*digitCount n ≤ a)
    (hPtr : s 74 = a+3*xs.length) (hCount : s 75 = xs.length)
    (hCap : s 74+3 ≤ B) (hMarks : NumericMarksAt s a xs) :
    let out := appendCopySite.eval s
    let ys := xs++copyMarksAtSite F v
    (NumericMarksAt out a ys ∧ out 74 = a+3*ys.length ∧ out 75 = ys.length ∧
      ∀ r, CopySiteKeeps r → (r < s 42 ∨ s 42+9*digitCount n ≤ r) →
        (r < s 74 ∨ a+3*ys.length ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s appendCopySite := by
  let g := digitCount n
  let p := s 80+s 88*(6*g+2)
  let t := loadCopySite.eval s
  have h := loadCopySite_correct_bounded B s v hBase hG h40 hspan hD
  have hF (r : ℕ) (hk : LoadCopySiteKeeps r) : t r = s r := h.1.2.2.2.2.2.2 r hk
  have t65 : t 65 = p+1 := h.1.1
  have t87 : t 87 = (canonicalSiteActive n v).toNat := h.1.2.1
  have t66 : t 66 = s 42 := h.1.2.2.1
  have t74 := hF 74 (by decide)
  have t75 := hF 75 (by decide)
  have h87 : ExprBoundedIn B t (.reg 87) := show 87 ≤ B by omega
  have hE : appendCopySite.eval s = (Program.forN (.reg 87) appendActiveCopy).eval t := by
    simp only [appendCopySite,eval_seq,t]
  have hB : ProgramBoundedIn B s appendCopySite ↔
      ProgramBoundedIn B s loadCopySite ∧ ProgramBoundedIn B t (.forN (.reg 87) appendActiveCopy) :=
    programBoundedIn_seq_iff _ _ _ _
  rw [hE,hB]
  have htMarkers : NumericMarksAt t a xs := by
    intro i hi
    exact (hMarks i hi).frame fun _ _ => hF _ (by unfold LoadCopySiteKeeps; omega)
  cases hv : canonicalSiteActive n v
  · have hi : ¬(standardAddresses n).Active v := fun ha => by
      have := (canonicalSiteActive_iff n v).mpr ha
      rw [hv] at this
      contradiction
    have he : (Expr.reg 87).eval t = 0 := by simp [Expr.eval,t87,hv]
    obtain ⟨he,hb⟩ := skipZeroFor B t (.reg 87) appendActiveCopy he h87
    rw [he,copyMarksAtSite_inactive F v hi,List.append_nil]
    exact ⟨⟨htMarkers,t74.trans hPtr,t75.trans hCount,fun r h _ _ => hF r h.1⟩,h.2,hb⟩
  · have ha := (canonicalSiteActive_iff n v).mp hv
    have he : (Expr.reg 87).eval t = 1 := by simp [Expr.eval,t87,hv]
    have htS := program_eval_storeValuesLe s loadCopySite (show 1 ≤ B by omega) hS h.2 loadCopySite_scanFree
    have t83 := hF 83 (by decide)
    have t84 := hF 84 (by decide)
    have htPal : AxisPaletteAt t (alphabetSize n) g := by
      intro j
      rw [t83,t84]
      exact (hp j).frame fun _ _ => hF _ (by unfold LoadCopySiteKeeps; omega)
    have hS1 : 95 < t 65 := by rw [t65]; dsimp [p]; omega
    have hS2 : 95 < t 66 := t66.symm ▸ hScratch
    have hS3 : t 66+9*g ≤ t 65 := by rw [t66,t65]; dsimp [p]; omega
    have hS4 : max (t 65+6*g+1) (t 66+9*g) ≤ B := by
      rw [t66,t65,max_le_iff]
      change p+(6*g+2) ≤ B at hspan
      have hP : s 80 ≤ p := Nat.le_add_right _ _
      omega
    have hz := appendActiveCopy_correct_bounded F B a t v xs ha htS hS1 hS2
      h.1.2.2.2.1 h.1.2.2.2.2.1 ((hF 49 (by decide)).trans hG) h.1.2.2.2.2.2.1
      hS3 hS4 (t84.trans hU) hUB (t83.symm ▸ hPal) (t83.symm ▸ t66.symm ▸ hPalSep)
      htPal hPower hA (t66.symm ▸ hMarkSep) (t74.trans hPtr) (t75.trans hCount)
      (t74.symm ▸ hCap) htMarkers
    obtain ⟨he,hb⟩ := runOneFor B t (.reg 87) appendActiveCopy he h87 hz.2
    rw [he]
    exact ⟨⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,fun r hk hf hm =>
      (hz.1.2.2.2 r hk.2 (t66.symm ▸ hf) (t74.symm ▸ hm)).trans (hF r hk.1)⟩,h.2,hb⟩

end ExplicitDivision.TheoremOne
