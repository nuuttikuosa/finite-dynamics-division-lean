module

public import Mathlib
public import ExplicitDivision.ReadCopyPrimes

/-! Write one selected copy mark and restore the divisor count after the
prime lookup and mark writer borrow register 59. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section3.Addresses Compiler

def appendSelectedCopy : Program :=
  .seq (.assign 60 (.reg 59)) (.seq readCopyPrimes (.seq writeCopyMark (.assign 59 (.reg 60))))

theorem appendSelectedCopy_scanFree : ScanFree appendSelectedCopy :=
  ⟨trivial,readCopyPrimes_scanFree,writeCopyMark_scanFree,trivial⟩

abbrev SelectedCopyKeeps (r : ℕ) : Prop :=
  r ≠ 60 ∧ r ≠ 64 ∧ r ≠ 58 ∧ CopyMarkKeeps r

def copyBodyDigits {u g : ℕ} (v : Node u g) : List ℕ :=
  (packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])

theorem copyBodyDigits_length {u g : ℕ} (v : Node u g) :
    (copyBodyDigits v).length = 6*g := by
  have H := siteCode_length v
  rw [siteCode_as_packedPairs,List.length_append] at H
  change (copyBodyDigits v).length+1 = 6*g+1 at H
  omega

theorem copyBodyDigits_words {u g : ℕ} (v : Node u g) {s : Store} {p : ℕ}
    (h : NatWords s p (siteCode v)) : NatWords s p (copyBodyDigits v) := by
  rw [siteCode_as_packedPairs] at h
  intro i hi
  exact (h i (by simp [copyBodyDigits] at hi ⊢; omega)).trans (List.getElem_append_left hi)

theorem copyBodyDigits_range {u g : ℕ} (v : Node u g) (d : ℕ) (h : d ∈ copyBodyDigits v) : d < u := by
  obtain ⟨q,hq,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with h|h
  · rw [h]; exact (v.2 j).1.isLt
  · rw [h]; exact (v.2 j).2.isLt

set_option maxHeartbeats 1300000 in
theorem appendSelectedCopy_correct_bounded {n : ℕ} (F : List (Triple n)) (B a : ℕ)
    (s : Store) (v : Node (alphabetSize n) (digitCount n)) (xs : List NumericMark)
    (l : Lit n) (hv : (standardAddresses n).InCopy v l) (hr : v ≠ (standardAddresses n).root v.1 l)
    (hS : StoreValuesLe B s) (hSrc : 95 < s 65) (hD : NatWords s (s 65) (siteCode v))
    (hG : s 49 = 6*digitCount n) (hSpan : s 65+6*digitCount n ≤ B)
    (hBase : 95 < s 53) (hRoom : s 53+3*(s 57+1) ≤ B)
    (hPal : 95 < s 83) (hPalRoom : s 83+6*digitCount n*alphabetSize n+3 ≤ B)
    (hU : s 84 = alphabetSize n) (hp : AxisPaletteAt s (alphabetSize n) (digitCount n))
    (hData : SlotData s (s 53) (packedSitePairs v)) (hFirst : IsFirstCopySlot (packedSitePairs v) v.1.val (s 57))
    (hPlane : s 55 = v.1.val) (hRadix : alphabetSize n+1 ≤ B)
    (hPower : 4*(alphabetSize n+1)^(6*digitCount n) ≤ B)
    (hA : 95 < a) (hPtr : s 74 = a+3*xs.length) (hCount : s 75 = xs.length)
    (hCap : s 74+3 ≤ B) (hMarks : NumericMarksAt s a xs) :
    let out := appendSelectedCopy.eval s
    let ys := xs++copyMarksAtSite F v
    (NumericMarksAt out a ys ∧ out 74 = a+3*ys.length ∧ out 75 = ys.length ∧
      ∀ r, SelectedCopyKeeps r → (r < s 74 ∨ s 74+3 ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s appendSelectedCopy := by
  let g := digitCount n
  let u := alphabetSize n
  let A := standardAddresses n
  let w := A.parent v l hv hr
  let d := w.coordinate.1
  let j : Axis g := some w.coordinate
  let ds := copyBodyDigits v
  let z := (v.2 d).2.val
  let x := primeAt (primeTable u g) j (get v j)
  let y := primeAt (primeTable u g) j (get w.node j)
  let m := numericMark (computeMark A (primeTable u g) (activeNodes A) (.copy v l hv hr : A.Instruction F))
  have hm : m = ⟨copyBodyKey u (axisNumber g j).val v.1.val ds,min x y,max x y⟩ :=
    numericCopyMark_fromBody A F v l hv hr
  have hSite : copyMarksAtSite F v = [m] := copyMarksAtSite_nonroot F v l hv hr
  obtain ⟨hIdx,hPlace⟩ := packedCopySlot_parent A v l hv hr (s 57) hFirst
  have hDigits := copyParent_digits A v l hv hr
  have hdigit : (get v j).val = z ∧ (get w.node j).val+1 = z := hDigits.2
  have hT : (!(decide ((v.2 d).1 = (v.2 d).2))) = w.coordinate.2 := by
    have H : w.coordinate.2.toNat = 1 - (decide ((v.2 d).1 = (v.2 d).2)).toNat := hDigits.1
    cases a1 : decide ((v.2 d).1 = (v.2 d).2) <;> cases a2 : w.coordinate.2 <;> simp_all
  let t := writeReg s 60 (s 59)
  let q := readCopyPrimes.eval t
  let b := writeCopyMark.eval q
  have hB : 95 ≤ B := by omega
  have hTFrame (r : ℕ) (h : r ≠ 60) : t r = s r := writeReg_diff _ _ _ _ h
  have t57 := hTFrame 57 (by decide)
  have t53 := hTFrame 53 (by decide)
  have t83 := hTFrame 83 (by decide)
  have t84 := hTFrame 84 (by decide)
  have htI : t 57 < (places g).length := t57.symm ▸ hIdx
  have hD' : SlotData t (t 53) (packedSitePairs v) := by
    rw [t53]
    intro i hi
    have H (k : ℕ) : t (s 53+3*i+k) = s (s 53+3*i+k) := hTFrame _ (by omega)
    rw [← Nat.add_zero (s 53+3*i),H 0,H 1,H 2]
    simpa using hData i hi
  have hP' : AxisPaletteAt t u g := by
    intro k
    rw [t83,t84]
    exact (hp k).frame fun _ _ => hTFrame _ (by omega)
  have hD'' : (places g)[t 57] = d := by simpa only [t57] using hPlace
  have hts : StoreValuesLe B t := by
    intro r
    by_cases h : r = 60
    · subst r; exact (show t 60 = s 59 from writeReg_same _ _ _).symm ▸ hS 59
    · rw [hTFrame _ h]; exact hS _
  have hread := readCopyPrimes_correct_bounded B t v hts (t53.symm ▸ hBase)
    (t53.symm ▸ t57.symm ▸ hRoom) (t83.symm ▸ hPal) (t83.symm ▸ hPalRoom) (t84.trans hU)
    hP' hD' htI d hD''
  let j' : Axis g := some (d, !(decide ((v.2 d).1 = (v.2 d).2)))
  have heAxis : j' = j := by
    change some (d, !(decide ((v.2 d).1 = (v.2 d).2))) = some w.coordinate
    exact congrArg some (Prod.ext rfl hT)
  have e64' : q 64 = (axisNumber g j).val :=
    hread.1.1.trans (congrArg (fun k => (axisNumber g k).val) heAxis)
  have hPrime {k k' : Axis g} (he : k = k') (z : Fin (arity u k)) (z' : Fin (arity u k'))
      (hz : z.val = z'.val) : primeAt (primeTable u g) k z = primeAt (primeTable u g) k' z' := by
    subst k'
    exact congrArg (primeAt (primeTable u g) k) (Fin.ext hz)
  have e58' : q 58 = x :=
    hread.1.2.1.trans (hPrime heAxis _ _ hdigit.1.symm)
  have e59' : q 59 = y :=
    hread.1.2.2.1.trans (hPrime heAxis _ _ (show z-1 = (get w.node j).val by have := hdigit.2; omega))
  have hQF (r : ℕ) (h : ReadCopyPrimesKeeps r) (h60 : r ≠ 60) : q r = s r :=
    (hread.1.2.2.2 r h).trans (hTFrame _ h60)
  have q65 := hQF 65 (by decide) (by decide)
  have q49 := hQF 49 (by decide) (by decide)
  have q55 := hQF 55 (by decide) (by decide)
  have q84 := hQF 84 (by decide) (by decide)
  have q74 := hQF 74 (by decide) (by decide)
  have q75 := hQF 75 (by decide) (by decide)
  have hQ : StoreValuesLe B q := program_eval_storeValuesLe t readCopyPrimes (show 1 ≤ B by omega)
    hts hread.2 readCopyPrimes_scanFree
  have hSrc' : 95 < q 65 := q65.symm ▸ hSrc
  have hSpan' : q 65+ds.length ≤ B := by rw [q65,copyBodyDigits_length]; exact hSpan
  have hWords : NatWords q (q 65) ds := by
    rw [q65]
    exact (copyBodyDigits_words v hD).frame fun r _ =>
      hQF _ (by unfold ReadCopyPrimesKeeps; omega) (by omega)
  have hData' : NumericMarksAt q a xs := by
    intro i hi
    exact (hMarks i hi).frame fun r _ => hQF _ (by unfold ReadCopyPrimesKeeps; omega) (by omega)
  have hOut : q 74+3 ≤ B := q74.symm ▸ hCap
  have hWriter := writeCopyMark_correct_bounded B a q ds xs hQ hSrc'
    (q49.trans (hG.trans (copyBodyDigits_length v).symm)) hSpan' hWords
    (fun z hz => (q84.trans hU).symm ▸ copyBodyDigits_range v z hz)
    ((q84.trans hU).symm ▸ hRadix) ((q55.trans hPlane).symm ▸ v.1.isLt)
    (by rw [q84,hU,copyBodyDigits_length]; exact hPower) hA (q74.trans hPtr)
    (by rw [q75]; omega) hOut hData'
  have hMark : NumericMark.mk (copyBodyKey (q 84) (q 64) (q 55) ds)
      (min (q 58) (q 59)) (max (q 58) (q 59)) = m := by
    rw [q84,hU,e64',q55,hPlane,e58',e59',hm]
  have hbD := hWriter.1.1
  have hb74 := hWriter.1.2.1
  rw [hMark] at hbD hb74
  have hBFrame (r : ℕ) (hk : CopyMarkKeeps r) (hs : r < s 74 ∨ s 74+3 ≤ r) : b r = q r :=
    hWriter.1.2.2.2 r hk (q74.symm ▸ hs)
  have hb60 : b 60 = s 59 :=
    (hBFrame _ (by decide) (Or.inl (by omega))).trans
      ((hread.1.2.2.2 60 (by decide)).trans (writeReg_same _ _ _))
  simp only [appendSelectedCopy,eval_seq,programBoundedIn_seq_iff,eval_assign,Expr.eval,hSite]
  change ((NumericMarksAt (writeReg b 59 (b 60)) a (xs++[m])) ∧ _) ∧
    ProgramBoundedIn B s (.assign 60 (.reg 59)) ∧ _ ∧ _ ∧ _
  refine ⟨⟨?_,?_,?_,?_⟩,⟨show 60 ≤ B by omega,show 59 ≤ B by omega⟩,hread.2,hWriter.2,
    ⟨show 59 ≤ B by omega,show 60 ≤ B by omega⟩⟩
  · intro i hi
    exact (hbD i hi).frame fun r _ => writeReg_diff _ _ _ _ (by omega)
  · exact (writeReg_diff _ _ _ _ (by decide)).trans hb74
  · exact (writeReg_diff _ _ _ _ (by decide)).trans
      (hWriter.1.2.2.1.trans (by rw [q75,hCount]; simp))
  · intro r hk hv
    by_cases he : r = 59
    · subst r
      exact (writeReg_same _ _ _).trans hb60
    · exact (writeReg_diff _ _ _ _ he).trans
        ((hBFrame r hk.2.2.2 hv).trans (hQF r ⟨hk.2.1,hk.2.2.1,he⟩ hk.1))

end ExplicitDivision.TheoremOne
