module

public import Mathlib
public import ExplicitDivision.FaceBoundsFromSiteCatalog
public import ExplicitDivision.StoreFaceRow

/-! Compute and store one canonical face row, reading the site and mark
arenas directly. The row address is indexed by the face ordinal. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33 Compiler

def visitCanonicalFace : Program := .seq faceHeader (.seq resolveFaceBounds storeFaceRow)

theorem visitCanonicalFace_scanFree : ScanFree visitCanonicalFace :=
  ⟨faceHeader_scanFree,resolveFaceBounds_scanFree,storeFaceRow_scanFree⟩

abbrev VisitFaceKeeps (r : ℕ) : Prop :=
  r ≠ 58 ∧ r ≠ 69 ∧ r ≠ 70 ∧ r ≠ 72 ∧ r ≠ 73 ∧ r ≠ 79 ∧ r ≠ 82 ∧ r ≠ 91 ∧ r ≠ 93

set_option maxHeartbeats 1000000 in
theorem VisitCanonicalFace_private_standardFaceHeader_bounded {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n))
    (B : ℕ) (s : Store) (hS : StoreValuesLe B s) (hcode : 95 < s 92) (hpal : 95 < s 83)
    (hN : s 94 = Dimension (digitCount n)) (hRadix : s 84 = alphabetSize n)
    (hspan : s 92+s 94 ≤ B) (hpalSpan : s 83+6*digitCount n*alphabetSize n+3 ≤ B)
    (hF : NatWords s (s 92) (faceCode f))
    (hp : ∀ j : Fin (Dimension (digitCount n)),
      NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j))
    (hB : scale n^99 ≤ B) :
    let t := faceHeader.eval s
    (t 69 = faceLength (primeTable (alphabetSize n) (digitCount n)) f ∧ t 70 = freeCount f % 2 ∧
      ∀ r, r ≠ 69 → r ≠ 70 → r ≠ 93 → t r = s r) ∧ ProgramBoundedIn B s faceHeader := by
  let u := alphabetSize n
  let g := digitCount n
  let rows := canonicalHeaderEntries f
  have hn : rows.length = Dimension g := by
    simp [rows,canonicalHeaderEntries,axisEnumeration,Enumeration.transport,Enumeration.fin,g]
  have hPrime : ∀ i (hi : i < rows.length),
      let a := s 83+s 84*i+(rows[i].1-1)
      a ≤ B ∧ s a = rows[i].2 := by
    intro i hi
    let j : Fin (Dimension g) := ⟨i,by omega⟩
    let ax := (axisNumber g).symm j
    let d := faceDefaultDigit f ax
    have hrow : rows[i] = faceHeaderEntry f ax := by
      simp [rows,canonicalHeaderEntries,axisEnumeration,Enumeration.transport,Enumeration.fin,j,ax,g]
    have hidx : (rows[i].1-1) = d.val := by
      rw [hrow]
      cases he : f ax <;> simp [faceHeaderEntry,d,faceDefaultDigit,he]
    simp only [hidx]
    have hWidth' : (axisPrimeBlock u g j).length = arity u ax := by simp [axisPrimeBlock,ax]
    have hD : d.val < (axisPrimeBlock u g j).length := by rw [hWidth']; exact d.isLt
    have hL := axisPrimeBlock_window u g j
    change u*i+(axisPrimeBlock u g j).length ≤ 6*g*u+3 at hL
    have hV : (axisPrimeBlock u g j)[d.val] = rows[i].2 := by
      rw [hrow]
      simp [faceHeaderEntry,axisPrimeBlock,ax,d,Fin.eta,u,g]
    have h := hp j d.val hD
    change s (s 83+s 84*i+d.val) = _ at h
    refine ⟨?_,h.trans hV⟩
    rw [hRadix]
    change s 83+u*i+d.val ≤ B
    change s 83+6*g*u+3 ≤ B at hpalSpan
    omega
  have hpos : ∀ x ∈ rows, 0 < x.2 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp only [faceHeaderEntry]
    rw [primeAt_correct]
    exact (labelPrime_prime _ _).pos
  have hprod := (canonicalHeaderEntries_labelBound f).trans
    ((Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide : 84 ≤ 99)).trans hB)
  have h := faceHeader_correct_bounded B s rows hS hcode hpal (hN.trans hn.symm)
    (show s 92+rows.length ≤ B from (hN.trans hn.symm) ▸ hspan)
    (show NatWords s (s 92) (rows.map Prod.fst) from
      (canonicalHeaderEntries_codes f).symm ▸ hF) hPrime hpos hprod
  have hlen := h.1.1.trans (canonicalHeaderEntries_period f)
  have hfree := h.1.2.1.trans (congrArg (·%2) (canonicalHeaderEntries_free f))
  exact ⟨⟨hlen,hfree,h.1.2.2⟩,h.2⟩

set_option maxHeartbeats 1300000 in
theorem visitCanonicalFace_correct_bounded {n : ℕ} (F : List (Triple n))
    (f : RawFace (alphabetSize n) (digitCount n)) (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hsite : 95 < s 80) (hface : 95 < s 92) (hpal : 95 < s 83)
    (hWidth : s 94 = Dimension (digitCount n)) (hRadix : s 84 = alphabetSize n)
    (hWidthB : s 94+1 ≤ B)
    (hn : s 81 = (nodeEnumeration (alphabetSize n) (digitCount n)).values.length)
    (hsSpan : s 80+s 81*(s 94+1) ≤ B) (hfSpan : s 92+s 94 ≤ B)
    (hpSpan : s 83+6*digitCount n*alphabetSize n+3 ≤ B)
    (hsData : SiteCatalogAt n s (s 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values)
    (hfData : NatWords s (s 92) (faceCode f))
    (hpData : ∀ j : Fin (Dimension (digitCount n)),
      NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j))
    (hB : scale n^99 ≤ B)
    (hmBase : 95 < s 76) (hmCount : s 77 = (canonicalNumericMarks F).length)
    (hmSpan : s 76+3*(canonicalNumericMarks F).length ≤ B)
    (hmData : NumericMarksAt s (s 76) (canonicalNumericMarks F))
    (hkey : s 78 = numericFaceKey f) (hOut : 95 < s 95) (hOutSpan : s 95+4*s 88+4 ≤ B) :
    let t := visitCanonicalFace.eval s
    NatWords t (s 95+4*s 88) (canonicalFaceRow F f).words ∧
      (∀ r, VisitFaceKeeps r → (r < s 95+4*s 88 ∨ s 95+4*s 88+4 ≤ r) → t r = s r) ∧
      ProgramBoundedIn B s visitCanonicalFace := by
  let t := faceHeader.eval s
  let w := defaultFaceUpper.eval t
  let v := resolveFaceBounds.eval t
  have hBudget : 95 ≤ B := by omega
  have h := VisitCanonicalFace_private_standardFaceHeader_bounded f B s hS hface hpal hWidth hRadix hfSpan hpSpan hfData hpData hB
  have ht (r : ℕ) (hk : VisitFaceKeeps r) : t r = s r :=
    h.1.2.2 r hk.2.1 hk.2.2.1 hk.2.2.2.2.2.2.2.2
  have htHigh (r : ℕ) (hr : 95 < r) : t r = s r := h.1.2.2 r (by omega) (by omega) (by omega)
  have htS := program_eval_storeValuesLe s faceHeader (by omega) hS h.2 faceHeader_scanFree
  have ht80 := ht 80 (by decide)
  have ht81 := ht 81 (by decide)
  have ht92 := ht 92 (by decide)
  have ht94 := ht 94 (by decide)
  have ht83 := ht 83 (by decide)
  have ht84 := ht 84 (by decide)
  have ht76 := ht 76 (by decide)
  have ht77 := ht 77 (by decide)
  have ht78 := ht 78 (by decide)
  have htSite : SiteCatalogAt n t (t 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values := by
    rw [ht80]
    intro i hi
    exact (hsData i hi).frame fun j hj => htHigh _ (by omega)
  have htFace : NatWords t (t 92) (faceCode f) := by
    rw [ht92]
    exact hfData.frame fun j hj => htHigh _ (by omega)
  have htPal : ∀ j : Fin (Dimension (digitCount n)),
      NatWords t (t 83+t 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j) := by
    intro j
    rw [ht83,ht84]
    exact (hpData j).frame fun d hd => htHigh _ (by omega)
  have htMarks : NumericMarksAt t (t 76) (canonicalNumericMarks F) := by
    rw [ht76]
    intro i hi
    exact (hmData i hi).frame fun j hj => htHigh _ (by omega)
  have htSiteBase : 95 < t 80 := ht80.symm ▸ hsite
  have htFaceBase : 95 < t 92 := ht92.symm ▸ hface
  have htPalBase : 95 < t 83 := ht83.symm ▸ hpal
  have htWidthB : t 94+1 ≤ B := ht94.symm ▸ hWidthB
  have htSiteSpan : t 80+t 81*(t 94+1) ≤ B := by rw [ht80,ht81,ht94]; exact hsSpan
  have htFaceSpan : t 92+t 94 ≤ B := by rw [ht92,ht94]; exact hfSpan
  have htPalSpan : t 83+6*digitCount n*alphabetSize n+3 ≤ B := ht83.symm ▸ hpSpan
  have hdefault := defaultUpper_from_siteCatalog B n t f htS htSiteBase htFaceBase htPalBase
    (ht94.trans hWidth) (ht84.trans hRadix) htWidthB (ht81.trans hn)
    htSiteSpan htFaceSpan htPalSpan htSite htFace htPal hB
  have htMarkBase : 95 < t 76 := ht76.symm ▸ hmBase
  have htMarkSpan : t 76+3*(canonicalNumericMarks F).length ≤ B := ht76.symm ▸ hmSpan
  have hresolve := resolveFaceBounds_correct_bounded F f B t htS hdefault htMarkBase
    (ht77.trans hmCount) htMarkSpan htMarks (ht78.trans hkey)
  have hw (r : ℕ) (h58 : r ≠ 58) (h73 : r ≠ 73) (h82 : r ≠ 82) (h91 : r ≠ 91) (h93 : r ≠ 93) :
      w r = t r := hdefault.1.2 r h58 h73 h82 h91 h93
  have hw76 := hw 76 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw77 := hw 77 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwMarks : NumericMarksAt w (w 76) (canonicalNumericMarks F) := by
    rw [hw76]
    intro i hi
    have hb : 95 < t 76 := by rwa [ht76]
    exact (htMarks i hi).frame fun j hj => hw _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hwS := program_eval_storeValuesLe t defaultFaceUpper (by omega) htS hdefault.2 defaultFaceUpper_scanFree
  have hwBase : 95 < w 76 := hw76.symm ▸ htMarkBase
  have hwSpan : w 76+3*(canonicalNumericMarks F).length ≤ B := hw76.symm ▸ htMarkSpan
  have hm := scanMarkedIntervals_correct_bounded B w (canonicalNumericMarks F) hwS
    hwBase (hw77.trans (ht77.trans hmCount)) hwSpan hwMarks
  have hv (r : ℕ) (h58 : r ≠ 58) (h72 : r ≠ 72) (h73 : r ≠ 73) (h79 : r ≠ 79)
      (h82 : r ≠ 82) (h91 : r ≠ 91) (h93 : r ≠ 93) : v r = t r := by
    have he : v = scanMarkedIntervals.eval w := by simp only [v,w,resolveFaceBounds,eval_seq]
    rw [he]
    exact (hm.1.2.2 r h72 h73 h79).trans (hw r h58 h73 h82 h91 h93)
  have h95 : v 95 = s 95 := (hv _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans (ht _ (by decide))
  have h88 : v 88 = s 88 := (hv _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans (ht _ (by decide))
  have hp := (hv 69 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans h.1.1
  have hpar := (hv 70 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans h.1.2.1
  have hvOut : 95 < v 95 := h95.symm ▸ hOut
  have hvSpan : v 95+4*v 88+4 ≤ B := h95.symm ▸ h88.symm ▸ hOutSpan
  have hOut := storeFaceRow_correct_bounded B v (canonicalFaceRow F f) hvOut hvSpan
    hp hpar hresolve.1.1 hresolve.1.2
  have hD := hOut.1
  rw [h95,h88] at hD
  simp only [visitCanonicalFace,eval_seq,programBoundedIn_seq_iff]
  refine ⟨hD,?_,h.2,hresolve.2,hOut.2.2⟩
  intro r hr hr'
  rcases hr with ⟨h58,h69,h70,h72,h73,h79,h82,h91,h93⟩
  exact (hOut.2.1 r (by rwa [h95,h88])).trans ((hv r h58 h72 h73 h79 h82 h91 h93).trans
    (ht r ⟨h58,h69,h70,h72,h73,h79,h82,h91,h93⟩))

end ExplicitDivision.TheoremOne
