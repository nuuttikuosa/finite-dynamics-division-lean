module

public import Mathlib
public import ExplicitDivision.VisitCanonicalFace
public import ExplicitDivision.CatalogDigits
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Enumerate the faces in numeric rank order without preparing a list of
decoded faces in memory. Keep the divisor, palette, site, and mark arenas
below the two digit buffers and the destination row arena. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33 Compiler

def prepareFaceDigits : Program :=
  .seq (.assign 47 (.reg 42)) (.seq (.assign 65 (.reg 92))
    (.seq (.assign 6 (.const 4)) (.seq (.assign 55 (.add (.reg 84) (.const 1)))
      (.seq (.assign 7 (.reg 88)) (.assign 78 (.reg 88))))))

def buildFaceRecord : Program :=
  .seq prepareFaceDigits (.seq decodeCatalogRow visitCanonicalFace)

def buildFaceCatalog : Program := forCnt 88 48 buildFaceRecord

theorem buildFaceCatalog_scanFree : ScanFree buildFaceCatalog :=
  ScanFree_forCnt ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,
    decodeCatalogRow_scanFree,visitCanonicalFace_scanFree⟩

abbrev PrepareFaceKeeps (r : ℕ) : Prop :=
  r ≠ 47 ∧ r ≠ 65 ∧ r ≠ 6 ∧ r ≠ 55 ∧ r ≠ 7 ∧ r ≠ 78

abbrev BuildFaceRecordKeeps (r : ℕ) : Prop :=
  PrepareFaceKeeps r ∧ StoreDigitRun r ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 68 ∧ VisitFaceKeeps r

theorem FaceCatalog_private_prepareFaceDigits_frame (s : Store) (r : ℕ) (h : PrepareFaceKeeps r) :
    prepareFaceDigits.eval s r = s r := by
  rcases h with ⟨h47,h65,h6,h55,h7,h78⟩
  simp [prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff,h47,h65,h6,h55,h7,h78]

theorem FaceCatalog_private_face_count {n : ℕ} (F : List (Triple n)) :
    (canonicalFaceRows F).length = (axisRadices (alphabetSize n) (digitCount n) 1).prod := by
  have h := congrArg List.length (canonicallyDecodedFaces (alphabetSize n) (digitCount n) (by omega))
  simpa [canonicalFaceRows] using h.symm

theorem FaceCatalog_private_face_rank_and_digits (u g i : ℕ)
    (hi : i < (rawFaceEnumeration u g).values.length) :
    let f := (rawFaceEnumeration u g).values[i]
    numericFaceKey f = i ∧ decodeOrdinal (u+1) 4 (6*g) i = faceCode f := by
  let fs := (rawFaceEnumeration u g).values
  have E := rawFaceEnumeration_numericRank u g
  have hLen : fs.length = (axisRadices u g 1).prod := by
    simpa [fs] using (congrArg List.length E)
  have hD := canonicallyDecodedFaces u g (by omega)
  have hHi : i < (List.range (axisRadices u g 1).prod).length := by simpa [← hLen] using hi
  constructor
  · have H := congrArg (fun (xs : List ℕ) => xs[i]?) E
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hHi,
      Option.map_some,Option.some.injEq,Function.comp_apply,List.getElem_range,numericFaceKey] using H
  · have H := congrArg (fun (xs : List (List ℕ)) => xs[i]?) hD
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hHi,
      Option.map_some,Option.some.injEq,List.getElem_range] using H

set_option maxHeartbeats 950000 in
theorem buildFaceRecord_correct_bounded {n : ℕ} (F : List (Triple n))
    (B : ℕ) (s : Store) (hS : StoreValuesLe B s)
    (hWidth : s 94 = Dimension (digitCount n)) (hAxes : s 49 = 6*digitCount n)
    (hRadix : s 84 = alphabetSize n)
    (hScratch : 95 < s 42) (hCode : s 42+s 94 ≤ s 92) (hOut : s 92+s 94 ≤ s 95)
    (hDone : s 95+4*s 88+4 ≤ B)
    (hSite : 95 < s 80) (hSiteSpan : s 80+s 81*(s 94+1) ≤ s 42)
    (hSiteCount : s 81 = (nodeEnumeration (alphabetSize n) (digitCount n)).values.length)
    (hSites : SiteCatalogAt n s (s 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values)
    (hPal : 95 < s 83) (hPalSpan : s 83+6*digitCount n*alphabetSize n+3 ≤ s 42)
    (hPalette : ∀ j : Fin (Dimension (digitCount n)),
      NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j))
    (hMarks : 95 < s 76) (hMarkCount : s 77 = (canonicalNumericMarks F).length)
    (hMarkSpan : s 76+3*(canonicalNumericMarks F).length ≤ s 42)
    (hMarkData : NumericMarksAt s (s 76) (canonicalNumericMarks F))
    (hBudget : scale n^99 ≤ B)
    (hi : s 88 < (canonicalFaceRows F).length) :
    let t := buildFaceRecord.eval s
    NatWords t (s 95+4*s 88) ((canonicalFaceRows F)[s 88]).words ∧
      (∀ r, BuildFaceRecordKeeps r → (r < s 42 ∨ s 42+s 94 ≤ r) →
        (r < s 92 ∨ s 92+s 94 ≤ r) → (r < s 95+4*s 88 ∨ s 95+4*s 88+4 ≤ r) → t r = s r) ∧
      ProgramBoundedIn B s buildFaceRecord := by
  let u := alphabetSize n
  let g := digitCount n
  let fs := (rawFaceEnumeration u g).values
  let i := s 88
  have hi' : i < fs.length := by simpa [i,fs,u,g,canonicalFaceRows] using hi
  let f := fs[i]
  let t := prepareFaceDigits.eval s
  let w := decodeCatalogRow.eval t
  have hB : 95 ≤ B := by omega
  have h42B := hS 42
  have hB84 : s 84+1 ≤ B := by
    have hl := digitCount_spec n
    change s 83+6*g*u+3 ≤ s 42 at hPalSpan
    have hm : u ≤ 6*g*u := by
      have hg : 1 ≤ g := by simpa [g] using hl.1
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right u (show 1 ≤ 6*g by omega)
    rw [hRadix]
    change u+1 ≤ B
    omega
  have htB : ProgramBoundedIn B s prepareFaceDigits := by
    bounded_simp [prepareFaceDigits]
    omega
  have htS := program_eval_storeValuesLe s prepareFaceDigits (by omega) hS htB (by
    exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩)
  have h47 : t 47 = s 42 := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h65 : t 65 = s 92 := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h6 : t 6 = 4 := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have h55 : t 55 = u+1 := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff,hRadix,u]
  have h7 : t 7 = i := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff,i]
  have h78 : t 78 = i := by simp [t,prepareFaceDigits,eval_seq,eval_assign,Expr.eval,writeReg_diff,i]
  have h49 : t 49 = 6*g := (FaceCatalog_private_prepareFaceDigits_frame s _ (by decide)).trans hAxes
  have hdim : t 49+1 = s 94 := by rw [h49,hWidth]
  have htBase : 95 < t 47 := h47.symm ▸ hScratch
  have htDest : 95 < t 65 := h65.symm ▸ (show 95 < s 92 by omega)
  have htSep : t 47+t 49+1 ≤ t 65 := by rw [h47,h65]; omega
  have htCap : max (t 47) (t 65)+t 49+1 ≤ B := by
    rw [h47,h65,max_eq_right (by omega)]
    omega
  have htPlane : 0 < t 6 := h6.symm ▸ (by decide : 0 < 4)
  have htRadix : 0 < t 55 := h55.symm ▸ Nat.succ_pos _
  have hD := decodeCatalogRow_correct_bounded B t htS htBase htDest (Or.inl htSep) htCap htPlane htRadix
  have hdec : decodeOrdinal (t 55) (t 6) (t 49) (t 7) = faceCode f := by
    rw [h55,h6,h49,h7]
    exact (FaceCatalog_private_face_rank_and_digits u g i hi').2
  have hF := hD.1.1
  rw [h65,hdec] at hF
  have decodeFrame (r : ℕ) (hs : StoreDigitRun r) (h6 : r ≠ 6) (h66 : r ≠ 66)
      (h67 : r ≠ 67) (h68 : r ≠ 68) (ha : r < s 42 ∨ s 42+s 94 ≤ r)
      (hb : r < s 92 ∨ s 92+s 94 ≤ r) : w r = t r :=
    hD.1.2 r hs h6 h66 h67 h68 (by rw [h47]; omega) (by rw [h65]; omega)
  have wFrame (r : ℕ) (h : BuildFaceRecordKeeps r) (ha : r < s 42 ∨ s 42+s 94 ≤ r)
      (hb : r < s 92 ∨ s 92+s 94 ≤ r) : w r = s r :=
    (decodeFrame r h.2.1 h.1.2.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 ha hb).trans
      (FaceCatalog_private_prepareFaceDigits_frame s r h.1)
  have low (r : ℕ) (hr : r ≤ 95) (hk : BuildFaceRecordKeeps r) : w r = s r :=
    wFrame r hk (Or.inl (by omega)) (Or.inl (by omega))
  have below (r : ℕ) (hr : 95 < r) (haddr : r < s 42) : w r = s r := by
    apply wFrame r _ (Or.inl haddr) (Or.inl (by omega))
    unfold BuildFaceRecordKeeps PrepareFaceKeeps VisitFaceKeeps StoreDigitRun
    omega
  have w80 := low 80 (by decide) (by decide)
  have w81 := low 81 (by decide) (by decide)
  have w83 := low 83 (by decide) (by decide)
  have w84 := low 84 (by decide) (by decide)
  have w92 := low 92 (by decide) (by decide)
  have w94 := low 94 (by decide) (by decide)
  have w76 := low 76 (by decide) (by decide)
  have w77 := low 77 (by decide) (by decide)
  have w95 := low 95 (by decide) (by decide)
  have w88 := low 88 (by decide) (by decide)
  have w78 : w 78 = numericFaceKey f :=
    (decodeFrame 78 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by omega)) (Or.inl (by omega))).trans (h78.trans (FaceCatalog_private_face_rank_and_digits u g i hi').1.symm)
  have hwSites : SiteCatalogAt n w (w 80) (nodeEnumeration u g).values := by
    rw [w80]
    intro j hj
    apply (hSites j hj).frame
    intro k hk
    have hdim : 6*g+2 = s 94+1 := by rw [hWidth]
    have hk' : k < s 94+1 := by simpa [siteCode,hWidth,Dimension,axisEnumeration,Enumeration.transport,Enumeration.fin] using hk
    rw [hdim]
    apply below _ (by omega)
    have h := Nat.mul_le_mul_right (s 94+1) (show j+1 ≤ s 81 by rw [hSiteCount]; exact Nat.succ_le_of_lt hj)
    rw [Nat.add_mul,one_mul] at h
    omega
  have hwPalette : ∀ j : Fin (Dimension g), NatWords w (w 83+w 84*j.val) (axisPrimeBlock u g j) := by
    intro j
    rw [w83,w84]
    apply (hPalette j).frame
    intro k hk
    have h := axisPrimeBlock_window u g j
    rw [hRadix]
    change u*j.val+(axisPrimeBlock u g j).length ≤ 6*g*u+3 at h
    change s 83+6*g*u+3 ≤ s 42 at hPalSpan
    have hIdx := (Nat.add_lt_add_left hk (u*j.val)).trans_le h
    change w (s 83+u*j.val+k) = s (s 83+u*j.val+k)
    have hEnd : s 83+u*j.val+k < s 42 := by omega
    exact below _ (by omega) hEnd
  have hwMarks : NumericMarksAt w (w 76) (canonicalNumericMarks F) := by
    rw [w76]
    intro j hj
    apply (hMarkData j hj).frame
    intro k hk
    have hk' : k < 3 := by simpa [NumericMark.words] using hk
    exact below _ (by omega) (by omega)
  have hwS := program_eval_storeValuesLe t decodeCatalogRow (by omega) htS hD.2 decodeCatalogRow_scanFree
  have weS : 95 < w 80 := w80.symm ▸ hSite
  have weF : 95 < w 92 := w92.symm ▸ (show 95 < s 92 by omega)
  have weP : 95 < w 83 := w83.symm ▸ hPal
  have weD : w 94+1 ≤ B := w94.symm ▸ (show s 94+1 ≤ B by omega)
  have wsSpan : w 80+w 81*(w 94+1) ≤ B := by rw [w80,w81,w94]; omega
  have wfSpan : w 92+w 94 ≤ B := w92.symm ▸ w94.symm ▸ (show s 92+s 94 ≤ B by omega)
  have wpSpan : w 83+6*digitCount n*alphabetSize n+3 ≤ B := w83.symm ▸
    hPalSpan.trans h42B
  have weM : 95 < w 76 := w76.symm ▸ hMarks
  have wmSpan : w 76+3*(canonicalNumericMarks F).length ≤ B := w76.symm ▸
    hMarkSpan.trans h42B
  have weO : 95 < w 95 := w95.symm ▸ (show 95 < s 95 by omega)
  have woSpan : w 95+4*w 88+4 ≤ B := w95.symm ▸ w88.symm ▸ hDone
  have hWData : NatWords w (w 92) (faceCode f) := w92.symm ▸ hF
  have hV := visitCanonicalFace_correct_bounded F f B w hwS weS weF weP
    (w94.trans hWidth) (w84.trans hRadix) weD (w81.trans hSiteCount)
    wsSpan wfSpan wpSpan hwSites hWData hwPalette hBudget weM (w77.trans hMarkCount)
    wmSpan hwMarks w78 weO woSpan
  have hRow := hV.1
  rw [w95,w88] at hRow
  have hEq : (canonicalFaceRows F)[s 88] = canonicalFaceRow F f := by
    simp [canonicalFaceRows,f,fs,i,u,g]
  simp only [buildFaceRecord,eval_seq,programBoundedIn_seq_iff]
  refine ⟨hEq.symm ▸ hRow,?_,htB,hD.2,hV.2.2⟩
  intro r hr ha hb hout
  exact (hV.2.1 r hr.2.2.2.2.2 (by rwa [w95,w88])).trans (wFrame r hr ha hb)

abbrev FaceCatalogKeeps (r : ℕ) : Prop := BuildFaceRecordKeeps r ∧ r ≠ 88

set_option maxHeartbeats 1400000 in
theorem buildFaceCatalog_correct_bounded {n : ℕ} (F : List (Triple n))
    (B : ℕ) (s : Store) (hS : StoreValuesLe B s)
    (hWidth : s 94 = Dimension (digitCount n)) (hAxes : s 49 = 6*digitCount n)
    (hRadix : s 84 = alphabetSize n)
    (hScratch : 95 < s 42) (hCode : s 42+s 94 ≤ s 92) (hOut : s 92+s 94 ≤ s 95)
    (hCount : s 48 = (axisRadices (alphabetSize n) (digitCount n) 1).prod)
    (hDone : s 95+4*s 48 ≤ B)
    (hSite : 95 < s 80) (hSiteSpan : s 80+s 81*(s 94+1) ≤ s 42)
    (hSiteCount : s 81 = (nodeEnumeration (alphabetSize n) (digitCount n)).values.length)
    (hSites : SiteCatalogAt n s (s 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values)
    (hPal : 95 < s 83) (hPalSpan : s 83+6*digitCount n*alphabetSize n+3 ≤ s 42)
    (hPalette : ∀ j : Fin (Dimension (digitCount n)),
      NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j))
    (hMarks : 95 < s 76) (hMarkCount : s 77 = (canonicalNumericMarks F).length)
    (hMarkSpan : s 76+3*(canonicalNumericMarks F).length ≤ s 42)
    (hMarkData : NumericMarksAt s (s 76) (canonicalNumericMarks F))
    (hBudget : scale n^99 ≤ B) :
    let t := buildFaceCatalog.eval s
    FaceRowData t (s 95) (canonicalFaceRows F) ∧
      (∀ r, FaceCatalogKeeps r → (r < s 42 ∨ s 42+s 94 ≤ r) →
        (r < s 92 ∨ s 92+s 94 ≤ r) → (r < s 95 ∨ s 95+4*s 48 ≤ r) → t r = s r) ∧
      ProgramBoundedIn B s buildFaceCatalog := by
  let rows := canonicalFaceRows F
  let k := rows.length
  have hK : s 48 = k := hCount.trans (FaceCatalog_private_face_count F).symm
  have hB : 95 ≤ B := by omega
  let Q (t : Store) :=
    ∀ r, FaceCatalogKeeps r → (r < s 42 ∨ s 42+s 94 ≤ r) →
      (r < s 92 ∨ s 92+s 94 ≤ r) → (r < s 95 ∨ s 95+4*s 48 ≤ r) → t r = s r
  let P (i : ℕ) (t : Store) :=
    ∀ j (hj : j < k), j < i → NatWords t (s 95+4*j) rows[j].words
  have low (t : Store) (ht : Q t) (r : ℕ) (hr : r ≤ 95) (hk : FaceCatalogKeeps r) : t r = s r :=
    ht r hk (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have below (t : Store) (ht : Q t) (r : ℕ) (hr : 95 < r) (ha : r < s 42) : t r = s r := by
    refine ht r ?_ (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
    unfold FaceCatalogKeeps BuildFaceRecordKeeps PrepareFaceKeeps VisitFaceKeeps StoreDigitRun
    omega
  have step (i : ℕ) (hi : i < k) (t : Store) (ht88 : t 88 = i) (ht : Q t)
      (hp : P i t) (htS : StoreValuesLe B t) :
      let out := buildFaceRecord.eval t
      Q out ∧ out 88 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t buildFaceRecord := by
    have e94 := low t ht 94 (by decide) (by decide)
    have e49 := low t ht 49 (by decide) (by decide)
    have e84 := low t ht 84 (by decide) (by decide)
    have e42 := low t ht 42 (by decide) (by decide)
    have e92 := low t ht 92 (by decide) (by decide)
    have e95 := low t ht 95 (by decide) (by decide)
    have e80 := low t ht 80 (by decide) (by decide)
    have e81 := low t ht 81 (by decide) (by decide)
    have e83 := low t ht 83 (by decide) (by decide)
    have e76 := low t ht 76 (by decide) (by decide)
    have e77 := low t ht 77 (by decide) (by decide)
    have htSites : SiteCatalogAt n t (t 80) (nodeEnumeration (alphabetSize n) (digitCount n)).values := by
      rw [e80]
      intro j hj
      apply (hSites j hj).frame
      intro d hd
      have hwidth : 6*digitCount n+2 = s 94+1 := by rw [hWidth]
      have hd' : d < s 94+1 := by simpa [siteCode,hWidth,Dimension,axisEnumeration,Enumeration.transport,Enumeration.fin] using hd
      have h := Nat.mul_le_mul_right (s 94+1) (show j+1 ≤ s 81 by rw [hSiteCount]; exact Nat.succ_le_of_lt hj)
      rw [Nat.add_mul,one_mul] at h
      rw [hwidth]
      exact below t ht _ (by omega) (by omega)
    have htPrimes : ∀ j : Fin (Dimension (digitCount n)),
        NatWords t (t 83+t 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j) := by
      intro j
      rw [e83,e84]
      apply (hPalette j).frame
      intro d hd
      have h := axisPrimeBlock_window (alphabetSize n) (digitCount n) j
      rw [hRadix]
      exact below t ht _ (by omega) (by omega)
    have htMarks : NumericMarksAt t (t 76) (canonicalNumericMarks F) := by
      rw [e76]
      intro j hj
      apply (hMarkData j hj).frame
      intro d hd
      have hd' : d < 3 := by simpa [NumericMark.words] using hd
      exact below t ht _ (by omega) (by omega)
    let out := buildFaceRecord.eval t
    have etScratch : 95 < t 42 := e42.symm ▸ hScratch
    have etCode : t 42+t 94 ≤ t 92 := e42.symm ▸ e94.symm ▸ e92.symm ▸ hCode
    have etOut : t 92+t 94 ≤ t 95 := e92.symm ▸ e94.symm ▸ e95.symm ▸ hOut
    have hLim : s 95+4*i+4 ≤ B := by omega
    have etDone : t 95+4*t 88+4 ≤ B := e95.symm ▸ ht88.symm ▸ hLim
    have etSite : 95 < t 80 := e80.symm ▸ hSite
    have etSiteSpan : t 80+t 81*(t 94+1) ≤ t 42 := e80.symm ▸ e81.symm ▸ e94.symm ▸ e42.symm ▸ hSiteSpan
    have etPal : 95 < t 83 := e83.symm ▸ hPal
    have etPalSpan : t 83+6*digitCount n*alphabetSize n+3 ≤ t 42 := e83.symm ▸ e42.symm ▸ hPalSpan
    have etMarks : 95 < t 76 := e76.symm ▸ hMarks
    have etMarkSpan : t 76+3*(canonicalNumericMarks F).length ≤ t 42 := e76.symm ▸ e42.symm ▸ hMarkSpan
    have etBound : t 88 < (canonicalFaceRows F).length := ht88.symm ▸ hi
    have h := buildFaceRecord_correct_bounded F B t htS (e94.trans hWidth) (e49.trans hAxes)
      (e84.trans hRadix) etScratch etCode etOut etDone etSite etSiteSpan (e81.trans hSiteCount)
      htSites etPal etPalSpan htPrimes etMarks (e77.trans hMarkCount) etMarkSpan htMarks hBudget etBound
    have hFrame (r : ℕ) (hr : BuildFaceRecordKeeps r) (ha : r < s 42 ∨ s 42+s 94 ≤ r)
        (hb : r < s 92 ∨ s 92+s 94 ≤ r) (hc : r < s 95+4*i ∨ s 95+4*i+4 ≤ r) : out r = t r :=
      h.2.1 r hr (by rwa [e42,e94]) (by rwa [e92,e94]) (by rwa [e95,ht88])
    refine ⟨?_,?_,?_,h.2.2⟩
    · intro r hr ha hb hc
      exact (hFrame r hr.1 ha hb (by omega)).trans (ht r hr ha hb hc)
    · exact (hFrame 88 (by decide) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))).trans ht88
    · intro j hj hji
      by_cases he : j = i
      · subst j
        simpa only [e95,ht88] using h.1
      · apply (hp j hj (by omega)).frame
        intro d hd
        have hd' : d < 4 := by simpa [FaceRow.words] using hd
        have hR : 95 < s 95+4*j+d := by omega
        apply hFrame _ _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        unfold BuildFaceRecordKeeps PrepareFaceKeeps VisitFaceKeeps StoreDigitRun
        omega
  have hloop : CntStep 88 48 buildFaceRecord k B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,
        decodeCatalogRow_scanFree,visitCanonicalFace_scanFree⟩
    · intro t j ht r hr ha hb hc
      exact (writeReg_diff _ _ _ _ hr.2).trans (ht r hr ha hb hc)
    · intro i t j h j' hj' hji
      exact (h j' hj' hji).frame fun _ _ => writeReg_diff _ _ _ _ (by omega)
    · intro t ht
      exact (low t ht 48 (by decide) (by decide)).trans hK
    · intro i hi t h88 hq hp hV
      have h := step i hi t h88 hq hp hV
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro i hi t h88 hq hp hV
      exact (step i hi t h88 hq hp hV).2.2.2
  have hQ : Q s := fun _ _ _ _ _ => rfl
  have hP : P 0 s := fun j _ h => by omega
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hloop s hQ hP hS
  have h := forCnt_bounded hloop s hQ hP hS
  exact ⟨fun i hi => hp i hi hi,hq,h⟩

end ExplicitDivision.TheoremOne
