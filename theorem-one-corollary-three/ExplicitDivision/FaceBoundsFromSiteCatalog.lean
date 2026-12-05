module

public import Mathlib
public import ExplicitDivision.SiteCatalog
public import ExplicitDivision.ResolveFaceBounds
public import ExplicitDivision.FaceHeaderSpec

/-! A single site arena suffices for every face. The prime factors are
read on demand from the original palette, so weights are never tabulated. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33 Compiler

theorem FaceBoundsFromSiteCatalog_private_record_digits {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n))
    (v : Node (alphabetSize n) (digitCount n)) :
    ((faceWeightRecords (primeTable (alphabetSize n) (digitCount n)) f v).map
      fun z => z.2.1-1) = siteCode v := by
  simp [faceWeightRecords,siteCode,List.map_map,Function.comp_def]

theorem FaceBoundsFromSiteCatalog_private_record_face {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n))
    (v : Node (alphabetSize n) (digitCount n)) :
    ((faceWeightRecords (primeTable (alphabetSize n) (digitCount n)) f v).map Prod.fst) = faceCode f := by
  unfold faceWeightRecords faceCode
  rw [List.map_map]
  rfl

theorem FaceBoundsFromSiteCatalog_private_record_width {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n))
    (v : Node (alphabetSize n) (digitCount n)) :
    (faceWeightRecords (primeTable (alphabetSize n) (digitCount n)) f v).length = Dimension (digitCount n) := by
  simp [faceWeightRecords,axisEnumeration,Enumeration.transport,Enumeration.fin]

set_option maxHeartbeats 1300000 in
theorem defaultUpper_from_siteCatalog (B n : ℕ) (s : Store)
    (f : RawFace (alphabetSize n) (digitCount n))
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
    (hB : scale n^99 ≤ B) :
    let t := defaultFaceUpper.eval s
    (t 73 = ((canonicalWeightRows f).map activeWeight).sum ∧
      ∀ r, r ≠ 58 → r ≠ 73 → r ≠ 82 → r ≠ 91 → r ≠ 93 → t r = s r) ∧
    ProgramBoundedIn B s defaultFaceUpper := by
  let u := alphabetSize n
  let g := digitCount n
  let vs := (nodeEnumeration u g).values
  let rows := canonicalWeightRows f
  let p := primeTable u g
  have hrlen : rows.length = vs.length := by simp [rows,canonicalWeightRows,vs,u,g]
  have hrow (i : ℕ) (hi : i < rows.length) :
      rows[i] = (canonicalSiteActive n (vs[i]'(by omega)),faceWeightRecords p f (vs[i]'(by omega))) := by
    simp only [rows,canonicalWeightRows,List.getElem_map,p,vs,u,g]
  have hspan : s 80+rows.length*(s 94+1) ≤ B := by rw [hrlen,← hn]; exact hsSpan
  have hdata : SiteWeightsAt s (s 80) (s 94) rows := by
    intro i hi
    have hdom : i < vs.length := by omega
    let v := vs[i]
    let a := s 80+i*(s 94+1)
    have h := hsData i hdom
    change NatWords s (s 80+i*(6*digitCount n+2)) ((canonicalSiteActive n v).toNat::siteCode v) at h
    have hn : 6*digitCount n+2 = s 94+1 := by rw [hWidth]
    rw [hn] at h
    dsimp only
    rw [hrow i hi]
    refine ⟨?_,by rw [hWidth,FaceBoundsFromSiteCatalog_private_record_width],?_⟩
    · have h0 : s a = (canonicalSiteActive n v).toNat := by simpa [a] using h 0 (by simp)
      simp [v,h0,a,Bool.toNat]
    · rw [FaceBoundsFromSiteCatalog_private_record_digits]
      intro j hj
      have h' := h (j+1) (by simp; omega)
      change s (s 80+i*(s 94+1)+1+j) = (siteCode v)[j]
      rw [show s 80+i*(s 94+1)+1+j = s 80+i*(s 94+1)+(j+1) by omega]
      exact h'
  have hdFace (i : ℕ) (hi : i < rows.length) :
      NatWords s (s 92) (rows[i].2.map Prod.fst) := by
    rw [hrow i hi,FaceBoundsFromSiteCatalog_private_record_face]
    exact hfData
  have hdPos (i : ℕ) (hi : i < rows.length) : ∀ x ∈ rows[i].2, 0 < x.2.1 := by
    rw [hrow i hi]
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    simp
  have hprimes (i : ℕ) (hi : i < rows.length) (j : ℕ) (hj : j < rows[i].2.length) :
      let a := s 83+s 84*j+(rows[i].2[j].2.1-1)
      a ≤ B ∧ s a = rows[i].2[j].2.2 := by
    let v := vs[i]'(by omega)
    have hr : rows[i].2 = faceWeightRecords p f v := congrArg Prod.snd (hrow i hi)
    have hW : rows[i].2.length = Dimension g := hr ▸ FaceBoundsFromSiteCatalog_private_record_width f v
    let j' : Fin (Dimension g) := ⟨j,by omega⟩
    let ax := (axisNumber g).symm j'
    let d := get v ax
    have he : rows[i].2[j] = ((f ax).elim 0 (fun x => x.val+1),d.val+1,primeAt p ax d) := by
      rw [List.getElem_of_eq hr]
      simp [faceWeightRecords,axisEnumeration,Enumeration.transport,Enumeration.fin,ax,j',d,g]
    have hb : (axisPrimeBlock u g j').length = arity u ax := by simp [axisPrimeBlock,ax]
    have hidx : d.val < (axisPrimeBlock u g j').length := by rw [hb]; exact d.isLt
    have hval : (axisPrimeBlock u g j')[d.val] = primeAt p ax d := by
      simp [axisPrimeBlock,p,ax,Fin.eta]
    have h := hpData j' d.val hidx
    change s (s 83+s 84*j+d.val) = _ at h
    have hlim := axisPrimeBlock_window u g j'
    change u*j+(axisPrimeBlock u g j').length ≤ 6*g*u+3 at hlim
    change s 83+6*g*u+3 ≤ B at hpSpan
    have hlt : u*j+d.val < 6*g*u+3 := (Nat.add_lt_add_left hidx (u*j)).trans_le hlim
    dsimp only
    rw [he,Nat.add_sub_cancel]
    exact ⟨by rw [hRadix]; change s 83+u*j+d.val ≤ B; omega,h.trans hval⟩
  have hprod (i : ℕ) (hi : i < rows.length) (j : ℕ) (hj : j < rows[i].2.length) :
      (((rows[i].2.take j).map coordinateWeight).prod)*rows[i].2[j].2.2 ≤ B := by
    let v := vs[i]'(by omega)
    have hr : rows[i].2 = faceWeightRecords p f v := congrArg Prod.snd (hrow i hi)
    have h (xs : List CopySlot) (he : xs = faceWeightRecords p f v) (hj : j < xs.length) :
        ((xs.take j).map coordinateWeight).prod * xs[j].2.2 ≤ scale n^84 := by
      subst xs
      exact standardFaceWeight_machineBound n f v j hj
    exact (h _ hr hj).trans
      ((Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide : 84 ≤ 99)).trans hB)
  exact defaultFaceUpper_correct_bounded B s rows hS hsite hface hpal
    (hn.trans hrlen.symm) hWidthB hspan hfSpan hdata hdFace hdPos hprimes hprod
    (fun i hi => (canonicalWeightRows_reserve f i hi).trans hB)

end ExplicitDivision.TheoremOne
