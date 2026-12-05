module

public import Mathlib
public import ExplicitDivision.ExpandTablePair
public import ExplicitDivision.ClearHistogram
public import ExplicitDivision.BuildTargetDescriptors

/-! Allocate the histogram contents by writing zeros, compute multiplicities,
expand both successor tables and publish the exact encoded instance. The
input to this stage is a signed numerical plan in machine memory. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

def gridPlanToBits : Program :=
  .seq clearHistogram (.seq buildTargetDescriptors expandAndPublish)

theorem gridPlanToBits_scanFree : ScanFree gridPlanToBits :=
  ⟨clearHistogram_scanFree, buildTargetDescriptors_scanFree, expandAndPublish_scanFree⟩

set_option maxHeartbeats 600000 in
theorem gridPlanToBits_correct_bounded (P : NumericalPlan)
    (hNonnegative : ∀ d, 0 ≤ P.coefficient d)
    (B M : ℕ) (s : Store) (p : Instance)
    (ha : p.A = writeCycles P.divisor) (hb : p.B = writeCycles P.targetCycles)
    (hs : StoreValuesLe B s)
    (hsrc : 63 < s 60) (hdiv : 63 < s 61) (hdivDesc : 63 < s 45)
    (hsep : s 60+3*P.signedTerms.length ≤ s 41)
    (hdiv' : s 61+P.divisor.length ≤ s 41)
    (hdivDesc' : s 45+2*P.divisor.length ≤ s 41)
    (hdata : TermData s (s 60) (P.signedTerms.map SignedCycleTerm.ofInteger))
    (hread : DivisorData s (s 61) P.divisor)
    (hreadDesc : DescriptorData s (s 45) (P.divisor.map fun a => (a,1)))
    (hlen : s 63 = P.signedTerms.length) (haLen : s 59 = P.divisor.length)
    (hcLen : s 46 = P.divisor.length)
    (hf : ∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger, TermFit B a P.periodLimit M x)
    (hbudget : P.divisor.length*(P.signedTerms.length*M) ≤ B)
    (hhist : s 41+2*P.periodLimit ≤ s 53)
    (hout : s 53+2*P.periodLimit ≤ s 47)
    (hcount : s 54 = P.periodLimit)
    (hsepOut : s 47+(tableWords p).length ≤ s 26)
    (hwidth : ∀ d ∈ tableWords p, d.size ≤ s 34)
    (hscratch : s 26+s 34 ≤ s 27)
    (hpublish : outputBase+p.encode.length ≤ s 27)
    (hcap : s 27+p.encode.length+1 ≤ B) :
    let t := gridPlanToBits.eval s
    t 0 = outputBase ∧ t 1 = p.encode.length ∧ BitsFrom t outputBase p.encode ∧
      ProgramBoundedIn B s gridPlanToBits := by
  have hB : 1 ≤ B := le_trans (by omega : 1 ≤ s 60) (hs 60)
  have h41 : 63 < s 41 := by omega
  let t := clearHistogram.eval s
  obtain ⟨htZero,htFrame,htBound⟩ := clearHistogram_correct_bounded B s hs h41
    (by rw [hcount]; exact hhist.trans (hs 53))
  have htS := program_eval_storeValuesLe s clearHistogram hB hs htBound clearHistogram_scanFree
  have HT (r : ℕ) (hr : r ≠ 56) (hr' : r < s 41 ∨ s 41+2*P.periodLimit ≤ r) :
      t r = s r := htFrame r hr (by simpa only [hcount] using hr')
  have H (r : ℕ) (hr : r ≤ 63) (hr' : r ≠ 56) : t r = s r := HT _ hr' (Or.inl (by omega))
  have ht47 : t 47 = s 47 := H _ (by decide) (by decide)
  have ht41 : t 41 = s 41 := H _ (by decide) (by decide)
  have ht53 : t 53 = s 53 := H _ (by decide) (by decide)
  have ht60 : t 60 = s 60 := H _ (by decide) (by decide)
  have ht61 : t 61 = s 61 := H _ (by decide) (by decide)
  let ts := P.signedTerms.map SignedCycleTerm.ofInteger
  have htTerms : TermData t (t 60) ts := by
    intro i hi
    have hi' : i < P.signedTerms.length := by simpa [ts] using hi
    rw [ht60, HT _ (by omega) (Or.inl (by omega)),
      HT _ (by omega) (Or.inl (by omega)), HT _ (by omega) (Or.inl (by omega))]
    exact hdata i hi
  have htDiv : DivisorData t (t 61) P.divisor := by
    intro i hi
    rw [ht61, HT _ (by omega) (Or.inl (by omega))]
    exact hread i hi
  let u := buildTargetDescriptors.eval t
  let as := P.divisor.map fun a => (a,1)
  let bs := histogramDescriptors (fun d => (P.coefficient d).toNat) P.periodLimit
  have hout' : t 53+2*P.periodLimit ≤ B := by rw [ht53]; exact hout.trans (hs 47)
  obtain ⟨⟨hu53,hu54,huD,huF⟩,huBound⟩ :=
    buildTargetDescriptors_correct_bounded P hNonnegative B M t htS (by omega) (by omega)
      (by rw [ht60,ht41]; exact hsep) (by rw [ht61,ht41]; exact hdiv')
      htTerms htDiv ((H _ (by decide) (by decide)).trans hlen)
      ((H _ (by decide) (by decide)).trans haLen) hf hbudget
      (by intro d e hd he; rw [ht41]; exact htZero _ _ (by rwa [hcount]) he)
      (by rwa [ht41,ht53]) hout' ((H _ (by decide) (by decide)).trans hcount)
  have huS := program_eval_storeValuesLe t buildTargetDescriptors hB htS huBound
    buildTargetDescriptors_scanFree
  have hu (r : ℕ) (hRun : DivisorRun r) (hr : r ≠ 56) (hr' : r < s 41) : u r = s r :=
    (huF r hRun hr (Or.inl (by omega)) (Or.inl (by omega))).trans (HT _ hr (Or.inl hr'))
  have hu45 : u 45 = s 45 := hu _ (by decide) (by decide) (by omega)
  have hu46 : u 46 = P.divisor.length := (hu _ (by decide) (by decide) (by omega)).trans hcLen
  have hu47 : u 47 = s 47 := hu _ (by decide) (by decide) (by omega)
  have hu53' : u 53 = s 53 := hu53.trans ht53
  have hasLen : as.length = P.divisor.length := List.length_map _
  have hbsLen : bs.length = P.periodLimit := by simp [bs,histogramDescriptors]
  have huAs : DescriptorData u (u 45) as := by
    intro i hi
    have hi' : i < 2*P.divisor.length := by simpa only [descriptorWords_length, hasLen] using hi
    rw [hu45, hu _ ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
      by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩ (by omega) (by omega)]
    exact hreadDesc i hi
  have huBs : DescriptorData u (u 53) bs := by
    change u 53 = t 53 at hu53
    rw [hu53]
    exact huD
  have hA : expandedLengths as = P.divisor := by
    simp [as, expandedLengths, List.flatMap_map]
  have hT : expandedLengths bs = P.targetCycles := expandedLengths_histogramDescriptors _ _
  have hEnd := expandAndPublish_correct_bounded B u as bs p huS (by omega) (by omega)
    (by rw [hasLen, hu45, hu47]; omega) (by rwa [hu53',hu47,hbsLen]) (hu46.trans hasLen.symm)
    (hu54.trans hbsLen.symm) huAs huBs
    (by rw [hA]; exact ha) (by rw [hT]; exact hb)
    (by rw [hu47, hu 26 (by decide) (by decide) (by omega)]; exact hsepOut)
    (by rw [hu 34 (by decide) (by decide) (by omega)]; exact hwidth)
    (by rw [hu 26 (by decide) (by decide) (by omega), hu 34 (by decide) (by decide) (by omega),
        hu 27 (by decide) (by decide) (by omega)]; exact hscratch)
    (by rw [hu 27 (by decide) (by decide) (by omega)]; exact hpublish)
    (by rw [hu 27 (by decide) (by decide) (by omega)]; exact hcap)
  simp only [gridPlanToBits, eval_seq, programBoundedIn_seq_iff]
  exact ⟨hEnd.1, hEnd.2.1, hEnd.2.2.1, htBound, huBound, hEnd.2.2.2⟩

theorem gridPlanToBits_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s gridPlanToBits →
      gridPlanToBits.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ gridPlanToBits_scanFree

end ExplicitDivision.TheoremOne
