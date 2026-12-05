module

public import Mathlib
public import ExplicitDivision.FacePlanSpec
public import ExplicitDivision.GridPlanToBits

/-! Compose the face-row stream with histogram accumulation and output.
The interface names precisely the data which the geometry program must
generate. Neither the signed plan nor the successor rows are inputs. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

structure FaceAssemblyInput (B M : ℕ) (s : Store) (P : NumericalPlan)
    (xs : List FaceRow) (p : Instance) : Prop where
  values : StoreValuesLe B s
  nonnegative : ∀ d, 0 ≤ P.coefficient d
  tableA : p.A = writeCycles P.divisor
  tableB : p.B = writeCycles P.targetCycles
  facesBase : planScratchEnd < s 92
  facesCount : s 94 = xs.length
  faces : FaceRowData s (s 92) xs
  faceValues : ∀ x ∈ xs, 2*x.period ≤ B ∧ 2*x.lower ≤ B ∧ 2*x.upper ≤ B
  faceTerms : termsOfFaceRows xs = P.signedTerms.map SignedCycleTerm.ofInteger
  termsBase : s 92+4*xs.length ≤ s 60
  histogramBase : s 60+6*xs.length ≤ s 41
  divisorBase : planScratchEnd < s 61
  divisorEnd : s 61+P.divisor.length ≤ s 60
  descriptorBase : planScratchEnd < s 45
  descriptorEnd : s 45+2*P.divisor.length ≤ s 60
  divisor : DivisorData s (s 61) P.divisor
  descriptors : DescriptorData s (s 45) (P.divisor.map fun a => (a,1))
  divisorCount : s 59 = P.divisor.length
  descriptorCount : s 46 = P.divisor.length
  termFit : ∀ a ∈ P.divisor, 0 < a ∧
    ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger, TermFit B a P.periodLimit M x
  contributionBound : P.divisor.length*(P.signedTerms.length*M) ≤ B
  histogramEnd : s 41+2*P.periodLimit ≤ s 53
  targetEnd : s 53+2*P.periodLimit ≤ s 47
  periodLimit : s 54 = P.periodLimit
  tableEnd : s 47+(tableWords p).length ≤ s 26
  wordWidth : ∀ d ∈ tableWords p, d.size ≤ s 34
  encodingScratch : s 26+s 34 ≤ s 27
  publishSeparation : outputBase+p.encode.length ≤ s 27
  outputEnd : s 27+p.encode.length+1 ≤ B

def faceRowsToBits : Program := .seq emitAllFaceTerms gridPlanToBits

theorem faceRowsToBits_scanFree : ScanFree faceRowsToBits :=
  ⟨emitAllFaceTerms_scanFree,gridPlanToBits_scanFree⟩

theorem faceRowsToBits_correct_bounded (B M : ℕ) (s : Store) (P : NumericalPlan)
    (xs : List FaceRow) (p : Instance) (h : FaceAssemblyInput B M s P xs p) :
    let t := faceRowsToBits.eval s
    t 0 = outputBase ∧ t 1 = p.encode.length ∧ BitsFrom t outputBase p.encode ∧
      ProgramBoundedIn B s faceRowsToBits := by
  let t := emitAllFaceTerms.eval s
  have hBase := h.facesBase
  have ha : 95 < s 60 := by
    have := h.termsBase
    change 95 < s 92 at hBase
    omega
  have hb : 1 ≤ B := le_trans (by omega : 1 ≤ s 60) (h.values 60)
  have hhi := h.histogramBase
  obtain ⟨⟨ht63,htTerms,htFrame⟩,htBounds⟩ := emitAllFaceTerms_correct_bounded B s xs h.values
    h.facesBase h.facesCount h.faces h.termsBase (hhi.trans (h.values 41)) h.faceValues
  have htS := program_eval_storeValuesLe s emitAllFaceTerms hb h.values htBounds emitAllFaceTerms_scanFree
  have hc : P.signedTerms.length = 2*xs.length := by
    have he := congrArg List.length h.faceTerms
    simpa [termsOfFaceRows,Nat.two_mul] using he.symm
  have hf (r : ℕ) (hr : FaceRowKeeps r) (h1 : r ≠ 71) (h2 : r ≠ 93) (h3 : r ≠ 63) (ha : r < s 60) :
      t r = s r := htFrame r hr h1 h2 h3 (Or.inl ha)
  have h0 (r : ℕ) (hr : r ≤ 95) (h1 : FaceRowKeeps r) (h2 : r ≠ 71) (h3 : r ≠ 93) (h4 : r ≠ 63) :
      t r = s r := hf r h1 h2 h3 h4 (by omega)
  have h61 : t 61 = s 61 := h0 61 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h45 : t 45 = s 45 := h0 45 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h60 : t 60 = s 60 := h0 60 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h41 : t 41 = s 41 := h0 41 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h53 : t 53 = s 53 := h0 53 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h47 : t 47 = s 47 := h0 47 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 : t 26 = s 26 := h0 26 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 : t 27 = s 27 := h0 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : t 34 = s 34 := h0 34 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd r (hr1 : 95 < r) (hr2 : r < s 60) : t r = s r :=
    hf r ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) hr2
  have htDiv : DivisorData t (t 61) P.divisor := by
    intro i hi
    have h' := h.divisorEnd
    have hh : 95 < s 61 := h.divisorBase
    rw [h61,hd _ (by omega) (by omega)]
    exact h.divisor i hi
  have htDesc : DescriptorData t (t 45) (P.divisor.map fun a => (a,1)) := by
    intro i hi
    have hi' : i < 2*P.divisor.length := by
      simpa only [descriptorWords_length,List.length_map] using hi
    have h' := h.descriptorEnd
    have hh : 95 < s 45 := h.descriptorBase
    rw [h45,hd _ (by omega) (by omega)]
    exact h.descriptors i hi
  have htD : TermData t (t 60) (P.signedTerms.map SignedCycleTerm.ofInteger) := by
    rw [h60,← h.faceTerms]
    exact htTerms
  have hl : t 63 = P.signedTerms.length := by
    change t 63 = (termsOfFaceRows xs).length at ht63
    rwa [h.faceTerms,List.length_map] at ht63
  have hw := gridPlanToBits_correct_bounded P h.nonnegative B M t p h.tableA h.tableB htS
    (by omega) (by rw [h61]; exact lt_trans (by decide) h.divisorBase)
    (by rw [h45]; exact lt_trans (by decide) h.descriptorBase)
    (by rw [h60,h41,hc]; omega)
    (by rw [h61,h41]; have := h.divisorEnd; omega)
    (by rw [h45,h41]; have := h.descriptorEnd; omega) htD htDiv htDesc hl
    ((h0 59 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.divisorCount)
    ((h0 46 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.descriptorCount)
    h.termFit h.contributionBound (by rw [h41,h53]; exact h.histogramEnd)
    (by rw [h53,h47]; exact h.targetEnd)
    ((h0 54 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.periodLimit)
    (by rw [h47,h26]; exact h.tableEnd) (by rw [h34]; exact h.wordWidth)
    (by rw [h26,h34,h27]; exact h.encodingScratch)
    (by rw [h27]; exact h.publishSeparation) (by rw [h27]; exact h.outputEnd)
  simp only [faceRowsToBits,eval_seq,programBoundedIn_seq_iff]
  exact ⟨hw.1,hw.2.1,hw.2.2.1,htBounds,hw.2.2.2⟩

theorem faceRowsToBits_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s faceRowsToBits →
      faceRowsToBits.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ faceRowsToBits_scanFree

end ExplicitDivision.TheoremOne
