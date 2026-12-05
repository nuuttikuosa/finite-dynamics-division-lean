module

public import Mathlib
public import ExplicitDivision.RegularMarks
public import ExplicitDivision.TheoremOneBranch
public import ExplicitDivision.Section33Restrictions

/-! Complete the machine-time reduction from the encoded formula to the
encoded successor tables. The positive-variable branch computes the
entire geometry and backend under the same polynomial bound. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT NPComplete.CookLevin
open Section3 Section33 Compiler

def regularDivisionProgram : Program :=
  .seq markedFormulaProgram (.seq initializeFaceCatalog
    (.seq buildFaceCatalog (.seq handoffFaceRows runFaceBackend)))

theorem regularDivisionProgram_scanFree : ScanFree regularDivisionProgram :=
  ⟨markedFormulaProgram_scanFree,initializeFaceCatalog_scanFree,buildFaceCatalog_scanFree,
     handoffFaceRows_scanFree,runFaceBackend_scanFree⟩

theorem TheoremOneComplete_private_markBudget_le_regularBudget (L : ℕ) :
    markFaceBudget L ≤ regularBackendBudget L := by
  dsimp only [regularBackendBudget]
  omega

theorem TheoremOneComplete_private_regularBudget_ge (L : ℕ) : 256+L ≤ regularBackendBudget L := by
  calc
    _ ≤ regularTriplesBudget L := by unfold regularTriplesBudget; omega
    _ ≤ siteCatalogBudget L := by unfold siteCatalogBudget; omega
    _ ≤ markFaceBudget L := by unfold markFaceBudget; omega
    _ ≤ _ := TheoremOneComplete_private_markBudget_le_regularBudget L

set_option maxHeartbeats 3200000 in
theorem regularDivisionProgram_correct_bounded (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let s := bitInputStore f.encode
    let B := regularBackendBudget f.encode.length
    let t := regularDivisionProgram.eval s
    t 0 = outputBase ∧ t 1 = (compiledInstance f).encode.length ∧
      BitsFrom t outputBase (compiledInstance f).encode ∧
      ProgramBoundedIn B s regularDivisionProgram := by
  let L := f.encode.length
  let R := geometryScale L
  let B := regularBackendBudget L
  let K := markFaceBudget L
  let n := f.val.numVars
  let g := digitCount n
  let u := alphabetSize n
  let F := regularTriples f hn
  let P := compileTriples F
  let N := (canonicalNumericMarks F).length
  let W := Dimension g
  let rows := canonicalFaceRows F
  let s := markedFormulaProgram.eval (bitInputStore f.encode)
  let t := initializeFaceCatalog.eval s
  let w := buildFaceCatalog.eval t
  let v := handoffFaceRows.eval w
  have H := markedFormulaProgram_correct_bounded f hn
  have h : MarkedFormulaAt f hn s := H.1
  have hKB : K ≤ B := TheoremOneComplete_private_markBudget_le_regularBudget L
  have hB : 95 ≤ B := (show 95 ≤ 256+L by omega).trans (TheoremOneComplete_private_regularBudget_ge L)
  have hS0 : StoreValuesLe B (bitInputStore f.encode) := fun r =>
    (storeValuesLe_bitInputStore_length f.encode r).trans (by have := TheoremOneComplete_private_regularBudget_ge L; omega)
  have hsS := program_eval_storeValuesLe _ _ (show 1 ≤ B by omega) hS0 H.2 markedFormulaProgram_scanFree
  have hs74 : s 74 = s 76+3*N := h.markCursor
  have hs75 : s 75 = N := h.markCount
  have hs40 : s 40 = g := h.digits
  have hs84 : s 84 = u := h.alphabet
  have hFaces : rows.length = 4*(u+1)^(6*g) := canonicalFaceRows_card_exact F
  have hRadices : (axisRadices u g 1).prod = 4*(u+1)^(6*g) := by
    simp [axisRadices,Nat.mul_comm]
  have hEnd : s 74+2*W+4*rows.length ≤ K := by
    have H := markFaceMemoryReserve_bits f hn
    have H' : s 76 ≤ siteCatalogBudget L := h.markBaseFit
    change 3*N+2*W+4*rows.length ≤ markFaceMemoryReserve L at H
    rw [hs74]
    unfold K markFaceBudget
    omega
  have hPow : 4*(u+1)^(6*g) ≤ B := by omega
  have hRadix : u+1 ≤ B := by
    have hg : 1 ≤ g := (digitCount_spec n).1
    have ht := Nat.pow_le_pow_right (show 0 < u+1 by omega) (show 1 ≤ 6*g by omega)
    rw [pow_one] at ht
    omega
  have hWidth : W = 6*g+1 := rfl
  have ht := initializeFaceCatalog_correct_bounded B s hB
    (by rw [hs40,← hWidth]; omega) (hs84.symm ▸ hRadix)
    (hs84.symm ▸ hs40.symm ▸ hPow)
  have htf (r : ℕ) (hk : InitFaceKeeps r) : t r = s r := ht.1.2.2.2.2.2.2.2 r hk
  have t77 : t 77 = N := ht.1.1.trans hs75
  have t42 : t 42 = s 74 := ht.1.2.1
  have t49 : t 49 = 6*g := ht.1.2.2.1.trans (congrArg (6*·) hs40)
  have t94 : t 94 = W := by
    have hh := ht.1.2.2.2.1
    rwa [hs40,← hWidth] at hh
  have t92 : t 92 = s 74+W := by
    have hh := ht.1.2.2.2.2.1
    rwa [hs40,← hWidth] at hh
  have t95 : t 95 = s 74+2*W := by
    have hh := ht.1.2.2.2.2.2.1
    rwa [hs40,← hWidth] at hh
  have t48 : t 48 = rows.length := by
    have hh := ht.1.2.2.2.2.2.2.1
    rwa [hs40,hs84,← hFaces] at hh
  have t80 := htf 80 (by decide)
  have t81 := htf 81 (by decide)
  have t83 := htf 83 (by decide)
  have t84 := htf 84 (by decide)
  have t76 := htf 76 (by decide)
  have h76 : 95 < s 76 := h.markBase
  have hSiteEnd : s 80+s 81*(6*g+2) ≤ s 76 := h.siteEnd
  have hPalEnd : s 83+6*g*u+3 ≤ s 76 := h.paletteEnd
  have hSiteBase : 95 < s 80 := h.siteBase
  have hPalBase : 95 < s 83 := h.paletteBase
  have htS := program_eval_storeValuesLe s initializeFaceCatalog (show 1 ≤ B by omega) hsS ht.2 initializeFaceCatalog_scanFree
  have hSites : SiteCatalogAt n t (t 80) (nodeEnumeration u g).values := by
    rw [t80]
    intro i hi
    exact (h.sites i hi).frame fun j hj => htf _ (by unfold InitFaceKeeps; omega)
  have hPal : AxisPaletteAt t u g := by
    intro j
    rw [t83,t84]
    exact (h.palette j).frame fun d hd => htf _ (by unfold InitFaceKeeps; omega)
  have hMarks : NumericMarksAt t (t 76) (canonicalNumericMarks F) := by
    rw [t76]
    intro i hi
    exact (h.marks i hi).frame fun j hj => htf _ (by unfold InitFaceKeeps; omega)
  have hScratch : 95 < t 42 := by rw [t42,hs74]; omega
  have hCode : t 42+t 94 ≤ t 92 := by rw [t42,t94,t92]
  have hOut : t 92+t 94 ≤ t 95 := by rw [t92,t94,t95]; omega
  have hDone : t 95+4*t 48 ≤ B := by rw [t95,t48]; exact hEnd.trans hKB
  have htSE : t 80+t 81*(t 94+1) ≤ t 42 := by
    rw [t80,t81,t94,t42,hWidth]
    change s 80+s 81*(6*g+2) ≤ s 74
    omega
  have htPE : t 83+6*g*u+3 ≤ t 42 := by rw [t83,t42]; omega
  have htME : t 76+3*N ≤ t 42 := by rw [t76,t42,hs74]
  have hScale : scale n^99 ≤ B :=
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) (scale_ge_two n))
      (by decide : 99 ≤ 129)).trans ((markFaceBudget_numeric f).trans hKB)
  have hw := buildFaceCatalog_correct_bounded F B t htS t94 t49 (t84.trans hs84) hScratch hCode hOut
    (t48.trans (hFaces.trans hRadices.symm)) hDone (t80.symm ▸ hSiteBase) htSE (t81.trans h.siteCount) hSites
    (t83.symm ▸ hPalBase) htPE hPal (t76.symm ▸ h76) t77 htME hMarks hScale
  have hwf (r : ℕ) (hr : FaceCatalogKeeps r) (ho : r < t 42) : w r = t r :=
    hw.2.1 r hr (Or.inl ho) (Or.inl (by omega)) (Or.inl (by omega))
  have hlo (r : ℕ) (hr : r ≤ 95) (hk : FaceCatalogKeeps r) : w r = t r :=
    hwf r hk (by omega)
  have w95 := hlo 95 (by decide) (by decide)
  have w48 := hlo 48 (by decide) (by decide)
  have hRow' : FaceRowData w (w 95) rows := w95.symm ▸ hw.1
  have hRowBase : 95 < w 95 := by rw [w95]; omega
  have hwS := program_eval_storeValuesLe t buildFaceCatalog (show 1 ≤ B by omega)
    htS hw.2.2 buildFaceCatalog_scanFree
  have hv := handoffFaceRows_correct_bounded B w rows hB hRowBase (w48.trans t48) hRow'
  have hvS := program_eval_storeValuesLe w handoffFaceRows (show 1 ≤ B by omega)
    hwS hv.2 handoffFaceRows_scanFree
  have hReadyFrame (r : ℕ) (hr : r ≠ 92) (hr' : r ≠ 94) (hFace : FaceCatalogKeeps r)
      (hInit : InitFaceKeeps r) (haddr : r < t 42) : v r = s r :=
    (hv.1.2.2.2 r hr hr').trans ((hwf r hFace haddr).trans (htf r hInit))
  have hLow (r : ℕ) (hr : r ≤ 95) (h1 : r ≠ 92) (h2 : r ≠ 94) (h3 : FaceCatalogKeeps r)
      (h4 : InitFaceKeeps r) : v r = s r := hReadyFrame r h1 h2 h3 h4 (by omega)
  have hMem (r : ℕ) (hr : 95 < r) (ha : r < s 76) : v r = s r := by
    have hf : FaceCatalogKeeps r := by
      unfold FaceCatalogKeeps BuildFaceRecordKeeps PrepareFaceKeeps StoreDigitRun VisitFaceKeeps
      omega
    exact hReadyFrame r (by omega) (by omega) hf (by unfold InitFaceKeeps; omega) (by rw [t42,hs74]; omega)
  have v0 := hLow 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2 := hLow 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v61 := hLow 61 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v45 := hLow 45 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v59 := hLow 59 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v46 := hLow 46 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v92 : v 92 = w 95 := hv.1.1
  have hVBase : 95 < v 92 := v92.symm ▸ hRowBase
  have hVFit : v 92 ≤ K := by rw [v92,w95,t95]; omega
  have hBelow : s 76 ≤ v 92 := by rw [v92,w95,t95,hs74]; omega
  have hDescEnd : s 45+2*P.divisor.length ≤ s 76 := h.descriptorEnd
  have hDivEnd : s 61+P.divisor.length ≤ s 76 := h.divisorEnd
  have hDivBase : 95 < s 61 := h.divisorBase
  have hDescBase : 95 < s 45 := h.descriptorBase
  have hDiv : CyclesAt v (v 61) (v 45) P.divisor := by
    rw [v61,v45]
    intro i hi
    have ha := h.divisor i hi
    exact ⟨(hMem _ (by omega) (by omega)).trans ha.1,
      (hMem _ (by omega) (by omega)).trans ha.2.1,(hMem _ (by omega) (by omega)).trans ha.2.2⟩
  have hf := prepareFaceBackend_for_formula f hn v hvS (v0.trans h.inputLength) (v2.trans h.numVars)
    hVBase hVFit hv.1.2.1 hv.1.2.2.1 (v61.symm ▸ hDivBase)
    (v61.symm ▸ hDivEnd.trans hBelow) (v45.symm ▸ hDescBase) (v45.symm ▸ hDescEnd.trans hBelow)
    hDiv.divisorData hDiv.descriptorData (v59.trans h.divisorCount) (v46.trans h.descriptorCount)
  have result := runFaceBackend_correct_bounded B (scale n^111) v P rows (compiledInstance f) hf.1 hf.2
  simp only [regularDivisionProgram,eval_seq,programBoundedIn_seq_iff]
  exact ⟨result.1,result.2.1,result.2.2.1,H.2,ht.2,hw.2.2,hv.2,result.2.2.2⟩

def explicitDivisionProducer : Program := theoremOneProgramWith regularDivisionProgram

theorem explicitDivisionProducer_verified :
    VerifiedTableProducer explicitDivisionProducer regularBackendBudget regularBackendPolynomial :=
  theoremOneProgramWith_verified regularDivisionProgram regularBackendBudget regularBackendPolynomial
    regularDivisionProgram_scanFree TheoremOneComplete_private_regularBudget_ge
    (fun L => (regularBackendPolynomial_eval L).symm.le) regularDivisionProgram_correct_bounded

noncomputable def explicitDivision_threeSAT_reduction :
    NPComplete.CookLevin.PolyTimeReduction NPComplete.SAT.ValidThreeCNF.encode
      Instance.encode (NPComplete.SAT.ThreeSAT ∘ Subtype.val) Instance.language :=
  theoremOneReduction_of_verifiedTableProducer _ _ _ explicitDivisionProducer_verified

theorem explicitDivision_NPComplete :
    NPComplete.CookLevin.NPComplete Instance.encode Instance.language :=
  NPComplete.CookLevin.NPComplete.of_threeSAT explicitDivision_inNP explicitDivision_threeSAT_reduction

theorem explicitDivisionProducer_cycle_restrictions (f : ValidThreeCNF) :
    ∃ a b : List ℕ,
      BitsFrom (explicitDivisionProducer.eval (bitInputStore f.encode)) outputBase
        ((writeCycles a).encode ++ (writeCycles b).encode) ∧
      CycleRestrictions (writeCycles_asPermutation a).cycles (writeCycles_asPermutation b).cycles := by
  let F := NPCompleteFormula.formula f
  let lists := (compileFormula F).cycleLists
  obtain ⟨⟨a⟩,⟨b⟩⟩ := compileFormula_iso F
  refine ⟨lists.1,lists.2,(explicitDivisionProducer_verified.publishSpecification f).2.2,?_⟩
  have ha : (writeCycles_asPermutation lists.1).cycles = (reduce F).A.cycles :=
    FinitePermutation.cycles_iso a
  have hb : (writeCycles_asPermutation lists.2).cycles = (reduce F).B.cycles :=
    FinitePermutation.cycles_iso b
  rw [ha,hb]
  exact reduction_cycle_restrictions F

end ExplicitDivision.TheoremOne
