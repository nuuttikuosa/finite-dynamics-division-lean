module

public import Mathlib
public import ExplicitDivision.CopyMarkLoop
public import ExplicitDivision.MarkSuffix
public import ExplicitDivision.GeometryControls

/-! Compile all canonical marks from encoded input while retaining the
site catalog, formula counts, original palette, and divisor buffers. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler BoundedWhileInput BoundedWhilePrimes

def markedFormulaProgram : Program :=
  .seq siteCatalogFromBits (.seq initializeCopyMarks
    (.seq buildCopyMarks (.seq initializeSignMarks appendSignAndClauseMarks)))

theorem markedFormulaProgram_scanFree : ScanFree markedFormulaProgram :=
  ⟨siteCatalogFromBits_scanFree,initializeCopyMarks_scanFree,buildCopyMarks_scanFree,
     initializeSignMarks_scanFree,appendSignAndClauseMarks_scanFree⟩

theorem canonicalFaceRows_card_exact {n : ℕ} (F : List (Triple n)) :
    (canonicalFaceRows F).length = 4*(alphabetSize n+1)^(6*digitCount n) := by
  have H := congrArg List.length (canonicallyDecodedFaces (alphabetSize n) (digitCount n) (by omega))
  simpa [canonicalFaceRows,axisRadices,Nat.mul_comm] using H.symm

theorem canonicalNumericMarks_card_exact {n : ℕ} (F : List (Triple n)) :
    (canonicalNumericMarks F).length = (compilerCopyMarks F).length+6*n+F.length := by
  rw [canonicalNumericMarks_in_order]
  simp [canonicalSignMarks,canonicalClauseMarks,List.length_flatMap,orderedSignPairs,Nat.mul_comm 6,Nat.add_assoc]

structure MarkedFormulaAt (f : ValidThreeCNF) (hn : 0 < f.val.numVars) (s : Store) : Prop where
  inputLength : s 0 = f.encode.length
  numVars : s 2 = f.val.numVars
  digits : s 40 = digitCount f.val.numVars
  alphabet : s 84 = alphabetSize f.val.numVars
  markBase : 95 < s 76
  markBaseFit : s 76 ≤ siteCatalogBudget f.encode.length
  markCursor : s 74 = s 76+3*(canonicalNumericMarks (regularTriples f hn)).length
  markCount : s 75 = (canonicalNumericMarks (regularTriples f hn)).length
  marks : NumericMarksAt s (s 76) (canonicalNumericMarks (regularTriples f hn))
  siteBase : 95 < s 80
  siteEnd : s 80+s 81*(6*digitCount f.val.numVars+2) ≤ s 76
  siteCount : s 81 = (nodeEnumeration (alphabetSize f.val.numVars) (digitCount f.val.numVars)).values.length
  sites : SiteCatalogAt f.val.numVars s (s 80)
    (nodeEnumeration (alphabetSize f.val.numVars) (digitCount f.val.numVars)).values
  paletteBase : 95 < s 83
  paletteEnd : s 83+6*digitCount f.val.numVars*alphabetSize f.val.numVars+3 ≤ s 76
  palette : AxisPaletteAt s (alphabetSize f.val.numVars) (digitCount f.val.numVars)
  divisorBase : 95 < s 61
  divisorEnd : s 61+(compileTriples (regularTriples f hn)).divisor.length ≤ s 76
  descriptorBase : 95 < s 45
  descriptorEnd : s 45+2*(compileTriples (regularTriples f hn)).divisor.length ≤ s 76
  divisorCount : s 59 = (compileTriples (regularTriples f hn)).divisor.length
  descriptorCount : s 46 = (compileTriples (regularTriples f hn)).divisor.length
  divisor : CyclesAt s (s 61) (s 45) (compileTriples (regularTriples f hn)).divisor

abbrev PreservedMarkRegs (r : ℕ) : Prop :=
  InitCopyKeeps r ∧ CopyLoopKeeps r ∧ r ≠ 49 ∧ r ≠ 65 ∧ ClauseLoopKeeps r

theorem RegularMarks_private_highMarkReg (r : ℕ) (h : 95 < r) : PreservedMarkRegs r := by
  unfold PreservedMarkRegs InitCopyKeeps CopyLoopKeeps CopySiteKeeps ActiveCopyKeeps
    LoadCopySiteKeeps SelectSiteKeeps SelectedCopyKeeps CopyMarkKeeps CopyKeyKeeps
    ClauseLoopKeeps ClauseMarkKeeps ClauseLimitsKeeps TripleWriterKeeps PlaneKeyKeeps
    PlaneWordKeeps StoreDigitRun
  omega

set_option maxHeartbeats 3200000 in
theorem markedFormulaProgram_correct_bounded (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let s := bitInputStore f.encode
    let B := regularBackendBudget f.encode.length
    MarkedFormulaAt f hn (markedFormulaProgram.eval s) ∧ ProgramBoundedIn B s markedFormulaProgram := by
  let L := f.encode.length
  let R := geometryScale L
  let B := regularBackendBudget L
  let K := siteCatalogBudget L
  let n := f.val.numVars
  let g := digitCount n
  let u := alphabetSize n
  let vs := (nodeEnumeration u g).values
  let F := regularTriples f hn
  let P := compileTriples F
  let cs := canonicalNumericMarks F
  let s := siteCatalogFromBits.eval (bitInputStore f.encode)
  let a := s 80+s 81*(6*g+2)
  let w := initializeCopyMarks.eval s
  let v := buildCopyMarks.eval w
  let t := initializeSignMarks.eval v
  let out := appendSignAndClauseMarks.eval t
  have h := siteCatalogFromBits_with_layout f hn
  obtain ⟨hSites,h80,h81,h44,h71,htrip,h83,h84,hPalette,hDiv,h61,h45,h59,h46⟩ := h.1
  obtain ⟨h0,h2,h42,h49,h70,hbuf,hSep,hpSep,haK⟩ := h.2.1
  change s 80 = siteCatalogBase f at h80
  change s 81 = vs.length at h81
  change s 44 = (regularKeyTriples f).length at h44
  change s 71 = regularTriplesBase f at h71
  change s 83 = paletteBase f+1 at h83
  change s 84 = u at h84
  change s 61 = divisorLengthBase f at h61
  change s 45 = divisorDescriptorBase f at h45
  change s 42 = siteScratchBase f at h42
  change 95 < s 42 at hbuf
  change s 42+9*g ≤ s 80 at hSep
  change s 83+6*g*u+3 ≤ s 42 at hpSep
  change AxisPaletteAt s u g at hPalette
  have BLower : markFaceBudget L+256+12*R^14 ≤ B := by
    change markFaceBudget L+256+12*R^14 ≤ regularBackendBudget L
    unfold regularBackendBudget
    change markFaceBudget L+256+12*R^14 ≤ _+12*R^14+_+_+_
    omega
  have KDef : markFaceBudget L = K+markFaceMemoryReserve L+R^129 := rfl
  have hPad : 100*(2*L+4) ≤ K := by
    change _ ≤ siteCatalogBudget L
    unfold siteCatalogBudget
    omega
  have D : P.divisor = 2 :: (axisPrimeBlocks u g).map List.prod := compileTriples_divisor_axisPrimeBlocks F
  have HLen : P.divisor.length = Dimension g+1 := by rw [D]; simp
  have hDivRaw : CyclesAt s (s 61) (s 45) P.divisor := by rwa [h61,h45,D]
  have h59' : s 59 = P.divisor.length := h59.trans (congrArg List.length D).symm
  have h46' : s 46 = P.divisor.length := h46.trans (congrArg List.length D).symm
  have haK' : a ≤ K := haK
  have h49' : s 49 = 6*g := h49
  have hG : 1 ≤ g := (digitCount_spec n).1
  have hU : 3 ≤ u := (alphabetSize_spec n).1
  have hL : n+1 ≤ L := encodeThreeCNF_numVars_succ_le f.val
  have hWidth : Dimension g ≤ 7*(2*L+4) := (exhaustiveGeometryBounds_bits f hn).2.2.2
  have hB : 95 ≤ B := by omega
  have hKB : K ≤ B := by omega
  have hPower : 4*(u+1)^(6*g) ≤ R^14 := by
    rw [← canonicalFaceRows_card_exact F]
    exact (exhaustiveGeometryBounds_bits f hn).1
  have hPower' : 4*(u+1)^(6*g) ≤ B := hPower.trans (by omega)
  have hBudget : scale n^129 ≤ B := (markFaceBudget_numeric f).trans (show markFaceBudget L ≤ B by omega)
  have hSize : s 81 ≤ R^14 := h81.symm ▸ (exhaustiveGeometryBounds_bits f hn).2.1
  have hUB : 2*u ≤ B := by
    have H := Nat.mul_le_mul_right u (show 2 ≤ 6*g by omega)
    have hWin : s 83+6*g*u+3 ≤ s 42 := hpSep
    have h42B : s 42 ≤ B := by
      have hA : s 42+9*g ≤ s 80 := hSep
      have hM : s 80+s 81*(6*g+2) ≤ B := haK'.trans hKB
      omega
    exact H.trans (by omega)
  have hCopyCap : a+3*s 81+3 ≤ B := by
    omega
  have hReserve := markFaceMemoryReserve_bits f hn
  have hMarkCap : a+3*cs.length ≤ B := by
    change 3*cs.length+2*Dimension g+4*(canonicalFaceRows F).length ≤ markFaceMemoryReserve L at hReserve
    omega
  have hScratchBefore : s 42+9*g ≤ s 80 := hSep
  have hSiteBase : 95 < s 80 := by omega
  have hA : 95 < a := by dsimp [a]; omega
  have hPalBase : 95 < s 83 := by
    rw [h83]
    unfold paletteBase inputBound relocateControlGap
    omega
  have hDivBase : 95 < s 61 := by
    rw [h61]
    unfold divisorLengthBase paletteBase inputBound relocateControlGap
    omega
  have hDescBase : 95 < s 45 := by
    rw [h45]
    unfold divisorDescriptorBase divisorLengthBase paletteBase inputBound relocateControlGap
    omega
  have hDivEnd : s 61+P.divisor.length ≤ s 42 := by
    rw [h61,HLen,h42]
    change divisorDescriptorBase f ≤ siteScratchBase f
    unfold siteScratchBase regularTriplesBase
    omega
  have hDescEnd : s 45+2*P.divisor.length ≤ s 42 := by
    rw [h45,HLen,h42]
    exact Nat.le_add_right _ _
  have hNorm : regularKeyTriples f = F.map tripleKeys := (regularTriples_encoded f hn).symm
  have h44' : s 44 = F.length := by rw [h44,hNorm,List.length_map]
  have hTrip : TripleRowsAt s (s 71) (F.map tripleKeys) := by rwa [h71,← hNorm]
  have hTriEnd : s 71+3*F.length ≤ s 42 := by
    rw [h71,h42]
    unfold siteScratchBase
    rw [hNorm,List.length_map]
  have hTriBase : 95 < s 71 := by
    rw [h71]
    unfold regularTriplesBase divisorDescriptorBase divisorLengthBase paletteBase inputBound relocateControlGap
    omega
  have hSites' : SiteCatalogAt n s (s 80) vs := by rwa [h80]
  have hS0 : StoreValuesLe K (bitInputStore f.encode) := fun r => by
    apply (storeValuesLe_bitInputStore_length f.encode r).trans
    unfold K siteCatalogBudget regularTriplesBudget
    omega
  have h0b : ProgramBoundedIn B (bitInputStore f.encode) siteCatalogFromBits :=
    programBoundedIn_mono _ hKB h.2.2
  have hS : StoreValuesLe B s := program_eval_storeValuesLe _ _ (show 1 ≤ B by omega)
    (fun r => (hS0 r).trans hKB) h0b siteCatalogFromBits_scanFree
  have hSpan : s 49+2 ≤ B := by
    have H : 6*g+2 ≤ B := by
      change 6*g+1 ≤ 7*(2*L+4) at hWidth
      omega
    exact h49'.symm ▸ H
  have hw := initializeCopyMarks_correct_bounded B s hB hSpan (by rw [h49']; exact haK'.trans hKB)
  have hwf (r : ℕ) (hr : InitCopyKeeps r) : w r = s r := hw.1.2.2.2.2 r hr
  have w76 : w 76 = a := by have H := hw.1.2.1; rwa [h49'] at H
  have w74 : w 74 = a := by have H := hw.1.2.2.1; rwa [h49'] at H
  have w40 : w 40 = g := hw.1.1.trans h70
  have w80 := hwf 80 (by decide)
  have w81 := hwf 81 (by decide)
  have w42 := hwf 42 (by decide)
  have w83 := hwf 83 (by decide)
  have w84 := hwf 84 (by decide)
  have hwS := program_eval_storeValuesLe s initializeCopyMarks (show 1 ≤ B by omega)
    hS hw.2 initializeCopyMarks_scanFree
  have hwSites : SiteCatalogAt n w (w 80) vs := by
    rw [w80]
    intro i hi
    exact (hSites' i hi).frame fun j hj => hwf _ (by unfold InitCopyKeeps; omega)
  have hwPal : AxisPaletteAt w u g := by
    intro j
    rw [w83,w84]
    exact (hPalette j).frame fun d hd => hwf _ (by unfold InitCopyKeeps; omega)
  have hv := buildCopyMarks_correct_bounded F B a w hwS (w80.symm ▸ hSiteBase)
    ((hwf 49 (by decide)).trans h49') w40 (w42.symm ▸ hbuf) (w42.symm ▸ w80.symm ▸ hSep)
    (w80.symm ▸ w81.symm ▸ (show s 80+s 81*(6*g+2) ≤ a from le_rfl))
    (w81.symm ▸ hCopyCap) (w81.trans h81) hwSites (w84.trans h84) hUB (w83.symm ▸ hPalBase)
    (w83.symm ▸ w42.symm ▸ hpSep) hwPal hPower' w74 hw.1.2.2.2.1
  have hvS := program_eval_storeValuesLe w buildCopyMarks (show 1 ≤ B by omega)
    hwS hv.2 buildCopyMarks_scanFree
  have hvf (r : ℕ) (hr : CopyLoopKeeps r) (ha : r < s 42 ∨ s 42+9*g ≤ r) (hb : r < a) :
      v r = w r := hv.1.2.2.2 r hr (w42.symm ▸ ha) (Or.inl hb)
  have hLowV (r : ℕ) (hr : r ≤ 95) (hk : CopyLoopKeeps r) : v r = w r :=
    hvf r hk (Or.inl (by omega)) (by omega)
  have ht := initializeSignMarks_correct_bounded B v hB
  have htS := program_eval_storeValuesLe v initializeSignMarks (show 1 ≤ B by omega)
    hvS ht.2 initializeSignMarks_scanFree
  have hPre (r : ℕ) (hr : PreservedMarkRegs r) (ha : r < s 42 ∨ s 42+9*g ≤ r) (hb : r < a) :
      t r = s r :=
    (ht.1.2.2 r hr.2.2.1 hr.2.2.2.1).trans ((hvf r hr.2.1 ha hb).trans (hwf r hr.1))
  have hLowT (r : ℕ) (hr : r ≤ 95) (hk : PreservedMarkRegs r) : t r = s r :=
    hPre r hk (Or.inl (by omega)) (by omega)
  have t2 := hLowT 2 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t83 := hLowT 83 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t84 := hLowT 84 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t71 := hLowT 71 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t42 := hLowT 42 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t44 := hLowT 44 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have t40 : t 40 = g := (ht.1.2.2 40 (by decide) (by decide)).trans ((hLowV 40 (by decide) (by decide)).trans w40)
  have t76 : t 76 = a := (ht.1.2.2 76 (by decide) (by decide)).trans ((hLowV 76 (by decide) (by decide)).trans w76)
  have t49 : t 49 = g := ht.1.1.trans ((hLowV _ (by decide) (by decide)).trans w40)
  have t65 : t 65 = t 42 := ht.1.2.1.trans
    ((hLowV 42 (by decide) (by decide)).trans (w42.trans t42.symm))
  have t74 : t 74 = a+3*(compilerCopyMarks F).length := (ht.1.2.2 _ (by decide) (by decide)).trans hv.1.2.1
  have t75 : t 75 = (compilerCopyMarks F).length := (ht.1.2.2 _ (by decide) (by decide)).trans hv.1.2.2.1
  have htD : NumericMarksAt t a (compilerCopyMarks F) := by
    intro i hi
    exact (hv.1.1 i hi).frame fun d hd => ht.1.2.2 _ (by omega) (by omega)
  have htTrip : TripleRowsAt t (t 71) (F.map tripleKeys) := by
    rw [t71]
    intro i hi
    apply (hTrip i hi).frame
    intro j hj
    have hl : j < 3 := by simpa [KeyTriple.words] using hj
    have hi' : i < F.length := by simpa using hi
    exact hPre _ (RegularMarks_private_highMarkReg _ (by omega)) (Or.inl (by omega)) (by omega)
  have htPlane : PlanePrimesAt t (planePrimes u g) := by
    intro j
    rw [t83,t84,t49,h84]
    have hPos := j.isLt
    have H : s 83+6*g*u+j.val < s 42 := by
      change s 83+6*g*u+3 ≤ s 42 at hpSep
      omega
    have H' := (show AxisPaletteAt s u g from hPalette).read (none : Axis g) j
    change s (s 83+s 84*(6*g)+j.val) = planePrimes u g j at H'
    rw [h84,Nat.mul_comm u (6*g)] at H'
    exact (hPre _ (RegularMarks_private_highMarkReg _ (by omega)) (Or.inl H) (by omega)).trans H'
  have primeC (j : Fin 3) : planePrimes u g j ≤ u^12 := by
    change primeAt (primeTable u g) (none : Axis g) j ≤ u^12
    rw [primeAt_correct]
    exact prime_label_le n none j
  have hAlpha : u^12 ≤ scale n^4 := by
    have H : u^u ≤ scale n := alphabet_pow_self_le n
    have hu : 0 < u := by omega
    calc
      _ ≤ u^(u*4) := Nat.pow_le_pow_right hu (by omega)
      _ = (u^u)^4 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left H _
  have hPrimeSum : planePrimes u g 0+planePrimes u g 1+planePrimes u g 2 ≤ B := by
    have hs := scale_ge_two n
    have H : 3*scale n^4 ≤ scale n^6 := by
      have hd : 3 ≤ scale n^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hs _)
      calc
        _ ≤ scale n^2 * scale n^4 := Nat.mul_le_mul_right _ hd
        _ = _ := (pow_add _ _ _).symm
    have hh := primeC 0
    have hh' := primeC 1
    have hh'' := primeC 2
    exact (show planePrimes u g 0+planePrimes u g 1+planePrimes u g 2 ≤ 3*scale n^4 by omega).trans
      (H.trans ((Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 129)).trans hBudget))
  have huFit : 2*n+1 ≤ B := by
    omega
  have hCapMarks : a+3*((compilerCopyMarks F).length+6*n+F.length) ≤ B := by
    rw [← canonicalNumericMarks_card_exact F]; exact hMarkCap
  have htSuffix := appendSignAndClauseMarks_correct_bounded F B a t htS (t2.trans h2) (t84.trans h84)
    t49 huFit hPower' hG hU (t71.symm ▸ hTriBase) htTrip (t44.trans h44')
    (t71.symm ▸ t42.symm ▸ hTriEnd) (t42.symm ▸ hbuf) t65 hA t74 t75 hCapMarks
    (t42.symm ▸ t49.symm ▸ (show s 42+g ≤ a by omega)) (t83.symm ▸ hPalBase)
    (t83.symm ▸ t42.symm ▸ t49.symm ▸ (t84.trans h84).symm ▸ hpSep)
    htPlane hPrimeSum htD
  have hSF (r : ℕ) (hk : ClauseLoopKeeps r) (hx : r < s 42 ∨ s 42+9*g ≤ r) (hy : r < a) : out r = t r := by
    apply htSuffix.1.2.2.2 r hk
    · rw [t42,t49]; omega
    · exact Or.inl (by rw [t74]; omega)
  have hF (r : ℕ) (hk : PreservedMarkRegs r) (hx : r < s 42 ∨ s 42+9*g ≤ r) (hy : r < a) : out r = s r :=
    (hSF r hk.2.2.2.2 hx hy).trans (hPre r hk hx hy)
  have low (r : ℕ) (hr : r ≤ 95) (hk : PreservedMarkRegs r) : out r = s r :=
    hF r hk (Or.inl (by omega)) (by omega)
  have o40 := (hSF 40 (by decide) (Or.inl (by omega)) (by omega)).trans t40
  have o76 := (hSF 76 (by decide) (Or.inl (by omega)) (by omega)).trans t76
  have o80 := low 80 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have o81 := low 81 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have o83 := low 83 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have o84 := low 84 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have o61 := low 61 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have o45 := low 45 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have hEval : markedFormulaProgram.eval (bitInputStore f.encode) = out := by
    simp only [markedFormulaProgram,eval_seq,s,w,v,t,out]
  change MarkedFormulaAt f hn (markedFormulaProgram.eval (bitInputStore f.encode)) ∧
    ProgramBoundedIn B (bitInputStore f.encode) markedFormulaProgram
  rw [hEval]
  refine ⟨{
    inputLength := (low 0 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)).trans h0
    numVars := (low 2 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)).trans h2
    digits := o40
    alphabet := o84.trans h84
    markBase := o76.symm ▸ hA
    markBaseFit := o76.symm ▸ haK'
    markCursor := o76.symm ▸ htSuffix.1.2.1
    markCount := htSuffix.1.2.2.1
    marks := o76.symm ▸ htSuffix.1.1
    siteBase := o80.symm ▸ hSiteBase
    siteEnd := o76.symm ▸ o80.symm ▸ o81.symm ▸ (show s 80+s 81*(6*g+2) ≤ a from le_rfl)
    siteCount := o81.trans h81
    sites := ?_
    paletteBase := o83.symm ▸ hPalBase
    paletteEnd := o83.symm ▸ o76.symm ▸ (by have H := hpSep; change s 83+6*g*u+3 ≤ s 42 at H; omega)
    palette := ?_
    divisorBase := o61.symm ▸ hDivBase
    divisorEnd := o61.symm ▸ o76.symm ▸ hDivEnd.trans (by omega)
    descriptorBase := o45.symm ▸ hDescBase
    descriptorEnd := o45.symm ▸ o76.symm ▸ hDescEnd.trans (by omega)
    divisorCount := (low 59 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)).trans h59'
    descriptorCount := (low 46 (by decide) (by exact ⟨by decide,by decide,by decide,by decide,by decide⟩)).trans h46'
    divisor := ?_ },?_⟩
  · rw [o80]
    intro i hi
    apply (hSites' i hi).frame
    intro j hj
    have hj' : j < 6*g+2 := by simpa only [List.length_cons,siteCode_length,Nat.add_assoc] using hj
    have H : (i+1)*(6*g+2) ≤ s 81*(6*g+2) := Nat.mul_le_mul_right _ (h81.symm ▸ hi)
    rw [Nat.add_mul,one_mul] at H
    change out (s 80+i*(6*g+2)+j) = s (s 80+i*(6*g+2)+j)
    exact hF (s 80+i*(6*g+2)+j) (RegularMarks_private_highMarkReg _ (by omega)) (Or.inr (by omega)) (by dsimp [a]; omega)
  · intro j
    rw [o83,o84]
    apply (hPalette j).frame
    intro d hd
    have H := axisPrimeBlock_window u g j
    have hj : d < (axisPrimeBlock u g j).length := hd
    have hb : s 83+s 84*j.val+d < s 42 := by
      rw [h84]; change s 83+u*j.val+d < s 42
      change s 83+6*g*u+3 ≤ s 42 at hpSep
      omega
    exact hF _ (RegularMarks_private_highMarkReg _ (by omega)) (Or.inl hb) (by omega)
  · rw [o61,o45]
    intro i hi
    have H := hDivRaw i hi
    have hx (r : ℕ) (hr : 95 < r) (hb : r < s 42) : out r = s r :=
      hF r (RegularMarks_private_highMarkReg _ hr) (Or.inl hb) (by omega)
    change i < P.divisor.length at hi
    exact ⟨(hx (s 61+i) (by omega) (by omega)).trans H.1,
      (hx (s 45+2*i) (by omega) (by omega)).trans H.2.1,
      (hx (s 45+2*i+1) (by omega) (by omega)).trans H.2.2⟩
  · simp only [markedFormulaProgram,programBoundedIn_seq_iff]
    exact ⟨h0b,hw.2,hv.2,ht.2,htSuffix.2⟩

end ExplicitDivision.TheoremOne
