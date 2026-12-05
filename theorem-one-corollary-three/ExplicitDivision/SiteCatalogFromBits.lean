module

public import Mathlib
public import ExplicitDivision.SiteCatalog
public import ExplicitDivision.ExactPower

/-! Allocate the ordered site arena following the normalized formula.
The original palette and divisor arrays lie below both work areas. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler BoundedWhilePrimes

def siteArenaInputs : Program :=
  .seq (.assign 44 (.reg 75))
    (.seq (.assign 70 (.reg 6))
      (.seq (.assign 69 (.mul (.const 3) (.reg 6)))
        (.seq (.assign 49 (.mul (.const 6) (.reg 6)))
          (.seq (.assign 42 (.add (.reg 71) (.mul (.const 3) (.reg 75))))
            (.seq (.assign 72 (.reg 42))
              (.assign 80 (.add (.add (.reg 42) (.mul (.const 3) (.reg 69))) (.const 2))))))))

def siteArenaCount : Program :=
  .seq (exactPower 81 84 49) (.assign 81 (.mul (.const 3) (.reg 81)))

def siteCatalogFromBits : Program :=
  .seq regularTriplesFromBits (.seq siteArenaInputs (.seq siteArenaCount buildSiteCatalog))

theorem siteCatalogFromBits_scanFree : ScanFree siteCatalogFromBits :=
  ⟨regularTriplesFromBits_scanFree,⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩,
    ⟨exactPower_scanFree _ _ _,trivial⟩,buildSiteCatalog_scanFree⟩

def siteScratchBase (f : ValidThreeCNF) : ℕ :=
  regularTriplesBase f+3*(regularKeyTriples f).length

def siteCatalogBase (f : ValidThreeCNF) : ℕ :=
  siteScratchBase f+9*digitCount f.val.numVars+2

def siteCatalogBudget (L : ℕ) : ℕ :=
  5*regularTriplesBudget L+256+100*(2*L+4)+geometryScale L^14*(7*(2*L+4)+1)

noncomputable def siteCatalogBudgetPolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let a := Polynomial.C 2*x+Polynomial.C 4
  Polynomial.C 5*regularTriplesBudgetPolynomial+Polynomial.C 256+
    Polynomial.C 100*a+(a^4)^14*(Polynomial.C 7*a+1)

theorem siteCatalogBudgetPolynomial_eval (L : ℕ) :
    siteCatalogBudgetPolynomial.eval L = siteCatalogBudget L := by
  simp [siteCatalogBudgetPolynomial,siteCatalogBudget,regularTriplesBudgetPolynomial_eval,geometryScale]

theorem SiteCatalogFromBits_private_sites_length_formula (n : ℕ) :
    (nodeEnumeration (alphabetSize n) (digitCount n)).values.length =
      3*(alphabetSize n)^(6*digitCount n) := by
  have hu : 0 < alphabetSize n := by have := (alphabetSize_spec n).1; omega
  have h := congrArg List.length (canonicallyDecodedSites (alphabetSize n) (digitCount n) hu)
  simpa [axisRadices,Nat.mul_comm] using h.symm

abbrev SiteCatalogFromBits_private_SiteArenaInputKeeps (r : ℕ) : Prop :=
  r ≠ 42 ∧ r ≠ 44 ∧ r ≠ 49 ∧ r ≠ 69 ∧ r ≠ 70 ∧ r ≠ 72 ∧ r ≠ 80

theorem SiteCatalogFromBits_private_siteArenaInputs_frame (s : Store) (r : ℕ) (h : SiteCatalogFromBits_private_SiteArenaInputKeeps r) :
    siteArenaInputs.eval s r = s r := by
  rcases h with ⟨h42,h44,h49,h69,h70,h72,h80⟩
  simp [siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,h42,h44,h49,h69,h70,h72,h80]

set_option maxHeartbeats 1500000 in
theorem siteCatalogFromBits_with_layout (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let n := f.val.numVars
    let d := 2 :: (axisPrimeBlocks (alphabetSize n) (digitCount n)).map List.prod
    let vs := (nodeEnumeration (alphabetSize n) (digitCount n)).values
    let s := siteCatalogFromBits.eval (bitInputStore f.encode)
    (SiteCatalogAt n s (siteCatalogBase f) vs ∧ s 80 = siteCatalogBase f ∧ s 81 = vs.length ∧
      s 44 = (regularKeyTriples f).length ∧ s 71 = regularTriplesBase f ∧
      TripleRowsAt s (regularTriplesBase f) (regularKeyTriples f) ∧
      s 83 = paletteBase f+1 ∧ s 84 = alphabetSize n ∧
      (∀ j : Fin (Dimension (digitCount n)),
        NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j)) ∧
      CyclesAt s (divisorLengthBase f) (divisorDescriptorBase f) d ∧
      s 61 = divisorLengthBase f ∧ s 45 = divisorDescriptorBase f ∧
      s 59 = d.length ∧ s 46 = d.length) ∧
    (s 0 = f.encode.length ∧ s 2 = n ∧ s 42 = siteScratchBase f ∧
      s 49 = 6*digitCount n ∧ s 70 = digitCount n ∧ 95 < s 42 ∧
      s 42+9*digitCount n ≤ s 80 ∧ s 83+6*digitCount n*alphabetSize n+3 ≤ s 42 ∧
      s 80+s 81*(6*digitCount n+2) ≤ siteCatalogBudget f.encode.length) ∧
    ProgramBoundedIn (siteCatalogBudget f.encode.length) (bitInputStore f.encode) siteCatalogFromBits := by
  let L := f.encode.length
  let n := f.val.numVars
  let g := digitCount n
  let a := alphabetSize n
  let D := 2 :: (axisPrimeBlocks a g).map List.prod
  let vs := (nodeEnumeration a g).values
  let H := vs.length
  let c := (regularKeyTriples f).length
  let K := regularTriplesBudget L
  let B := siteCatalogBudget L
  let R := geometryScale L
  let α := 2*L+4
  let p := siteScratchBase f
  let q := siteCatalogBase f
  let s := regularTriplesFromBits.eval (bitInputStore f.encode)
  let t := siteArenaInputs.eval s
  let u := (exactPower 81 84 49).eval t
  let v := writeReg u 81 (3*u 81)
  let w := buildSiteCatalog.eval v
  have h0 := regularTriplesFromBits_correct_bounded f
  obtain ⟨hsCode,hs71,hs75,hs0,hs2,hs5,hs6,hs83,hs84,hsPal,hsDiv,hs61,hs45,hs59,hs46⟩ := h0.1
  have hKL : L+1 ≤ K := by dsimp [K,regularTriplesBudget]; omega
  have hKS : StoreValuesLe K (bitInputStore f.encode) := fun r =>
    (storeValuesLe_bitInputStore_length f.encode r).trans hKL
  have hsV : StoreValuesLe K s :=
    program_eval_storeValuesLe _ _ (by omega) hKS h0.2 regularTriplesFromBits_scanFree
  have hEq : B = 5*K+256+100*α+R^14*(7*α+1) := rfl
  have hL : n ≤ L :=
    (Nat.le_add_right n f.val.clauses.length).trans (encodeThreeCNF_numVars_add_clauses_length_le f.val)
  have cg : c ≤ L := regularKeyTriples_length_le f
  have hGeo := exhaustiveGeometryBounds_bits f hn
  have hH : H ≤ R^14 := hGeo.2.1
  have hHB : H ≤ B := by
    have hM : R^14 ≤ R^14*(7*α+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (R^14) (show 1 ≤ 7*α+1 by omega)
    omega
  have hg : 6*g+1 ≤ 7*α := hGeo.2.2.2
  have hPow : H = 3*a^(6*g) := SiteCatalogFromBits_private_sites_length_formula n
  have hLeg : H*(6*g+2) ≤ R^14*(7*α+1) :=
    Nat.mul_le_mul hH (by omega)
  have hA : 3 ≤ a := (alphabetSize_spec n).1
  have hAb : a ≤ B := by
    have h := hsV 84
    change s 84 = a at hs84
    omega
  have hScale : scale n^4 ≤ B := by
    have hS : scale n ≤ R := by
      unfold scale identifierCount R geometryScale
      exact Nat.pow_le_pow_left (by omega) _
    have hS' : scale n^4 ≤ R^14 :=
      (Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by dsimp [R,geometryScale]; positivity) (by decide))
    have hM : R^14 ≤ R^14*(7*α+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (R^14) (show 1 ≤ 7*α+1 by omega)
    omega
  change s 71 = regularTriplesBase f at hs71
  change s 75 = c at hs75
  change s 6 = g at hs6
  have hs71b : s 71 ≤ K := hsV _
  have hp : p = s 71+3*s 75 := by rw [hs71,hs75]; rfl
  have hq : q = p+9*g+2 := rfl
  have hDiv : regularTriplesBase f = divisorDescriptorBase f+2*D.length := by
    simp [regularTriplesBase,D,g,n]
  have hp0 : 95 < p := by
    unfold p siteScratchBase regularTriplesBase divisorDescriptorBase divisorLengthBase
      paletteBase BoundedWhileInput.inputBound NPComplete.RAMToTM.relocateControlGap
    omega
  have hFit : q+H*(6*g+2) ≤ B := by
    have ha' : L ≤ α := by dsimp [α]; omega
    omega
  have htB : ProgramBoundedIn B s siteArenaInputs := by
    bounded_simp [siteArenaInputs]
    all_goals try rw [hs6]
    all_goals omega
  have htF (r : ℕ) (h : SiteCatalogFromBits_private_SiteArenaInputKeeps r) : t r = s r := SiteCatalogFromBits_private_siteArenaInputs_frame s r h
  have ht42 : t 42 = p := by
    simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hp]
  have ht44 : t 44 = c := by simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs75]
  have ht49 : t 49 = 6*g := by simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs6]
  have ht69 : t 69 = 3*g := by simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs6]
  have ht70 : t 70 = g := by simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs6]
  have ht72 : t 72 = p := by simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hp]
  have ht80 : t 80 = q := by
    simp [t,siteArenaInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs6,← hp,hq]
    omega
  have ht84 : t 84 = a := (htF _ (by decide)).trans hs84
  have htV := program_eval_storeValuesLe s siteArenaInputs (by omega)
    (fun r => (hsV r).trans (by omega : K ≤ B)) htB
    (by exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩)
  have hpB : a^(6*g) ≤ B := by omega
  have huPow := exactPower_correct_bounded B t 81 84 49 (by omega) (by omega) (by omega)
    (by omega) (by decide) (by decide) (by omega) (by rwa [ht84,ht49])
  have hu81 : u 81 = a^(6*g) := by
    have he := huPow.1.1
    change u 81 = t 84 ^ t 49 at he
    rwa [ht84,ht49] at he
  have hv81 : v 81 = H := by simp [v,hu81,hPow]
  have hvF (r : ℕ) (hr : r ≠ 81) : v r = t r :=
    (writeReg_diff _ _ _ _ hr).trans (huPow.1.2 r hr)
  have hvLast : ProgramBoundedIn B u (.assign 81 (.mul (.const 3) (.reg 81))) :=
    ⟨show 81 ≤ B by omega,show 3 ≤ B by omega,show 81 ≤ B by omega,
      show 3*u 81 ≤ B by rw [hu81,← hPow]; omega⟩
  have huV := program_eval_storeValuesLe t (exactPower 81 84 49) (by omega) htV huPow.2 (exactPower_scanFree _ _ _)
  have hvV : StoreValuesLe B v := storeValuesLe_writeReg huV _ (by rw [hu81,← hPow]; omega)
  have hvA (r : ℕ) (hr : r ≠ 81) (hs : SiteCatalogFromBits_private_SiteArenaInputKeeps r) : v r = s r :=
    (hvF r hr).trans (htF r hs)
  have hv80 : v 80 = q := (hvF _ (by decide)).trans ht80
  have hv42 : v 42 = p := (hvF _ (by decide)).trans ht42
  have hv72 : v 72 = p := (hvF _ (by decide)).trans ht72
  have hv84 : v 84 = a := (hvF _ (by decide)).trans ht84
  have hSites := buildSiteCatalog_correct_bounded B n v hvV
    ((hvA _ (by decide) (by decide)).trans hs2)
    ((hvF _ (by decide)).trans ht49) ((hvF _ (by decide)).trans ht69)
    ((hvF _ (by decide)).trans ht70) hv84
    (by rwa [hv42]) (by rwa [hv72]) (by rw [hv80]; omega)
    (by rw [hv42,hv80]; omega) (by rw [hv72,hv80]; omega)
    hv81 (by rwa [hv80,hv81]) hScale (by omega) hAb
  have hwF (r : ℕ) (hr : SiteCatalogKeeps r) (hr' : r < p) : w r = v r :=
    hSites.1.2 r hr (by rw [hv42]; exact Or.inl hr')
      (by rw [hv72]; exact Or.inl hr') (by rw [hv80]; exact Or.inl (by omega))
  have hwLow (r : ℕ) (hr : r ≤ 95) (hk : SiteCatalogKeeps r) : w r = v r :=
    hwF r hk (by omega)
  have hwA (r : ℕ) (hr : r ≤ 95) (hk : SiteCatalogKeeps r) (h81 : r ≠ 81) (hkeep : SiteCatalogFromBits_private_SiteArenaInputKeeps r) :
      w r = s r := (hwLow r hr hk).trans (hvA r h81 hkeep)
  have hwMem (r : ℕ) (hr : 95 < r) (hp : r < p) : w r = s r := by
    have hk : SiteCatalogKeeps r := by
      unfold SiteCatalogKeeps BuildSiteRecordKeeps StoreDigitRun ActiveRecordKeeps PackPairsKeeps
      omega
    exact (hwF r hk hp).trans (hvA r (by omega) (by unfold SiteCatalogFromBits_private_SiteArenaInputKeeps; omega))
  have hw83 : w 83 = paletteBase f+1 := (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs83
  have hw84 : w 84 = a := (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs84
  have hpal (j : Fin (Dimension g)) : NatWords w (w 83+w 84*j.val) (axisPrimeBlock a g j) := by
    rw [hw83,hw84]
    have he := hsPal j
    rw [hs83,hs84] at he
    apply he.frame
    intro i hi
    have hBlock := axisPrimeBlock_window a g j
    have hlt : i < (axisPrimeBlock a g j).length := hi
    have hIdx : a*j.val+i < 6*g*a+3 := (Nat.add_lt_add_left hlt (a*j.val)).trans_le hBlock
    have hBase : 95 < paletteBase f := by
      unfold paletteBase BoundedWhileInput.inputBound NPComplete.RAMToTM.relocateControlGap
      omega
    have hDivBase : divisorLengthBase f = paletteBase f+1+(6*g*a+3) := rfl
    have hd := (show divisorDescriptorBase f = divisorLengthBase f+D.length by simp [divisorDescriptorBase,D,g,n])
    have hp' : p = regularTriplesBase f+3*c := rfl
    have hleft : paletteBase f+1+a*j.val+i < divisorLengthBase f := by rw [hDivBase]; omega
    have hright : divisorLengthBase f ≤ p := by rw [hp',hDiv,hd]; omega
    exact hwMem (paletteBase f+1+a*j.val+i) (by omega) (hleft.trans_le hright)
  have hRows : TripleRowsAt w (regularTriplesBase f) (regularKeyTriples f) := by
    intro i hi
    apply (hsCode i hi).frame
    intro j hj
    have hb : 95 < regularTriplesBase f := by
      unfold regularTriplesBase divisorDescriptorBase divisorLengthBase paletteBase
        BoundedWhileInput.inputBound NPComplete.RAMToTM.relocateControlGap
      omega
    have hl : j < 3 := by simpa [KeyTriple.words] using hj
    change i < c at hi
    exact hwMem _ (by omega) (by change regularTriplesBase f+3*i+j < regularTriplesBase f+3*c; omega)
  have hCycles : CyclesAt w (divisorLengthBase f) (divisorDescriptorBase f) D := by
    intro i hi
    have hLow : 95 < divisorLengthBase f := by
      unfold divisorLengthBase paletteBase BoundedWhileInput.inputBound NPComplete.RAMToTM.relocateControlGap
      omega
    have hD : divisorDescriptorBase f = divisorLengthBase f+D.length := by simp [divisorDescriptorBase,D,g,n]
    have hp' : p = regularTriplesBase f+3*c := rfl
    have he := hsDiv i hi
    exact ⟨(hwMem _ (by omega) (by omega)).trans he.1,
      (hwMem _ (by omega) (by omega)).trans he.2.1,(hwMem _ (by omega) (by omega)).trans he.2.2⟩
  have hdata : SiteCatalogAt n w q vs := by
    have he := hSites.1.1
    rwa [hv80] at he
  have heval : siteArenaCount.eval t = v := by
    simp [siteArenaCount,eval_seq,eval_assign,Expr.eval,v,u]
  have heval' : siteArenaCount.eval (siteArenaInputs.eval (regularTriplesFromBits.eval (bitInputStore f.encode))) = v :=
    heval
  have hcountB : ProgramBoundedIn B t siteArenaCount := ⟨huPow.2,hvLast⟩
  have w42 : w 42 = p := (hwLow _ (by decide) (by decide)).trans hv42
  have w49 : w 49 = 6*g := (hwLow _ (by decide) (by decide)).trans ((hvF _ (by decide)).trans ht49)
  have w70 : w 70 = g := (hwLow _ (by decide) (by decide)).trans ((hvF _ (by decide)).trans ht70)
  have w80 : w 80 = q := (hwLow _ (by decide) (by decide)).trans hv80
  have w81 : w 81 = H := (hwLow _ (by decide) (by decide)).trans hv81
  have hpalScratch : w 83+6*g*a+3 ≤ w 42 := by
    have hh : divisorLengthBase f = paletteBase f+1+(6*g*a+3) := rfl
    have hd := (show divisorDescriptorBase f = divisorLengthBase f+D.length by simp [divisorDescriptorBase,D,g,n])
    rw [hw83,w42,Nat.add_assoc,← hh]
    change divisorLengthBase f ≤ regularTriplesBase f+3*c
    rw [hDiv,hd]
    omega
  have hLayout : w 0 = L ∧ w 2 = n ∧ w 42 = p ∧ w 49 = 6*g ∧ w 70 = g ∧
      95 < w 42 ∧ w 42+9*g ≤ w 80 ∧ w 83+6*g*a+3 ≤ w 42 ∧ w 80+w 81*(6*g+2) ≤ B :=
    ⟨(hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs0,
      (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs2,
      w42,w49,w70,w42.symm ▸ hp0, w42.symm ▸ w80.symm ▸ (show p+9*g ≤ q by omega),
      hpalScratch, w80.symm ▸ w81.symm ▸ hFit⟩
  simp only [siteCatalogFromBits,eval_seq,programBoundedIn_seq_iff,heval']
  refine ⟨⟨hdata,(hwLow _ (by decide) (by decide)).trans hv80,
    (hwLow _ (by decide) (by decide)).trans hv81,
    (hwLow _ (by decide) (by decide)).trans ((hvF _ (by decide)).trans ht44),
    (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs71,
    hRows,hw83,hw84,hpal,hCycles,?_,?_,?_,?_⟩,hLayout,
    programBoundedIn_mono _ (by omega : K ≤ B) h0.2,htB,hcountB,hSites.2⟩
  · exact (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs61
  · exact (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs45
  · exact (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs59
  · exact (hwA _ (by decide) (by decide) (by decide) (by decide)).trans hs46

theorem siteCatalogFromBits_correct_bounded (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let n := f.val.numVars
    let d := 2 :: (axisPrimeBlocks (alphabetSize n) (digitCount n)).map List.prod
    let vs := (nodeEnumeration (alphabetSize n) (digitCount n)).values
    let s := siteCatalogFromBits.eval (bitInputStore f.encode)
    (SiteCatalogAt n s (siteCatalogBase f) vs ∧ s 80 = siteCatalogBase f ∧ s 81 = vs.length ∧
      s 44 = (regularKeyTriples f).length ∧ s 71 = regularTriplesBase f ∧
      TripleRowsAt s (regularTriplesBase f) (regularKeyTriples f) ∧
      s 83 = paletteBase f+1 ∧ s 84 = alphabetSize n ∧
      (∀ j : Fin (Dimension (digitCount n)),
        NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize n) (digitCount n) j)) ∧
      CyclesAt s (divisorLengthBase f) (divisorDescriptorBase f) d ∧
      s 61 = divisorLengthBase f ∧ s 45 = divisorDescriptorBase f ∧
      s 59 = d.length ∧ s 46 = d.length) ∧
    ProgramBoundedIn (siteCatalogBudget f.encode.length) (bitInputStore f.encode) siteCatalogFromBits := by
  have h := siteCatalogFromBits_with_layout f hn
  exact ⟨h.1,h.2.2⟩

theorem siteCatalogFromBits_resources :
    ∃ c bit_c : ℕ,
      (∀ f : {f : ValidThreeCNF // 0 < f.val.numVars},
        siteCatalogFromBits.cost (bitInputStore f.val.encode) ≤ c*(f.val.encode.length+1)^c) ∧
      (∀ f : {f : ValidThreeCNF // 0 < f.val.numVars},
        ∃ W, W ≤ bit_c*(f.val.encode.length+1)^bit_c ∧
          CompiledOperandBound siteCatalogFromBits f.val.encode W) := by
  apply exists_resources_of_programBoundedIn
    (fun f : {f : ValidThreeCNF // 0 < f.val.numVars} => f.val.encode) siteCatalogFromBits
    siteCatalogBudget siteCatalogBudgetPolynomial
  · exact fun L => (siteCatalogBudgetPolynomial_eval L).symm.le
  · exact siteCatalogFromBits_scanFree
  · intro f
    exact (siteCatalogFromBits_correct_bounded f.val f.property).2

end ExplicitDivision.TheoremOne
