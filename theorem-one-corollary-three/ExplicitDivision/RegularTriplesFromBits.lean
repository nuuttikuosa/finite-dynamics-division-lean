module

public import Mathlib
public import ExplicitDivision.RegularTriplesMachine
public import ExplicitDivision.PaletteDivisor
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Run the clause normalizer on the actual divisor compiler's memory.
The output arena begins immediately after the divisor descriptors. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler BoundedWhileInput BoundedWhileGrid BoundedWhileClauses BoundedWhilePrimes

def setupRegularTriples : Program :=
  .seq (.assign 85 (.add (.mul (.const 2) (.reg 0)) (.const (relocateControlGap+8))))
    (.seq (.assign 71 (.add (.reg 45) (.mul (.const 2) (.reg 46))))
      (.seq (.assign 83 (.add (.reg 10) (.const 1))) (.assign 84 (.reg 5))))

def regularTriplesFromBits : Program :=
  .seq divisorCompiler (.seq setupRegularTriples buildRegularTriples)

theorem regularTriplesFromBits_scanFree : ScanFree regularTriplesFromBits :=
  ⟨divisorCompiler_scanFree,⟨trivial,trivial,trivial,trivial⟩,buildRegularTriples_scanFree⟩

def regularTriplesBase (f : ValidThreeCNF) : ℕ :=
  divisorDescriptorBase f + 2*(Dimension (digitCount f.val.numVars)+1)

def regularTriplesBudget (L : ℕ) : ℕ :=
  4*divisorCompilerBudget L + 256 + 8*L

noncomputable def regularTriplesBudgetPolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let u := Polynomial.C 2*x+Polynomial.C 4
  let ib := Polynomial.C 2*x+Polynomial.C (relocateControlGap+8)
  let clause := u^2+ib+Polynomial.C 4*(ib+Polynomial.C 6*x+1)
  let search := Polynomial.C 16*(Polynomial.C 6*u^2+Polynomial.C 4)^2+1
  let div := clause+ib+Polynomial.C 6*x+search+1+u^48+
    Polynomial.C 4*(Polynomial.C 6*u+Polynomial.C 2)
  Polynomial.C 4*div+Polynomial.C 256+Polynomial.C 8*x

theorem regularTriplesBudgetPolynomial_eval (L : ℕ) :
    regularTriplesBudgetPolynomial.eval L = regularTriplesBudget L := by
  simp [regularTriplesBudgetPolynomial,regularTriplesBudget,divisorCompilerBudget,
    paletteCompilerBound,clauseBound,dimensionBound,paletteSearchLimit,inputBound,Nat.add_assoc]

theorem RegularTriplesFromBits_private_setupRegularTriples_frame (s : Store) (r : ℕ)
    (h85 : r ≠ 85) (h71 : r ≠ 71) (h83 : r ≠ 83) (h84 : r ≠ 84) :
    setupRegularTriples.eval s r = s r := by
  simp [setupRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,h85,h71,h83,h84]

set_option maxHeartbeats 1300000 in
theorem regularTriplesFromBits_correct_bounded (f : ValidThreeCNF) :
    let d := 2 :: (axisPrimeBlocks (alphabetSize f.val.numVars) (digitCount f.val.numVars)).map List.prod
    let s := regularTriplesFromBits.eval (bitInputStore f.encode)
    (TripleRowsAt s (regularTriplesBase f) (regularKeyTriples f) ∧
      s 71 = regularTriplesBase f ∧ s 75 = (regularKeyTriples f).length ∧
      s 0 = f.encode.length ∧ s 2 = f.val.numVars ∧
      s 5 = alphabetSize f.val.numVars ∧ s 6 = digitCount f.val.numVars ∧
      s 83 = paletteBase f+1 ∧ s 84 = alphabetSize f.val.numVars ∧
      (∀ j : Fin (Dimension (digitCount f.val.numVars)),
        NatWords s (s 83+s 84*j.val) (axisPrimeBlock (alphabetSize f.val.numVars) (digitCount f.val.numVars) j)) ∧
      CyclesAt s (divisorLengthBase f) (divisorDescriptorBase f) d ∧
      s 61 = divisorLengthBase f ∧ s 45 = divisorDescriptorBase f ∧
      s 59 = d.length ∧ s 46 = d.length) ∧
    ProgramBoundedIn (regularTriplesBudget f.encode.length) (bitInputStore f.encode) regularTriplesFromBits := by
  let L := f.encode.length
  let n := f.val.numVars
  let m := f.val.clauses.length
  let u := alphabetSize n
  let g := digitCount n
  let B0 := divisorCompilerBudget L
  let B := regularTriplesBudget L
  let b := regularTriplesBase f
  let D := 2 :: (axisPrimeBlocks u g).map List.prod
  let s := divisorCompiler.eval (bitInputStore f.encode)
  let t := setupRegularTriples.eval s
  let v := buildRegularTriples.eval t
  have hB : B = 4*B0+256+8*L := rfl
  have hL : L+1 ≤ B0 := by
    dsimp [B0,divisorCompilerBudget,paletteCompilerBound,inputBound]
    omega
  have hInput : inputBound L ≤ B0 := by
    dsimp [B0,divisorCompilerBudget,paletteCompilerBound]
    omega
  have hS0 : StoreValuesLe B0 (bitInputStore f.encode) := fun i =>
    (storeValuesLe_bitInputStore_length f.encode i).trans hL
  have h0 := divisorCompiler_correct_bounded f
  have hsV : StoreValuesLe B0 s :=
    program_eval_storeValuesLe _ _ (by omega) hS0 h0.2 divisorCompiler_scanFree
  obtain ⟨hsData,hs61,hs45,hs59,hs46,hsFrame⟩ := h0.1
  change s 61 = divisorLengthBase f at hs61
  change s 45 = divisorDescriptorBase f at hs45
  change s 59 = D.length at hs59
  change s 46 = D.length at hs46
  change CyclesAt s (divisorLengthBase f) (divisorDescriptorBase f) D at hsData
  have hDL : D.length = Dimension g+1 := by simp [D]
  have hs71 : s 45+2*s 46 = b := by rw [hs45,hs46]; change divisorDescriptorBase f+2*D.length = b; rw [hDL]; rfl
  have hupper : n+m ≤ L := encodeThreeCNF_numVars_add_clauses_length_le f.val
  have hbase : 95 < inputBound L := by
    simp [inputBound,relocateControlGap]
  have hPalBase : inputBound L ≤ paletteBase f := by
    change inputBound L ≤ inputBound L+6*m
    omega
  have hpal (r : ℕ) (h : r < 14) : r < paletteBase f := by
    omega
  have hpalD : paletteBase f < divisorLengthBase f := by unfold divisorLengthBase; omega
  have hraw (r : ℕ) (hr : r < 14) :
      s r = (clauseProgram.eval (bitInputStore f.encode)) r :=
    (hsFrame r (by unfold DivisorLayoutKeeps; omega)
      (by unfold AxisCycleKeeps AxisProductKeeps; omega) (by omega)
      ((hpal r hr).trans hpalD)).trans (paletteCompiler_frame f r (hpal r hr) (Or.inl hr))
  have hc := clauseProgram_correct f
  have hs0 : s 0 = L := (hraw _ (by decide)).trans hc.1
  have hs2 : s 2 = n := (hraw _ (by decide)).trans hc.2.1
  have hs3 : s 3 = m := (hraw _ (by decide)).trans hc.2.2.1
  have hs5 : s 5 = u := (hraw _ (by decide)).trans hc.2.2.2.1
  have hs6 : s 6 = g := (hraw _ (by decide)).trans hc.2.2.2.2.1
  have hs10 : s 10 = paletteBase f := (hraw _ (by decide)).trans hc.2.2.2.2.2.1
  have htB : ProgramBoundedIn B s setupRegularTriples := by
    have h45 := hsV 45
    have h46 := hsV 46
    have h10 := hsV 10
    have hInput' : 2*L+(relocateControlGap+8) ≤ B0 := by simpa [inputBound,Nat.add_assoc] using hInput
    bounded_simp [setupRegularTriples]
    all_goals try rw [hs0]
    all_goals omega
  have htS : StoreValuesLe B t := program_eval_storeValuesLe _ _ (by omega)
    (fun r => (hsV r).trans (by omega)) htB ⟨trivial,trivial,trivial,trivial⟩
  have ht85 : t 85 = inputBound L := by
    simp [t,setupRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs0,inputBound,Nat.add_assoc]
  have ht71 : t 71 = b := by
    simp [t,setupRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs71]
  have ht83 : t 83 = paletteBase f+1 := by
    simp [t,setupRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs10]
  have ht84 : t 84 = u := by
    simp [t,setupRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,hs5]
  have htF (r : ℕ) (hr : 95 < r) : t r = s r :=
    RegularTriplesFromBits_private_setupRegularTriples_frame s r (by omega) (by omega) (by omega) (by omega)
  have hsF (r : ℕ) (hr : 95 < r) (ha : r < divisorLengthBase f) :
      t r = (paletteCompiler.eval (bitInputStore f.encode)) r :=
    (htF r hr).trans (hsFrame _ (by unfold DivisorLayoutKeeps; omega)
      (by unfold AxisCycleKeeps AxisProductKeeps; omega) (by omega) ha)
  have htData : ∀ i (hi : i < m), ThreeClauseAt t (t 85) i f.val.clauses[i] := by
    intro i hi
    rw [ht85]
    have hpal' : paletteBase f = inputBound L+6*m := rfl
    have hCell (j : ℕ) (hj : j < 6) :
        t (clauseCell (inputBound L) i j) =
          (paletteCompiler.eval (bitInputStore f.encode)) (clauseCell (inputBound L) i j) := by
      apply hsF
      · simp only [clauseCell_eq,clauseStride]; omega
      · simp only [clauseCell_eq,clauseStride]; omega
    let c := f.val.clauses[i]
    let w := paletteCompiler.eval (bitInputStore f.encode)
    have hLit (j : ℕ) (hj : j < 3) (l : Literal) (hl : LiteralAt w (inputBound L) i j l) :
        LiteralAt t (inputBound L) i j l := by
      cases l <;> exact ⟨(hCell (2*j) (by omega)).trans hl.1,(hCell (2*j+1) (by omega)).trans hl.2⟩
    have he : ThreeClauseAt w (inputBound L) i c := paletteCompiler_clauses f i hi
    exact ⟨hLit 0 (by decide) _ he.1,hLit 1 (by decide) _ he.2.1,hLit 2 (by decide) _ he.2.2⟩
  have htsep : t 85+6*m ≤ t 71 := by
    rw [ht85,ht71]
    change paletteBase f ≤ b
    unfold b regularTriplesBase divisorDescriptorBase divisorLengthBase
    omega
  have hspan : t 71+3*(m+n) ≤ B := by
    have h45 := hsV 45
    have h46 := hsV 46
    rw [ht71,← hs71]
    omega
  have hh := buildRegularTriples_correct_bounded B t f htS
    ((RegularTriplesFromBits_private_setupRegularTriples_frame s 2 (by decide) (by decide) (by decide) (by decide)).trans hs2)
    ((RegularTriplesFromBits_private_setupRegularTriples_frame s 3 (by decide) (by decide) (by decide) (by decide)).trans hs3)
    (by rw [ht85]; exact hbase) htsep hspan (by change 2*n ≤ B; omega) htData
  have hvF (r : ℕ) (hr : RegularTriplesKeeps r) (hr' : r < b) : v r = t r :=
    hh.1.2.2.2 r hr (by rw [ht71]; exact Or.inl hr')
  have hb : 95 < b := by rw [← ht71]; omega
  have hvT (r : ℕ) (hr : r ≤ 95) (hk : RegularTriplesKeeps r) : v r = t r :=
    hvF r hk (by omega)
  have hfAll (r : ℕ) (hr : r ≤ 95) (hk : RegularTriplesKeeps r)
      (h85 : r ≠ 85) (h71 : r ≠ 71) (h83 : r ≠ 83) (h84 : r ≠ 84) : v r = s r :=
    (hvT r hr hk).trans (RegularTriplesFromBits_private_setupRegularTriples_frame s _ h85 h71 h83 h84)
  have hv83 : v 83 = paletteBase f+1 := (hvT _ (by decide) (by decide)).trans ht83
  have hv84 : v 84 = u := (hvT _ (by decide) (by decide)).trans ht84
  have hrw (r : ℕ) (h95 : 95 < r) (hr : r < b) : v r = s r :=
    (hvF r (by unfold RegularTriplesKeeps; omega) hr).trans (htF r h95)
  have hPalette (j : Fin (Dimension g)) : NatWords v (v 83+v 84*j.val) (axisPrimeBlock u g j) := by
    rw [hv83,hv84]
    apply (paletteCompiler_axisPrimeBlock f j).frame
    intro i hi
    have hj := axisPrimeBlock_window u g j
    change i < (axisPrimeBlock u g j).length at hi
    have he : divisorLengthBase f = paletteBase f+1+(6*g*u+3) := by rfl
    have hr : paletteBase f+1+u*j.val+i < divisorLengthBase f := by
      rw [he]
      have h := (Nat.add_lt_add_left hi (u*j.val)).trans_le hj
      omega
    have h95 : 95 < paletteBase f+1+u*j.val+i := by omega
    have hr' : divisorLengthBase f ≤ b := by
      change divisorLengthBase f ≤ divisorLengthBase f+(Dimension g+1)+2*(Dimension g+1)
      omega
    rw [hrw _ h95 (hr.trans_le hr')]
    exact hsFrame _ (by unfold DivisorLayoutKeeps; omega)
      (by unfold AxisCycleKeeps AxisProductKeeps; omega) (by omega) hr
  have hCycle : CyclesAt v (divisorLengthBase f) (divisorDescriptorBase f) D := by
    intro i hi
    have hb' : b = divisorDescriptorBase f+2*D.length := by unfold b regularTriplesBase; rw [hDL]
    have hLen : divisorDescriptorBase f = divisorLengthBase f+D.length := by rw [hDL]; rfl
    have ha' : 95 < divisorLengthBase f := by omega
    obtain ⟨h1,h2,h3⟩ := hsData i hi
    exact ⟨(hrw _ (by omega) (by omega)).trans h1,(hrw _ (by omega) (by omega)).trans h2,
      (hrw _ (by omega) (by omega)).trans h3⟩
  simp only [regularTriplesFromBits,eval_seq,programBoundedIn_seq_iff]
  have hbits : ProgramBoundedIn B (bitInputStore f.encode) divisorCompiler :=
    programBoundedIn_mono _ (by omega : B0 ≤ B) h0.2
  refine ⟨⟨?_,(hvT _ (by decide) (by decide)).trans ht71,hh.1.2.2.1,
    (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0,
    (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2,
    (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5,
    (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs6,
    hv83,hv84,hPalette,hCycle,?_,?_,?_,?_⟩,hbits,htB,hh.2⟩
  · change TripleRowsAt v b (regularKeyTriples f)
    rw [← ht71]
    exact hh.1.1
  · exact (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs61
  · exact (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs45
  · exact (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs59
  · exact (hfAll _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs46

theorem regularTriplesFromBits_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, regularTriplesFromBits.cost (bitInputStore f.encode) ≤
        c*(f.encode.length+1)^c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c*(f.encode.length+1)^bit_c ∧
        CompiledOperandBound regularTriplesFromBits f.encode W) := by
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode regularTriplesFromBits
    regularTriplesBudget regularTriplesBudgetPolynomial
  · exact fun L => (regularTriplesBudgetPolynomial_eval L).symm.le
  · exact regularTriplesFromBits_scanFree
  · intro f
    exact (regularTriplesFromBits_correct_bounded f).2

theorem regularTriplesFromBits_exact (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    TripleRowsAt (regularTriplesFromBits.eval (bitInputStore f.encode))
      (regularTriplesBase f) ((regularTriples f hn).map tripleKeys) := by
  rw [regularTriples_encoded f hn]
  exact (regularTriplesFromBits_correct_bounded f).1.1

end ExplicitDivision.TheoremOne
