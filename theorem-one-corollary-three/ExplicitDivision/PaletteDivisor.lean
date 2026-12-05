module

public import Mathlib
public import ExplicitDivision.WriteDivisorPlan

/-! Run the divisor writer after the real 3-CNF parser and prime search.
The low registers keep both representations of the ordered divisor. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3 Section33 Compiler BoundedWhileInput BoundedWhileGrid BoundedWhileClauses BoundedWhilePrimes

def setupDivisorLayout : Program :=
  .seq (.assign 83 (.add (.reg 10) (.const 1)))
    (.seq (.assign 82 (.add (.mul (.const 6) (.reg 6)) (.const 1)))
      (.seq (.assign 84 (.reg 5))
        (.seq (.assign 61 (.add (.reg 83) (.add (.mul (.mul (.const 6) (.reg 6)) (.reg 84)) (.const 3))))
          (.seq (.assign 59 (.add (.reg 82) (.const 1)))
            (.seq (.assign 46 (.reg 59)) (.assign 45 (.add (.reg 61) (.reg 59))))))))

def divisorFromPalette : Program := .seq setupDivisorLayout writeDivisorPlan

def divisorCompiler : Program := .seq paletteCompiler divisorFromPalette

theorem setupDivisorLayout_scanFree : ScanFree setupDivisorLayout :=
  ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

theorem divisorFromPalette_scanFree : ScanFree divisorFromPalette :=
  ⟨setupDivisorLayout_scanFree,writeDivisorPlan_scanFree⟩

theorem divisorCompiler_scanFree : ScanFree divisorCompiler :=
  ⟨paletteCompiler_scanFree,divisorFromPalette_scanFree⟩

abbrev DivisorLayoutKeeps (r : ℕ) : Prop :=
  r ≠ 83 ∧ r ≠ 82 ∧ r ≠ 84 ∧ r ≠ 61 ∧ r ≠ 59 ∧ r ≠ 46 ∧ r ≠ 45

theorem setupDivisorLayout_data (s : Store) :
    let t := setupDivisorLayout.eval s
    t 83 = s 10+1 ∧ t 82 = 6*s 6+1 ∧ t 84 = s 5 ∧
      t 61 = s 10+1+(6*s 6*s 5+3) ∧ t 59 = 6*s 6+2 ∧ t 46 = 6*s 6+2 ∧
      t 45 = s 10+1+(6*s 6*s 5+3)+(6*s 6+2) ∧
      ∀ r, DivisorLayoutKeeps r → t r = s r := by
  have hr (r : ℕ) (h : DivisorLayoutKeeps r) : setupDivisorLayout.eval s r = s r := by
    obtain ⟨h83,h82,h84,h61,h59,h46,h45⟩ := h
    simp [setupDivisorLayout,eval_seq,eval_assign,Expr.eval,writeReg_diff,h83,h82,h84,h61,h59,h46,h45]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hr⟩ <;>
    simp [setupDivisorLayout,eval_seq,eval_assign,Expr.eval,writeReg_diff,Nat.add_assoc]

theorem setupDivisorLayout_bounded (B : ℕ) (s : Store) (hB : 95 ≤ B)
    (hcap : s 10+1+(6*s 6*s 5+3)+3*(6*s 6+2) ≤ B) :
    ProgramBoundedIn B s setupDivisorLayout := by
  bounded_simp [setupDivisorLayout]
  omega

theorem PaletteDivisor_private_paletteCompiler_headers (f : ValidThreeCNF) :
    let s := paletteCompiler.eval (bitInputStore f.encode)
    s 0 = f.encode.length ∧ s 2 = f.val.numVars ∧ s 3 = f.val.clauses.length ∧
      s 5 = alphabetSize f.val.numVars ∧ s 6 = digitCount f.val.numVars ∧ s 10 = paletteBase f := by
  have hb (r : ℕ) (h : r < 14) : r < paletteBase f := by
    unfold paletteBase inputBound relocateControlGap
    omega
  have hr (r : ℕ) (h : r < 14) :
      (paletteCompiler.eval (bitInputStore f.encode)) r =
        (clauseProgram.eval (bitInputStore f.encode)) r :=
    paletteCompiler_frame f r (hb r h) (Or.inl h)
  have h := clauseProgram_correct f
  exact ⟨(hr _ (by decide)).trans h.1,(hr _ (by decide)).trans h.2.1,
    (hr _ (by decide)).trans h.2.2.1,(hr _ (by decide)).trans h.2.2.2.1,
    (hr _ (by decide)).trans h.2.2.2.2.1,(hr _ (by decide)).trans h.2.2.2.2.2.1⟩

def divisorLengthBase (f : ValidThreeCNF) : ℕ := paletteBase f + 1 + labelCount f.val.numVars

def divisorDescriptorBase (f : ValidThreeCNF) : ℕ :=
  divisorLengthBase f + (Dimension (digitCount f.val.numVars)+1)

def divisorCompilerBudget (L : ℕ) : ℕ :=
  paletteCompilerBound L + 1 + (2*L+4)^48 + 4*(6*(2*L+4)+2)

theorem PaletteDivisor_private_divisorCompilerBudget_covers (f : ValidThreeCNF) :
    let n := f.val.numVars
    let L := f.encode.length
    divisorDescriptorBase f + 2*(Dimension (digitCount n)+1) ≤ divisorCompilerBudget L ∧
      scale n ^ 12 ≤ divisorCompilerBudget L := by
  let n := f.val.numVars
  let L := f.encode.length
  let C := 2*L+4
  have hn : n+1 ≤ L := encodeThreeCNF_numVars_succ_le f.val
  have hc : identifierCount n+3 ≤ C := by unfold identifierCount C; omega
  have hα : alphabetSize n ≤ C := by
    apply alphabetSize_min n C (by unfold C; omega)
    have h : identifierCount n ≤ C := by omega
    exact h.trans (by
      calc
        C = C^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by unfold C; omega) (by unfold C; omega))
  have hg : digitCount n ≤ C := (digitCount_le_alphabetSize _).trans hα
  have hl : labelCount n+1 ≤ 6*C^2+4 := by
    unfold labelCount
    rw [pow_two, ← Nat.mul_assoc]
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hg) hα
    omega
  have hlength : labelCount n+1 ≤ paletteSearchLimit L := by
    let k := 6*C^2+4
    have hh : 1 ≤ k := by unfold k; omega
    have hmul : k ≤ k*k := by simpa only [one_mul] using Nat.mul_le_mul_right k hh
    have hh' : 6*C^2+4 ≤ (6*C^2+4)^2 := by
      change k ≤ k^2
      rw [pow_two]
      exact hmul
    have hv : (6*C^2+4)^2 ≤ 16*(6*C^2+4)^2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right ((6*C^2+4)^2) (by decide : 1 ≤ 16)
    unfold paletteSearchLimit
    change labelCount n+1 ≤ 16*(6*C^2+4)^2+1
    omega
  have hclauses : f.val.clauses.length+1 ≤ L := encodeThreeCNF_clauseCount_succ_le f.val
  change _ ∧ _
  constructor
  · have hh : divisorLengthBase f ≤ paletteCompilerBound L := by
      unfold divisorLengthBase paletteCompilerBound paletteBase
      change inputBound L+6*f.val.clauses.length+1+labelCount n ≤ _
      omega
    unfold divisorDescriptorBase divisorCompilerBudget
    change divisorLengthBase f + (6*digitCount n+2)+2*(6*digitCount n+2) ≤
      paletteCompilerBound L+1+C^48+4*(6*C+2)
    omega
  · have he : scale n^12 ≤ C^48 := by
      unfold scale
      calc
        _ ≤ (C^4)^12 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _
        _ = _ := (pow_mul _ _ _).symm
    unfold divisorCompilerBudget
    change scale n^12 ≤ paletteCompilerBound L+1+C^48+4*(6*C+2)
    omega

set_option maxHeartbeats 600000 in
theorem divisorCompiler_correct_bounded (f : ValidThreeCNF) :
    let n := f.val.numVars
    let s := divisorCompiler.eval (bitInputStore f.encode)
    let d := 2 :: (axisPrimeBlocks (alphabetSize n) (digitCount n)).map List.prod
    (CyclesAt s (divisorLengthBase f) (divisorDescriptorBase f) d ∧
      s 61 = divisorLengthBase f ∧ s 45 = divisorDescriptorBase f ∧
      s 59 = d.length ∧ s 46 = d.length ∧
      ∀ r, DivisorLayoutKeeps r → AxisCycleKeeps r → r ≠ 81 → r < divisorLengthBase f →
        s r = (paletteCompiler.eval (bitInputStore f.encode)) r) ∧
    ProgramBoundedIn (divisorCompilerBudget f.encode.length) (bitInputStore f.encode) divisorCompiler := by
  let n := f.val.numVars
  let L := f.encode.length
  let u := alphabetSize n
  let g := digitCount n
  let B := divisorCompilerBudget L
  let gs := axisPrimeBlocks u g
  let s := paletteCompiler.eval (bitInputStore f.encode)
  let t := setupDivisorLayout.eval s
  let z := writeDivisorPlan.eval t
  have hB (x : ℕ) (h : x ≤ paletteCompilerBound L) : x ≤ B := by unfold B divisorCompilerBudget; omega
  have hS0 : StoreValuesLe B (bitInputStore f.encode) :=
    storeValuesLe_bitInputStore _ (hB _ (by unfold paletteCompilerBound inputBound; omega))
      (hB _ (by unfold paletteCompilerBound inputBound; omega))
  have hPal : ProgramBoundedIn B (bitInputStore f.encode) paletteCompiler :=
    programBoundedIn_mono _ (hB _ le_rfl) (paletteCompiler_bounded f)
  have hS : StoreValuesLe B s := program_eval_storeValuesLe _ _ (by exact hB _ (by
    unfold paletteCompilerBound inputBound; omega)) hS0 hPal paletteCompiler_scanFree
  obtain ⟨_,_,_,hs5,hs6,hs10⟩ := PaletteDivisor_private_paletteCompiler_headers f
  change s 5 = u at hs5
  change s 6 = g at hs6
  change s 10 = paletteBase f at hs10
  have hN : 95 < paletteBase f := by unfold paletteBase inputBound relocateControlGap; omega
  have hcap : divisorDescriptorBase f+2*(6*g+2) ≤ B := (PaletteDivisor_private_divisorCompilerBudget_covers f).1
  have hp : scale n^12 ≤ B := (PaletteDivisor_private_divisorCompilerBudget_covers f).2
  have hdiff : divisorDescriptorBase f = divisorLengthBase f+(6*g+2) := rfl
  have hlarge : 95 < divisorLengthBase f := by unfold divisorLengthBase; omega
  have hSetup : ProgramBoundedIn B s setupDivisorLayout := by
    apply setupDivisorLayout_bounded B s (by omega)
    rw [hs5,hs6,hs10]
    have hf : divisorLengthBase f = paletteBase f+1+(6*g*u+3) := rfl
    rw [← hf]
    omega
  have hT := program_eval_storeValuesLe s setupDivisorLayout (by omega) hS hSetup setupDivisorLayout_scanFree
  obtain ⟨h83,h82,h84,h61,h59,h46,h45,hF⟩ := setupDivisorLayout_data s
  change t 83 = s 10+1 at h83
  change t 82 = 6*s 6+1 at h82
  change t 84 = s 5 at h84
  change t 61 = _ at h61
  change t 59 = _ at h59
  change t 46 = _ at h46
  change t 45 = _ at h45
  simp only [hs5,hs6,hs10] at h83 h82 h84 h61 h59 h46 h45
  have h61' : t 61 = divisorLengthBase f := h61
  have h45' : t 45 = divisorDescriptorBase f := h45
  have hlen : gs.length = 6*g+1 := axisPrimeBlocks_length _ _
  have hG : ∀ i (hi : i < gs.length),
      gs[i].length = (if i+1 = gs.length then 3 else t 84) ∧
      t 83+t 84*i+gs[i].length ≤ t 61 ∧ NatWords t (t 83+t 84*i) gs[i] ∧
        (∀ x ∈ gs[i], 0 < x) ∧ gs[i].prod ≤ B := by
    intro i hi
    let j : Fin (Dimension g) := ⟨i, by change i < 6*g+1; omega⟩
    have he : gs[i] = axisPrimeBlock u g j := by simp [gs,axisPrimeBlocks,j]
    rw [he,h83,h84,h61]
    have hwin := axisPrimeBlock_window u g j
    change u*i+(axisPrimeBlock u g j).length ≤ 6*g*u+3 at hwin
    refine ⟨by simpa only [hlen,h84] using axisPrimeBlock_length u g j, by omega, ?_,
      axisPrimeBlock_positive u g j, (axisPrimeBlock_prod_le n j).trans hp⟩
    apply (paletteCompiler_axisPrimeBlock f j).frame
    intro k hk
    have hc : 95 < paletteBase f+1+u*i+k := by omega
    exact hF _ ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨⟨hc,hFrame⟩,hb⟩ := writeDivisorPlan_correct_bounded B t gs hT
    (by change 95 < t 83; omega) (by rwa [h61']) (by rw [h82,hlen])
    (by rw [h61',h45',hlen,hdiff] <;> omega) (by rw [h45',hlen]; omega) hG
  have hn : (2 :: gs.map List.prod).length = 6*g+2 := by simp [hlen] <;> omega
  simp only [divisorCompiler,divisorFromPalette,eval_seq,programBoundedIn_seq_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ ProgramBoundedIn B _ paletteCompiler ∧
    ProgramBoundedIn B s setupDivisorLayout ∧ ProgramBoundedIn B t writeDivisorPlan
  have hz (r : ℕ) (h : AxisCycleKeeps r) (hr : r ≠ 81) (hr' : r < divisorLengthBase f) :
      z r = t r := hFrame _ h hr (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hPal,hSetup,hb⟩
  · simpa only [h61',h45'] using hc
  · exact (hz _ (by decide) (by decide) (by omega)).trans h61'
  · exact (hz _ (by decide) (by decide) (by omega)).trans h45'
  · exact (hz _ (by decide) (by decide) (by omega)).trans (h59.trans hn.symm)
  · exact (hz _ (by decide) (by decide) (by omega)).trans (h46.trans hn.symm)
  · intro r hr hr' hr'' ha
    exact (hz _ hr' hr'' ha).trans (hF _ hr)

theorem divisorCompiler_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, divisorCompiler.cost (bitInputStore f.encode) ≤
        c*(f.encode.length+1)^c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c*(f.encode.length+1)^bit_c ∧
        CompiledOperandBound divisorCompiler f.encode W) := by
  let X : Polynomial ℕ := Polynomial.X
  let α : Polynomial ℕ := Polynomial.C 2 * X + Polynomial.C 4
  let ib : Polynomial ℕ := Polynomial.C 2 * X + Polynomial.C (relocateControlGap+8)
  let clauses : Polynomial ℕ := α^2+ib+Polynomial.C 4*(ib+Polynomial.C 6*X+1)
  let search : Polynomial ℕ := Polynomial.C 16*(Polynomial.C 6*α^2+Polynomial.C 4)^2+1
  let q : Polynomial ℕ := clauses+ib+Polynomial.C 6*X+search+1+α^48+
    Polynomial.C 4*(Polynomial.C 6*α+Polynomial.C 2)
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode divisorCompiler divisorCompilerBudget q
  · intro l
    simp [q,clauses,search,α,ib,X,divisorCompilerBudget,paletteCompilerBound,clauseBound,
      dimensionBound,paletteSearchLimit,inputBound,Nat.add_assoc]
  · exact divisorCompiler_scanFree
  · intro f
    exact (divisorCompiler_correct_bounded f).2

end ExplicitDivision.TheoremOne
