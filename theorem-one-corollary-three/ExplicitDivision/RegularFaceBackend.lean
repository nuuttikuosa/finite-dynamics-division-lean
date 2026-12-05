module

public import Mathlib
public import ExplicitDivision.FaceBackendReserves

/-! Read the already constructed face and divisor buffers and produce the
encoded explicit tables under one polynomial bound in the input length. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT Section3 Section33 Compiler

def regularBackendBudget (L : ℕ) : ℕ :=
  let r := geometryScale L
  let m := stateBound L
  markFaceBudget L+256+outputBase+12*r^14+4*(r^97+1)+4*(m+1)+
    2*(2*(m+1)*(2*m+1))

noncomputable def RegularFaceBackend_private_regularBackendPolynomialAt (q : Polynomial ℕ) (o i j k : ℕ) : Polynomial ℕ :=
  let r : Polynomial ℕ := (Polynomial.C 2*Polynomial.X+Polynomial.C 4)^4
  let m := r^k
  q + Polynomial.C 256 + Polynomial.C o +
    Polynomial.C 12*r^i+Polynomial.C 4*(r^j+1)+Polynomial.C 4*(m+1)+
      Polynomial.C 2*(Polynomial.C 2*(m+1)*(Polynomial.C 2*m+1))

noncomputable def regularBackendPolynomial : Polynomial ℕ := RegularFaceBackend_private_regularBackendPolynomialAt markFaceBudgetPolynomial outputBase 14 97 212

theorem RegularFaceBackend_private_regularBackendPolynomialAt_eval (q : Polynomial ℕ) (L o i j k : ℕ) :
    (RegularFaceBackend_private_regularBackendPolynomialAt q o i j k).eval L =
      (let r := geometryScale L
       let m := r^k
       q.eval L+256+o+12*r^i+4*(r^j+1)+4*(m+1)+
         2*(2*(m+1)*(2*m+1))) := by
  simp only [RegularFaceBackend_private_regularBackendPolynomialAt,geometryScale,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one]

theorem regularBackendPolynomial_eval (L : ℕ) :
    regularBackendPolynomial.eval L = regularBackendBudget L := by
  have H := RegularFaceBackend_private_regularBackendPolynomialAt_eval markFaceBudgetPolynomial L outputBase 14 97 212
  rw [markFaceBudgetPolynomial_eval] at H
  exact H

theorem RegularFaceBackend_private_value_size_le (d : ℕ) : d.size ≤ d := by
  apply Nat.size_le.mpr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^d := by positivity
    omega

theorem RegularFaceBackend_private_word_value_le (T : SuccessorTable) (d : ℕ) (h : d ∈ T.size :: T.rows) : d ≤ T.size := by
  rcases List.mem_cons.mp h with he|hr
  · rw [he]
  · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
    rw [← he]
    exact (T.inRange ⟨i,hi⟩).le

theorem compiledInstance_tableWords_fit (f : ValidThreeCNF) :
    ((tableWords (compiledInstance f)).length ≤ 2*(stateBound f.encode.length+1)) ∧
      ∀ d ∈ tableWords (compiledInstance f), d.size ≤ 2*(stateBound f.encode.length+1) := by
  let p := compiledInstance f
  let m := stateBound f.encode.length
  have hp := compiledInstance_states f
  have ha : p.A.rows.length ≤ m := hp.1
  have hb : p.B.rows.length ≤ m := hp.2
  constructor
  · change (tableWords p).length ≤ 2*(m+1)
    simp only [tableWords,List.length_append,List.length_cons]
    omega
  · intro d hd
    change d ∈ (p.A.size::p.A.rows)++(p.B.size::p.B.rows) at hd
    have H : d ≤ m := by
      rcases List.mem_append.mp hd with h|h
      · exact (RegularFaceBackend_private_word_value_le p.A d h).trans hp.1
      · exact (RegularFaceBackend_private_word_value_le p.B d h).trans hp.2
    exact (RegularFaceBackend_private_value_size_le d).trans (H.trans (by omega))

def prepareFaceBackend : Program := .seq generateBackendReserves layoutFaceBackend

def runFaceBackend : Program := .seq prepareFaceBackend faceRowsToBits

theorem prepareFaceBackend_scanFree : ScanFree prepareFaceBackend :=
  ⟨generateBackendReserves_scanFree,layoutFaceBackend_scanFree⟩

theorem runFaceBackend_scanFree : ScanFree runFaceBackend :=
  ⟨prepareFaceBackend_scanFree,faceRowsToBits_scanFree⟩

set_option maxHeartbeats 2600000 in
theorem prepareFaceBackend_for_formula (f : ValidThreeCNF) (hn : 0 < f.val.numVars) (s : Store)
    (hS : StoreValuesLe (regularBackendBudget f.encode.length) s)
    (hL : s 0 = f.encode.length) (hN : s 2 = f.val.numVars)
    (hBase : 95 < s 92) (hBaseFit : s 92 ≤ markFaceBudget f.encode.length)
    (hCount : s 94 = (canonicalFaceRows (regularTriples f hn)).length)
    (hRows : FaceRowData s (s 92) (canonicalFaceRows (regularTriples f hn)))
    (hDivBase : 95 < s 61) (hDivEnd : s 61+(compileTriples (regularTriples f hn)).divisor.length ≤ s 92)
    (hDescBase : 95 < s 45)
    (hDescEnd : s 45+2*(compileTriples (regularTriples f hn)).divisor.length ≤ s 92)
    (hDiv : DivisorData s (s 61) (compileTriples (regularTriples f hn)).divisor)
    (hDesc : DescriptorData s (s 45) ((compileTriples (regularTriples f hn)).divisor.map fun a => (a,1)))
    (hDivCount : s 59 = (compileTriples (regularTriples f hn)).divisor.length)
    (hDescCount : s 46 = (compileTriples (regularTriples f hn)).divisor.length) :
    let F := regularTriples f hn
    let B := regularBackendBudget f.encode.length
    let t := prepareFaceBackend.eval s
    FaceAssemblyInput B (scale f.val.numVars^111) t (compileTriples F)
      (canonicalFaceRows F) (compiledInstance f) ∧ ProgramBoundedIn B s prepareFaceBackend := by
  let n := f.val.numVars
  let L := f.encode.length
  let r := geometryScale L
  let m := stateBound L
  let W := 2*(m+1)*(2*m+1)
  let F := regularTriples f hn
  let P := compileTriples F
  let xs := canonicalFaceRows F
  let p := compiledInstance f
  let K := markFaceBudget L
  let B := regularBackendBudget L
  let s' := generateBackendReserves.eval s
  have hEq : B = K+256+outputBase+12*r^14+4*(r^97+1)+4*(m+1)+2*W := rfl
  have hK : K ≤ B := by omega
  have hBudget : scale n^129 ≤ B := (markFaceBudget_numeric f).trans hK
  have h125 : 95 ≤ B := by omega
  have hN' : n ≤ L := (Nat.le_succ n).trans (encodeThreeCNF_numVars_succ_le f.val)
  have hScale : scale n ≤ r := by
    change (2*n+1+3)^4 ≤ (2*L+4)^4
    exact Nat.pow_le_pow_left (by omega) _
  have hPeriod : scale n^97+1 ≤ r^97+1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left hScale _) _
  have hCnt : s 94 ≤ r^14 := hCount.trans_le (exhaustiveGeometryBounds_bits f hn).1
  have hCap : scale (s 2)^97+1 ≤ B := by
    rw [hN]
    exact hPeriod.trans (by omega)
  have hW : 2*(stateBound (s 0)+1)*(2*stateBound (s 0)+1) ≤ B := by rw [hL]; exact (show W ≤ B by omega)
  have hGen := generateBackendReserves_correct_bounded B s h125 hCap hW
  have e54 : s' 54 = P.periodLimit := by
    have h : s' 54 = scale (s 2)^97+1 := hGen.1.1
    rwa [hN] at h
  have e50 : s' 50 = 2*(m+1) := by
    have h : s' 50 = 2*(stateBound (s 0)+1) := hGen.1.2.1
    rwa [hL] at h
  have e51 : s' 51 = W := by
    have h : s' 51 = 2*(stateBound (s 0)+1)*(2*stateBound (s 0)+1) := hGen.1.2.2.1
    rwa [hL] at h
  have hFrame (i : ℕ) (hi : BackendReserveKeeps i) : s' i = s i := hGen.1.2.2.2 i hi
  have e92 := hFrame 92 (by decide)
  have e94 := hFrame 94 (by decide)
  have e61 := hFrame 61 (by decide)
  have e45 := hFrame 45 (by decide)
  have hEnd : faceBackendEnd s' ≤ B := by
    unfold faceBackendEnd
    rw [e92,e94,e54,e50,e51]
    change s 92+4*s 94+6*s 94+2*(scale n^97+1)+2*(scale n^97+1)+2*(m+1)+
      2*(m+1)+(outputBase+W)+W+1 ≤ B
    change s 92 ≤ K at hBaseFit
    omega
  have hRows' : FaceRowData s' (s' 92) xs := by
    rw [e92]
    intro i hi
    apply (hRows i hi).frame
    intro j hj
    exact hFrame _ (by unfold BackendReserveKeeps; omega)
  have hD' : DivisorData s' (s' 61) P.divisor := by
    rw [e61]
    intro i hi
    exact (hFrame _ (by unfold BackendReserveKeeps; omega)).trans (hDiv i hi)
  have hDD' : DescriptorData s' (s' 45) (P.divisor.map fun a => (a,1)) := by
    rw [e45]
    intro i hi
    exact (hFrame _ (by unfold BackendReserveKeeps; omega)).trans (hDesc i hi)
  have hS' := program_eval_storeValuesLe s generateBackendReserves (show 1 ≤ B by omega) hS hGen.2
    generateBackendReserves_scanFree
  have h99 : scale n^99 ≤ B :=
    (Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide : 99 ≤ 129)).trans hBudget
  have hV : ∀ x ∈ xs, 2*x.period ≤ B ∧ 2*x.lower ≤ B ∧ 2*x.upper ≤ B := by
    intro x hx
    have h := canonicalFaceRows_bounds F x hx
    exact ⟨h.1.trans h99,h.2.1.trans h99,h.2.2.trans h99⟩
  have hH := compileTriples_histogram_bounds F
  have hFits : ∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger, TermFit B a P.periodLimit (scale n^111) x := by
    intro a ha
    obtain ⟨hp,hfit⟩ := hH.1 a ha
    refine ⟨hp,?_⟩
    intro x hx
    have h := hfit x hx
    exact ⟨h.add_le.trans hBudget,h.mul_le.trans hBudget,h.period_lt,h.sign_le,h.weight_le⟩
  have hTotal : P.divisor.length*(P.signedTerms.length*(scale n^111)) ≤ B :=
    hH.2.trans hBudget
  have hp := compiledInstance_grid_tables f P (regularFormulaPlan f hn)
  have hWords := compiledInstance_tableWords_fit f
  have hb : 95 < s' 92 := e92.symm ▸ hBase
  have hd : 95 < s' 61 := e61.symm ▸ hDivBase
  have hdd : 95 < s' 45 := e45.symm ▸ hDescBase
  have hdEnd : s' 61+P.divisor.length ≤ s' 92+4*s' 94 := by
    rw [e61,e92]
    exact hDivEnd.trans (Nat.le_add_right _ _)
  have hddEnd : s' 45+2*P.divisor.length ≤ s' 92+4*s' 94 := by
    rw [e45,e92]
    exact hDescEnd.trans (Nat.le_add_right _ _)
  have hwFit : (tableWords p).length ≤ s' 50 := e50.symm ▸ hWords.1
  have hsFit : ∀ d ∈ tableWords p, d.size ≤ s' 50 := e50.symm ▸ hWords.2
  have hbFit : p.encode.length ≤ s' 51 := e51.symm ▸ compiledInstance_bits f
  have h := layoutFaceBackend_correct_bounded B (scale n^111) s' P xs p hS'
    hb (e94.trans hCount) hRows' hV (compileTriples_signedTerms_by_faceRows F).symm
    (compileTriples_coefficient_nonnegative F) hp.1 hp.2 hd hdEnd hdd hddEnd hD' hDD'
    ((hFrame 59 (by decide)).trans hDivCount) ((hFrame 46 (by decide)).trans hDescCount)
    hFits hTotal e54 hwFit hsFit hbFit hEnd
  simp only [prepareFaceBackend,eval_seq,programBoundedIn_seq_iff]
  exact ⟨h.1,hGen.2,h.2⟩

theorem runFaceBackend_correct_bounded (B M : ℕ) (s : Store) (P : NumericalPlan)
    (xs : List FaceRow) (p : Instance)
    (h : FaceAssemblyInput B M (prepareFaceBackend.eval s) P xs p)
    (hb : ProgramBoundedIn B s prepareFaceBackend) :
    let t := runFaceBackend.eval s
    t 0 = outputBase ∧ t 1 = p.encode.length ∧ BitsFrom t outputBase p.encode ∧
      ProgramBoundedIn B s runFaceBackend := by
  have hw := faceRowsToBits_correct_bounded B M (prepareFaceBackend.eval s) P xs p h
  simp only [runFaceBackend,eval_seq,programBoundedIn_seq_iff]
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hb,hw.2.2.2⟩

end ExplicitDivision.TheoremOne
