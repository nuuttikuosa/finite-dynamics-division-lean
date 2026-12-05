module

public import Mathlib
public import ExplicitDivision.CompilerBounds
public import ExplicitDivision.Section33Writer

@[expose] public section

namespace ExplicitDivision.Compiler

open Section3 Section33 FinitePermutation

def FormulaCompiler_private_divisorPeriods (u g : ℕ) (primes : Array ℕ) : List ℕ :=
  (Enumeration.fin (Dimension g)).option.values.map (fun j =>
    j.elim 2 (fun k => axisProduct (u := u) primes ((axisNumber g).symm k)))

def FormulaCompiler_private_signedTerm (primes : Array ℕ) (sites : List (Node u g)) (ms : List (Mark u g))
    (p : Bool × RawFace u g) : ℕ × ℤ :=
  let bounds := intervalBounds primes sites ms p.2
  ((if p.1 then 2 else 1) * faceLength primes p.2,
    zeroMultiplier 2 (freeCount p.2) bounds.1 bounds.2 p.1)

/-- The executable arithmetic plan for the normalized formula. -/
def compileTriples {n : ℕ} (F : List (Triple n)) : NumericalPlan :=
  let u := alphabetSize n
  let g := digitCount n
  let a := standardAddresses n
  let primes := primeTable u g
  let sites := activeNodes a
  let ms := marks a primes sites F
  { divisor := FormulaCompiler_private_divisorPeriods u g primes
    signedTerms := (Enumeration.bool.product (rawFaceEnumeration u g)).values.map
      (FormulaCompiler_private_signedTerm primes sites ms)
    periodLimit := scale n ^ 97 + 1 }

theorem compileTriples_divisor {n : ℕ} (F : List (Triple n)) :
    (compileTriples F).divisor.Perm (gridPlan (standardIntervals F) (scale n ^ 97 + 1)).divisor := by
  let E := (Enumeration.fin (Dimension (digitCount n))).option
  let G := standardGrid n
  let p := primeTable (alphabetSize n) (digitCount n)
  have h : ∀ i : Option (Fin (Dimension (digitCount n))),
      i.elim 2 (fun k => axisProduct (u := alphabetSize n) p ((axisNumber _).symm k)) =
        G.divisorLength i := by
    intro i
    cases i with
    | none => rfl
    | some j =>
      have he := axisProduct_correct (standardAddresses n) ((axisNumber _).symm j)
      change axisProduct (u := alphabetSize n) p ((axisNumber _).symm j) =
        (standardAddresses n).primeGrid.axisLength j
      simpa only [Equiv.apply_symm_apply] using he
  change (E.values.map (fun i => i.elim 2
    (fun k => axisProduct (u := alphabetSize n) p ((axisNumber _).symm k)))).Perm
      ((Finset.univ : Finset _).toList.map G.divisorLength)
  have he := List.map_congr_left (l := E.values) (fun i _ => h i)
  rw [he]
  exact E.perm_univ.map G.divisorLength

theorem compileTriples_terms {n : ℕ} (F : List (Triple n)) :
    (compileTriples F).signedTerms.Perm (gridPlan (standardIntervals F) (scale n ^ 97 + 1)).signedTerms := by
  let u := alphabetSize n
  let g := digitCount n
  let a := standardAddresses n
  let p := primeTable u g
  let sites := activeNodes a
  let ms := marks a p sites F
  let E := Enumeration.bool.product (rawFaceEnumeration u g)
  let e := (Equiv.refl Bool).prodCongr (faceIso a)
  let T (t : a.primeGrid.TaggedFace) :=
    (a.primeGrid.period t, zeroMultiplier a.primeGrid.marker (a.primeGrid.freeCount t.2)
      ((standardIntervals F).lower t.2) ((standardIntervals F).upper t.2) t.1)
  have h (t : Bool × RawFace u g) : FormulaCompiler_private_signedTerm p sites ms t = T (e t) := by
    have hb := intervalBounds_correct a F t.2
    have hf := freeCount_correct a t.2
    have hd := faceLength_correct a t.2
    change faceLength p t.2 = _ at hd
    change intervalBounds p sites ms t.2 = _ at hb
    simp only [FormulaCompiler_private_signedTerm, hb, hf, hd]
    rfl
  change (E.values.map (FormulaCompiler_private_signedTerm p sites ms)).Perm ((Finset.univ : Finset _).toList.map T)
  have he : E.values.map (FormulaCompiler_private_signedTerm p sites ms) = (E.transport e).values.map T := by
    change E.values.map (FormulaCompiler_private_signedTerm p sites ms) = (E.values.map e).map T
    rw [List.map_map]
    exact List.map_congr_left (fun t _ => h t)
  rw [he]
  exact (E.transport e).perm_univ.map T

theorem compileTriples_coefficient {n : ℕ} (F : List (Triple n)) (d : ℕ) :
    (compileTriples F).coefficient d = (standardIntervals F).signedTarget d := by
  let P := compileTriples F
  let Q := gridPlan (standardIntervals F) (scale n ^ 97 + 1)
  have ht := compileTriples_terms F
  have ha := compileTriples_divisor F
  have h (a : ℕ) : (P.signedTerms.map (fun t => (pairCoeff a t.1 d : ℤ) * t.2)).sum =
      (Q.signedTerms.map (fun t => (pairCoeff a t.1 d : ℤ) * t.2)).sum :=
    (ht.map _).sum_eq
  calc
    P.coefficient d = (P.divisor.map fun a =>
      (Q.signedTerms.map fun t => (pairCoeff a t.1 d : ℤ) * t.2).sum).sum := by simp only [NumericalPlan.coefficient, h]
    _ = Q.coefficient d := (ha.map _).sum_eq
    _ = _ := gridPlan_coefficient _ _ d

theorem FormulaCompiler_private_positives_of_bag_zero (xs : List ℕ) (h : cycleBag xs 0 = 0) :
    ∀ d ∈ xs, 0 < d := by
  intro d hd
  by_contra hn
  have hz : d = 0 := by omega
  subst d
  rw [cycleBag_apply, List.count_eq_zero] at h
  exact h hd

theorem compileTriples_iso {n : ℕ} (F : List (Triple n)) :
    Nonempty (Iso (writeCycles_asPermutation (compileTriples F).divisor) (standardGrid n).divisorPerm) ∧
    Nonempty (Iso (writeCycles_asPermutation (compileTriples F).targetCycles) (standardIntervals F).targetPerm) := by
  let P := compileTriples F
  let Q := gridPlan (standardIntervals F) (scale n ^ 97 + 1)
  have hd : cycleBag P.divisor = (standardGrid n).divisor := by
    rw [← gridPlan_divisor_bag (standardIntervals F) (scale n ^ 97 + 1)]
    ext k
    simp only [cycleBag_apply]
    exact (compileTriples_divisor F).count_eq k
  have ht : P.targetCycles = Q.targetCycles := by
    unfold NumericalPlan.targetCycles
    have hc : (fun d => (P.coefficient d).toNat) = (fun d => (Q.coefficient d).toNat) := by
      funext d
      rw [compileTriples_coefficient F d, gridPlan_coefficient]
    have hlim : P.periodLimit = Q.periodLimit := rfl
    rw [hc, hlim]
  refine ⟨writeCycles_correct _ (FormulaCompiler_private_positives_of_bag_zero _ ?_) _ hd, ?_⟩
  · rw [hd, PrimeGrid.divisor_zero_length]
  · change Nonempty (Iso (writeCycles_asPermutation P.targetCycles) _)
    rw [ht]
    exact (standard_writer_iso n F).2

/-- Fixed instances use the published cycle lists. Other inputs use the grid. -/
inductive FormulaPlan where
  | fixed (divisor target : List ℕ)
  | grid (plan : NumericalPlan)

def FormulaPlan.cycleLists : FormulaPlan → List ℕ × List ℕ
  | .fixed a b => (a, b)
  | .grid p => (p.divisor, p.targetCycles)

def compileFormula {n : ℕ} (F : Formula n) : FormulaPlan :=
  if he : [] ∈ F then .fixed [2,3] [2,6,6,6]
  else
    let extended := addUnused F
    if hn : extended = [] then .fixed [2] [2]
    else
      have h := no_nonempty_clause_without_variables hn
        (fun h => he ((addUnused_empty_iff F).mp h))
      .grid (compileTriples (extended.map (pad (fallback h))))

def FormulaPlan.write (p : FormulaPlan) : SuccessorTable × SuccessorTable :=
  (writeCycles p.cycleLists.1, writeCycles p.cycleLists.2)

theorem FormulaCompiler_private_bag_singletons (d : ℕ) :
    cycleBag [d] = cycle d := by simp [cycleBag]

theorem FormulaCompiler_private_bag_236 (d : ℕ) :
    cycleBag [2,6,6,6] d = (cycle 2 + Finsupp.single 6 3 : CycleSum ℕ) d := by
  simp only [cycleBag, cycle, Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
  by_cases h : 6 = d <;> simp [h]

/-- The compiler refines the proved combinatorial reduction for every input. -/
theorem compileFormula_iso {n : ℕ} (F : Formula n) :
    let lists := (compileFormula F).cycleLists
    Nonempty (Iso (writeCycles_asPermutation lists.1) (reduce F).A) ∧
    Nonempty (Iso (writeCycles_asPermutation lists.2) (reduce F).B) := by
  classical
  by_cases he : [] ∈ F
  · simp only [compileFormula, reduce, he, dite_true, FormulaPlan.cycleLists, emptyClause,
      emptyClauseA, emptyClauseB]
    refine ⟨writeCycles_correct _ (by intro d h; simp at h; omega) _ (by simp [cycleBag]),
      writeCycles_correct _ (by intro d h; simp at h; omega) _ ?_⟩
    ext d
    exact FormulaCompiler_private_bag_236 d
  by_cases hn : addUnused F = []
  · simp only [compileFormula, reduce, he, hn, dite_true, dite_false, FormulaPlan.cycleLists,
      emptyConjunction, emptyConjunctionA, emptyConjunctionB]
    exact ⟨writeCycles_correct _ (by intro d h; simp at h; subst d; decide) _
      (FormulaCompiler_private_bag_singletons 2), writeCycles_correct _ (by intro d h; simp at h; subst d; decide) _
      (FormulaCompiler_private_bag_singletons 2)⟩
  · simp only [compileFormula, reduce, he, hn, dite_false, FormulaPlan.cycleLists, fromTriples]
    exact compileTriples_iso _

theorem compileFormula_correct {n : ℕ} (F : Formula n) (hw : WidthThree F) :
    ((compileFormula F).write).1.Divides ((compileFormula F).write).2 ↔ ∃ b, Satisfies F b := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := compileFormula_iso F
  rw [FormulaPlan.write, writtenTables_divide_iff _ _ _ _ (reduce F).A_nonempty a b]
  exact ⟨fun ⟨C⟩ => ⟨(satQuotientEquiv F hw).symm C |>.val,
    ((satQuotientEquiv F hw).symm C).2⟩,
    fun ⟨assignment, h⟩ => ⟨satQuotientEquiv F hw ⟨assignment, h⟩⟩⟩

theorem compileFormula_cycle_restrictions {n : ℕ} (F : Formula n) :
    let lists := (compileFormula F).cycleLists
    CycleRestrictions (writeCycles_asPermutation lists.1).cycles
      (writeCycles_asPermutation lists.2).cycles := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := compileFormula_iso F
  dsimp only
  rw [cycles_iso a, cycles_iso b]
  exact reduction_cycle_restrictions F

end ExplicitDivision.Compiler
