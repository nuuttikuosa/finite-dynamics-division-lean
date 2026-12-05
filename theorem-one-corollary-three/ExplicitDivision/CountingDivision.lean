module

public import Mathlib
public import ExplicitDivision.TheoremOneComplete
public import ExplicitDivision.CountingComplexity

/-! The many-one compiler also preserves the full quotient count.
The target domain carries the permutation hypothesis of Corollary 3. -/

@[expose] public section

namespace ExplicitDivision.Counting

open NPComplete.SAT NPComplete.CookLevin
open Section3 Section33 Compiler FinitePermutation TheoremOne

def IsPermutation (T : SuccessorTable) : Prop := Function.Bijective T.next

abbrev PermutationInstance := { p : Instance // IsPermutation p.A ∧ IsPermutation p.B }

def PermutationInstance.encode (p : PermutationInstance) : List Bool := p.val.encode

noncomputable def asPermutation (T : SuccessorTable) (h : IsPermutation T) :
    FinitePermutation := ⟨T.State,Equiv.ofBijective T.next h⟩

noncomputable def PermutationInstance.divisor (p : PermutationInstance) : FinitePermutation :=
  asPermutation p.val.A p.property.1

noncomputable def PermutationInstance.target (p : PermutationInstance) : FinitePermutation :=
  asPermutation p.val.B p.property.2

def extendAssignment {n : ℕ} (a : Fin n → Bool) : Literal.Assignment :=
  fun i => if h : i < n then a ⟨i,h⟩ else false

abbrev SatAssignments (f : ValidThreeCNF) :=
  { a : Fin f.val.numVars → Bool // ThreeCNF.Satisfied (extendAssignment a) f.val }

noncomputable def countThreeSAT (f : ValidThreeCNF) : ℕ := Nat.card (SatAssignments f)

noncomputable def countPermutationQuotients (p : PermutationInstance) : ℕ :=
  Nat.card (QuotientClasses p.divisor p.target)

theorem writeCycles_isPermutation (ds : List ℕ) : IsPermutation (writeCycles ds) := by
  change Function.Bijective (writeCycles ds).next
  have he : (writeCycles ds).next = (writeCycles_asPermutation ds).next := by
    funext i
    exact (writeCycles_next_eq ds i).symm
  rw [he]
  exact (writeCycles_asPermutation ds).next.bijective

noncomputable def writtenPermutationIso (ds : List ℕ) (h : IsPermutation (writeCycles ds)) :
    Iso (asPermutation (writeCycles ds) h) (writeCycles_asPermutation ds) where
  equiv := Equiv.refl _
  commute i := (writeCycles_next_eq ds i).symm

theorem compiledInstance_isPermutation (f : ValidThreeCNF) :
    IsPermutation (compiledInstance f).A ∧ IsPermutation (compiledInstance f).B := by
  let ls := (compileFormula (NPCompleteFormula.formula f)).cycleLists
  exact ⟨writeCycles_isPermutation ls.1,writeCycles_isPermutation ls.2⟩

def compiledPermutationInstance (f : ValidThreeCNF) : PermutationInstance :=
  ⟨compiledInstance f,compiledInstance_isPermutation f⟩

theorem compiledPermutation_encoding (f : ValidThreeCNF) :
    (compiledPermutationInstance f).encode = (compiledInstance f).encode := rfl

noncomputable def satisfyingFormulaEquiv (f : ValidThreeCNF) :
    SatAssignments f ≃
      { a : Assignment f.val.numVars // Satisfies (NPCompleteFormula.formula f) a } := by
  have h (a : Assignment f.val.numVars) : (fun i : Fin f.val.numVars => extendAssignment a i.val) = a := by
    funext i
    simp [extendAssignment,i.isLt]
  apply assignmentEquiv
  intro a
  simpa only [h a] using (NPCompleteFormula.sats_iff f (extendAssignment a)).symm

def quotientClassesCongr {A B A' B' : FinitePermutation}
    (hA : classOf A = classOf A') (hB : classOf B = classOf B') :
    QuotientClasses A B ≃ QuotientClasses A' B' where
  toFun x := ⟨x.val,by rw [← hA,← hB]; exact x.property⟩
  invFun x := ⟨x.val,by rw [hA,hB]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def compiledPermutationEquiv (f : ValidThreeCNF) :
    let F := NPCompleteFormula.formula f
    QuotientClasses (reduce F).A (reduce F).B ≃
      QuotientClasses (compiledPermutationInstance f).divisor (compiledPermutationInstance f).target := by
  intro F
  let ls := (compileFormula F).cycleLists
  let a := Classical.choice (compileFormula_iso F).1
  let b := Classical.choice (compileFormula_iso F).2
  let ia := (writtenPermutationIso ls.1 (compiledInstance_isPermutation f).1).trans a
  let ib := (writtenPermutationIso ls.2 (compiledInstance_isPermutation f).2).trans b
  exact quotientClassesCongr ((classOf_eq_iff _ _).mpr ⟨ia.symm⟩)
    ((classOf_eq_iff _ _).mpr ⟨ib.symm⟩)

noncomputable def assignmentToWrittenQuotient (f : ValidThreeCNF) :
    SatAssignments f ≃ QuotientClasses (compiledPermutationInstance f).divisor
      (compiledPermutationInstance f).target :=
  (satisfyingFormulaEquiv f).trans <|
    (satQuotientEquiv _ (NPCompleteFormula.widthThree f)).trans (compiledPermutationEquiv f)

theorem writtenQuotient_count_eq (f : ValidThreeCNF) :
    countThreeSAT f = countPermutationQuotients (compiledPermutationInstance f) :=
  Nat.card_congr (assignmentToWrittenQuotient f)

noncomputable def threeSAT_parsimoniousDivision :
    ParsimoniousReduction ValidThreeCNF.encode PermutationInstance.encode
      countThreeSAT countPermutationQuotients where
  map := compiledPermutationInstance
  computable := by
    have H := explicitDivision_threeSAT_reduction.computable
    change Nonempty (TM0ComputableInPolyTime ValidThreeCNF.encode Instance.encode compiledInstance) at H
    obtain ⟨M⟩ := H
    exact ⟨{ toTM0ComputableAux := M.toTM0ComputableAux
             time := M.time
             outputsFun := M.outputsFun }⟩
  count_eq := writtenQuotient_count_eq

end ExplicitDivision.Counting
