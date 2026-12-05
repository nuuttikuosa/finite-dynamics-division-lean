module

public import Mathlib
public import ExplicitDivision.Section3Intervals
public import ExplicitDivision.Section3Empty

/-! The complete counting bijections of Section 3, before the size analysis. -/

@[expose] public section

namespace ExplicitDivision.Section3

open FinitePermutation

noncomputable abbrev standardGrid (n : ℕ) := (standardAddresses n).primeGrid

noncomputable def standardIntervals {n : ℕ} (F : List (Triple n)) : (standardGrid n).Intervals :=
  (standardAddresses n).intervals F

theorem standard_half_feasible {n : ℕ} (F : List (Triple n)) :
    (standardIntervals F).Feasible (standardAddresses n).halfArray :=
  (standardAddresses n).half_feasible F

theorem standard_dimension (n : ℕ) : 2 ≤ Dimension (digitCount n) := by
  have := (digitCount_spec n).1
  dsimp [Dimension]
  omega

theorem standard_active {n : ℕ} (hn : 0 < n) (F : List (Triple n)) :
    ∃ v, 0 < (standardIntervals F).capacity v := by
  let a := standardAddresses n
  let l : Lit n := (⟨0, hn⟩, true)
  let v := a.root 0 l
  refine ⟨a.site v, ?_⟩
  change 0 < a.capacity (a.site.symm (a.site v))
  rw [Equiv.symm_apply_apply, a.capacity_on ⟨l, a.root_copy 0 l⟩]
  decide

noncomputable def normalizedAssignmentArrayEquiv {n : ℕ} (F : List (Triple n)) :
    {b : Assignment n // TripleSat F b} ≃
      {x : (standardGrid n).Site → ℕ // (standardIntervals F).Feasible (fun v => x v)} :=
  (standardAddresses n).satisfyingFeasibleEquiv F

noncomputable def normalizedArrayQuotientEquiv {n : ℕ} (F : List (Triple n)) :
    {x : (standardGrid n).Site → ℕ // (standardIntervals F).Feasible (fun v => x v)} ≃
      QuotientClasses (standardGrid n).divisorPerm (standardIntervals F).targetPerm :=
  (standardIntervals F).arrayQuotientClassEquiv (standard_dimension n)
    ⟨(standardAddresses n).halfArray, standard_half_feasible F⟩

/-- Types of integral arrays and quotient classes for the constructed pair.
The empty cases use an array on zero sites, with a contradictory constraint
for an empty clause and no constraint for the empty conjunction. -/
structure Reduction where
  A : FinitePermutation
  B : FinitePermutation
  Cell : Type
  Feasible : (Cell → ℕ) → Prop
  arrayEquiv : {x : Cell → ℕ // Feasible x} ≃ QuotientClasses A B
  A_nonempty : Nonempty A.State
  B_nonempty : Nonempty B.State

noncomputable def fromTriples {n : ℕ} (F : List (Triple n)) (hn : 0 < n) : Reduction where
  A := (standardGrid n).divisorPerm
  B := (standardIntervals F).targetPerm
  Cell := (standardGrid n).Site
  Feasible x := (standardIntervals F).Feasible (fun v => x v)
  arrayEquiv := normalizedArrayQuotientEquiv F
  A_nonempty := (standardGrid n).divisorPerm_nonempty
  B_nonempty := (standardIntervals F).targetPerm_nonempty
    ⟨(standardAddresses n).halfArray, standard_half_feasible F⟩ (standard_active hn F)

noncomputable def emptyClause : Reduction where
  A := emptyClauseA
  B := emptyClauseB
  Cell := Fin 0
  Feasible _ := False
  arrayEquiv := {
    toFun := fun x => x.2.elim
    invFun := fun C => (emptyClause_no_quotient C).elim
    left_inv := fun x => x.2.elim
    right_inv := fun C => (emptyClause_no_quotient C).elim }
  A_nonempty := ofCycles_nonempty _ (by decide : 0 < 2) (by simp [cycle])
  B_nonempty := ofCycles_nonempty _ (by decide : 0 < 2) (by simp [cycle])

noncomputable def emptyConjunction : Reduction where
  A := emptyConjunctionA
  B := emptyConjunctionB
  Cell := Fin 0
  Feasible _ := True
  arrayEquiv := {
    toFun := fun _ => emptyConjunctionQuotient
    invFun := fun _ => ⟨Fin.elim0, trivial⟩
    left_inv := fun _ => Subtype.ext (funext (fun v => Fin.elim0 v))
    right_inv := fun C => (emptyConjunction_unique C).symm }
  A_nonempty := ofCycles_nonempty _ (by decide : 0 < 2) (by simp [cycle])
  B_nonempty := ofCycles_nonempty _ (by decide : 0 < 2) (by simp [cycle])

abbrev Reduction.Arrays (R : Reduction) := {x : R.Cell → ℕ // R.Feasible x}

def fallback {n : ℕ} (hn : 0 < n) : Lit n := (⟨0, hn⟩, true)

noncomputable def reduce {n : ℕ} (F : Formula n) : Reduction := by
  classical
  exact if he : [] ∈ F then emptyClause
    else if hnil : addUnused F = [] then emptyConjunction
    else
      have hn : 0 < n := no_nonempty_clause_without_variables hnil (fun h => he ((addUnused_empty_iff F).mp h))
      fromTriples ((addUnused F).map (pad (fallback hn))) hn

/-- All assignments of the original formula, including choices of explicitly
listed unused variables, correspond bijectively to the integral arrays. -/
noncomputable def satArrayEquiv {n : ℕ} (F : Formula n) (hw : WidthThree F) :
    {b : Assignment n // Satisfies F b} ≃ (reduce F).Arrays := by
  classical
  by_cases he : [] ∈ F
  · have hn (a : {b : Assignment n // Satisfies F b}) : False := by
      obtain ⟨l, hl, _⟩ := a.2 [] he
      simp at hl
    simp only [reduce, he, dite_true]
    exact {
      toFun := fun a => (hn a).elim
      invFun := fun x => x.2.elim
      left_inv := fun a => (hn a).elim
      right_inv := fun x => x.2.elim }
  · by_cases hnil : addUnused F = []
    · have hF : F = [] := by
        cases F with
        | nil => rfl
        | cons c cs =>
          have hc : c ∈ addUnused (c :: cs) := List.mem_append_left _ (by simp)
          simp [hnil] at hc
      have hn := no_variables_of_addUnused_nil F hnil
      simp only [reduce, he, hnil, dite_true, dite_false]
      subst n
      change {b : Assignment 0 // Satisfies F b} ≃ {x : Fin 0 → ℕ // True}
      exact {
        toFun := fun _ => ⟨Fin.elim0, trivial⟩
        invFun := fun _ => ⟨Fin.elim0, by simp [Satisfies, hF]⟩
        left_inv := fun _ => Subtype.ext (funext (fun v => Fin.elim0 v))
        right_inv := fun _ => Subtype.ext (funext (fun v => Fin.elim0 v)) }
    · have hne : [] ∉ addUnused F := fun h => he ((addUnused_empty_iff F).mp h)
      have hn := no_nonempty_clause_without_variables hnil hne
      simp only [reduce, he, hnil, dite_false]
      let F' := (addUnused F).map (pad (fallback hn))
      let S : {b : Assignment n // Satisfies F b} ≃ {b : Assignment n // TripleSat F' b} :=
        assignmentEquiv fun b => ((pad_sat (fallback hn) hne (addUnused_width hw) b).trans
          (addUnused_sat F b)).symm
      exact S.trans (normalizedAssignmentArrayEquiv F')

/-- The transformation preserves the exact number of solutions. The right
side is the full subtype of finite permutation isomorphism classes. -/
noncomputable def satQuotientEquiv {n : ℕ} (F : Formula n) (hw : WidthThree F) :
    {b : Assignment n // Satisfies F b} ≃ QuotientClasses (reduce F).A (reduce F).B :=
  (satArrayEquiv F hw).trans (reduce F).arrayEquiv

/-- Every solution by an arbitrary finite dynamical map is a permutation. -/
theorem resulting_map_bijective {n : ℕ} (F : Formula n)
    {S : Type*} [Finite S] (f : S → S)
    (e : (reduce F).A.State × S ≃ (reduce F).B.State)
    (he : ∀ p : (reduce F).A.State × S,
      e ((reduce F).A.next p.1, f p.2) = (reduce F).B.next (e p)) :
    Function.Bijective f :=
  finite_map_bijective_of_product (reduce F).A_nonempty f e he

end ExplicitDivision.Section3
