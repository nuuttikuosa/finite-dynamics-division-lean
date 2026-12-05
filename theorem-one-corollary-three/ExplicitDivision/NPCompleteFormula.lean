module

public import Mathlib
public import NPComplete.SAT.ThreeCNFEncoding
public import ExplicitDivision.FormulaCompiler

/-! Interpret each valid input of NPComplete's 3-SAT problem in the already
verified formula-to-plan compiler, using the same order and variable indices. -/

@[expose] public section

namespace ExplicitDivision.NPCompleteFormula

open NPComplete.SAT
open ExplicitDivision.Section3
open ExplicitDivision.Compiler

def literal {n : ℕ} (l : Literal) (h : l.var < n) : Lit n := (⟨l.var, h⟩, l.is_pos)

def clause (f : ValidThreeCNF) (c : ThreeClause) (hc : c ∈ f.val.clauses) :
    List (Lit f.val.numVars) :=
  c.literals.attach.map (fun l => literal l.val (f.property c hc l.val l.property))

def formula (f : ValidThreeCNF) : Formula f.val.numVars :=
  f.val.clauses.attach.map (fun c => clause f c.val c.property)

theorem widthThree (f : ValidThreeCNF) : WidthThree (formula f) := by
  intro cs hcs
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcs
  simp [clause, ThreeClause.literals]

theorem NPCompleteFormula_private_read_literal (a : Literal.Assignment) (l : Literal) {n : ℕ} (h : l.var < n) :
    reads (fun i : Fin n => a i) (literal l h) = l.eval a := by
  cases l <;> rfl

theorem sats_iff (f : ValidThreeCNF) (a : Literal.Assignment) :
    Satisfies (formula f) (fun i => a i) ↔ ThreeCNF.Satisfied a f.val := by
  have hc (c : ThreeClause) (h : c ∈ f.val.clauses) :
      (∃ l ∈ clause f c h, reads (fun i => a i) l = true) ↔ c.Satisfied a := by
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨⟨l, hl⟩, _, rfl⟩ := List.mem_map.mp hx
      rw [NPCompleteFormula_private_read_literal] at hv
      simp only [ThreeClause.literals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h1 | h2 | h3
      · exact Or.inl (h1 ▸ hv)
      · exact Or.inr (Or.inl (h2 ▸ hv))
      · exact Or.inr (Or.inr (h3 ▸ hv))
    · intro hv
      rcases hv with h1 | h2 | h3
      · exact ⟨_, List.mem_map.mpr ⟨⟨c.l1, by simp [ThreeClause.literals]⟩,
          List.mem_attach _ _, rfl⟩, (NPCompleteFormula_private_read_literal a _ _).trans h1⟩
      · exact ⟨_, List.mem_map.mpr ⟨⟨c.l2, by simp [ThreeClause.literals]⟩,
          List.mem_attach _ _, rfl⟩, (NPCompleteFormula_private_read_literal a _ _).trans h2⟩
      · exact ⟨_, List.mem_map.mpr ⟨⟨c.l3, by simp [ThreeClause.literals]⟩,
          List.mem_attach _ _, rfl⟩, (NPCompleteFormula_private_read_literal a _ _).trans h3⟩
  constructor
  · intro hs c h
    exact (hc c h).mp (hs _ (List.mem_map.mpr ⟨⟨c, h⟩, List.mem_attach _ _, rfl⟩))
  · intro hs c h
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp h
    exact (hc d.val d.property).mpr (hs d.val d.property)

theorem formulaSat_iff (f : ValidThreeCNF) :
    (∃ a, Satisfies (formula f) a) ↔ ThreeSAT f.val := by
  constructor
  · rintro ⟨a, ha⟩
    let extended : Literal.Assignment :=
      fun i => if h : i < f.val.numVars then a ⟨i, h⟩ else false
    have h : (fun i : Fin f.val.numVars => extended i) = a := by
      funext i
      simp [extended, i.isLt]
    exact ⟨extended, (sats_iff f extended).mp (h.symm ▸ ha)⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun i => a i, (sats_iff f a).mpr ha⟩

theorem specification_correct (f : ValidThreeCNF) :
    ((compileFormula (formula f)).write).1.Divides ((compileFormula (formula f)).write).2
      ↔ ThreeSAT f.val :=
  (compileFormula_correct (formula f) (widthThree f)).trans (formulaSat_iff f)

end ExplicitDivision.NPCompleteFormula

