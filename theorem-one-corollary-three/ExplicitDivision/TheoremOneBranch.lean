module

public import Mathlib
public import ExplicitDivision.EmptyFormulaProducer
public import NPComplete.RAMToTM.Generic.Api.BoundedInMono

/-! Dispatch on the first bit of the unary variable count. A one-iteration
guard ensures that each branch is bounded only on the inputs it executes. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT NPComplete.BitEncoding
open Section3 Section33 Compiler

theorem VerifiedTableProducer.publishSpecification {p : Program} {B : ℕ → ℕ}
    {q : Polynomial ℕ} (h : VerifiedTableProducer p B q) (f : ValidThreeCNF) :
    let tables := (compileFormula (NPCompleteFormula.formula f)).write
    let bits := tables.1.encode ++ tables.2.encode
    let s := p.eval (bitInputStore f.encode)
    s 0 = outputBase ∧ s 1 = bits.length ∧ BitsFrom s outputBase bits :=
  h.publish f

theorem encodedFormula_firstBit (f : ValidThreeCNF) :
    bitInputStore f.encode 1 = if f.val.numVars = 0 then 1 else 0 := by
  have hl : 0 < f.encode.length := by
    simp [ValidThreeCNF.encode_eq, encodeThreeCNF_eq, NPComplete.BitEncoding.encodeNat_length]
  rw [show (1 : ℕ) = 0+1 by decide, bitInputStore_succ_of_lt _ _ hl]
  have he : f.encode = NPComplete.BitEncoding.encodeNat f.val.numVars ++
      (NPComplete.BitEncoding.encodeNat f.val.clauses.length ++ f.val.clauses.flatMap encodeThreeClause) := by
    simp [ValidThreeCNF.encode_eq,encodeThreeCNF_eq]
  have h0 : 0 < (NPComplete.BitEncoding.encodeNat f.val.numVars).length := by
    rw [NPComplete.BitEncoding.encodeNat_length]
    omega
  have hv : f.encode[0] = decide (f.val.numVars = 0) := by
    rw [List.getElem_of_eq he,List.getElem_append_left h0,encodeNat_getElem]
    simp [eq_comm]
  simp [hv]

def theoremOneProgramWith (regular : Program) : Program :=
  .ifNZ (.reg 1) (.forN (.reg 1) emitEmptyConjunction)
    (.forN (.sub (.const 1) (.reg 1)) regular)

theorem theoremOneProgramWith_verified (regular : Program) (B : ℕ → ℕ)
    (q : Polynomial ℕ) (hscan : ScanFree regular)
    (hB : ∀ L, 256+L ≤ B L) (hq : ∀ L, B L ≤ q.eval L)
    (hreg : ∀ f : ValidThreeCNF, 0 < f.val.numVars →
      let t := regular.eval (bitInputStore f.encode)
      t 0 = outputBase ∧ t 1 = (compiledInstance f).encode.length ∧
        BitsFrom t outputBase (compiledInstance f).encode ∧
        ProgramBoundedIn (B f.encode.length) (bitInputStore f.encode) regular) :
    VerifiedTableProducer (theoremOneProgramWith regular) B q := by
  have h (f : ValidThreeCNF) :
      let s := bitInputStore f.encode
      let p := theoremOneProgramWith regular
      let t := p.eval s
      (t 0 = outputBase ∧ t 1 = (compiledInstance f).encode.length ∧
        BitsFrom t outputBase (compiledInstance f).encode) ∧
        ProgramBoundedIn (B f.encode.length) s p := by
    let s := bitInputStore f.encode
    let b := B f.encode.length
    let p := theoremOneProgramWith regular
    have hb : 256+f.encode.length ≤ b := hB _
    have hgate (m : ℕ) (hm : m ≤ 1) (r : Program) (e : Expr)
        (he : e.eval s = m) (heb : ExprBoundedIn b s e)
        (hr : m = 1 → ProgramBoundedIn b s r) :
        ProgramBoundedIn b s (.forN e r) := by
      refine ⟨heb,?_⟩
      intro i hi
      rw [he] at hi
      have hi' : i = 0 := by omega
      have hm' : m = 1 := by omega
      subst i
      simpa only [loopEval_zero] using hr hm'
    have hg₁ : ExprBoundedIn b s (.reg 1) := show 1 ≤ b by omega
    have hg₀ : ExprBoundedIn b s (.sub (.const 1) (.reg 1)) := ⟨hg₁,hg₁,hg₁⟩
    by_cases hz : f.val.numVars = 0
    · have hbit : s 1 = 1 := by simpa [hz] using encodedFormula_firstBit f
      have he := emitEmptyConjunction_onInput f hz
      have hf : ProgramBoundedIn b s emitEmptyConjunction :=
        programBoundedIn_mono _ hb he.2.2.2
      have hjoin : p.eval s = emitEmptyConjunction.eval s := by
        simp [p,theoremOneProgramWith,Program.eval,Expr.eval,hbit,loopEval_succ,loopEval_zero]
      refine ⟨?_,⟨hg₁,hgate 1 (by decide) _ _ hbit hg₁ (fun _ => hf),
        hgate 0 (by decide) _ _ (by simp [Expr.eval,hbit]) hg₀ (by intro hfalse; omega)⟩⟩
      rw [hjoin]
      exact ⟨he.1,he.2.1,he.2.2.1⟩
    · have hbit : s 1 = 0 := by simpa [hz] using encodedFormula_firstBit f
      have he := hreg f (Nat.pos_of_ne_zero hz)
      have hjoin : p.eval s = regular.eval s := by
        simp [p,theoremOneProgramWith,Program.eval,Expr.eval,hbit,loopEval_succ,loopEval_zero]
      refine ⟨?_,⟨hg₁,hgate 0 (by decide) _ _ hbit hg₁ (by intro hfalse; omega),
        hgate 1 (by decide) _ _ (by simp [Expr.eval,hbit]) hg₀ (fun _ => he.2.2.2)⟩⟩
      rw [hjoin]
      exact ⟨he.1,he.2.1,he.2.2.1⟩
  exact ⟨⟨emitEmptyConjunction_scanFree,hscan⟩,hq,fun f => (h f).2,fun f => (h f).1⟩

end ExplicitDivision.TheoremOne
