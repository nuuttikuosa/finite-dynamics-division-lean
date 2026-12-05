module

public import Mathlib
public import ExplicitDivision.CountingVerifier
public import NPComplete.CookLevin.ToThreeCNF.Basic

/-! Two properties the standard decision reduction does not supply:
a counterexample to its split-tail being parsimonious, and a uniquely
extendible local replacement. -/

@[expose] public section

namespace ExplicitDivision.Counting

open NPComplete.SAT NPComplete.CookLevin
open Section3 Section33 Compiler FinitePermutation TheoremOne

theorem compiledPermutation_cycle_restrictions (f : ValidThreeCNF) :
    CycleRestrictions (compiledPermutationInstance f).divisor.cycles
      (compiledPermutationInstance f).target.cycles := by
  let F := NPCompleteFormula.formula f
  let ls := (compileFormula F).cycleLists
  obtain ⟨⟨a⟩,⟨b⟩⟩ := compileFormula_iso F
  let ia := (writtenPermutationIso ls.1 (compiledInstance_isPermutation f).1).trans a
  let ib := (writtenPermutationIso ls.2 (compiledInstance_isPermutation f).2).trans b
  have ha : (compiledPermutationInstance f).divisor.cycles = (reduce F).A.cycles := cycles_iso ia
  have hb : (compiledPermutationInstance f).target.cycles = (reduce F).B.cycles := cycles_iso ib
  rw [ha,hb]
  exact reduction_cycle_restrictions F

theorem parsimonious_output_restrictions (f : ValidThreeCNF) :
    let p := threeSAT_parsimoniousDivision.map f
    CycleRestrictions p.divisor.cycles p.target.cycles ∧
      Nonempty (QuotientClasses p.divisor (sumPermutation p.target p.target)) :=
  ⟨compiledPermutation_cycle_restrictions f,compiledPermutation_divides_double f⟩

/-- Setting the four original literals to true leaves the fresh split variable free. -/
theorem splitFour_nonunique :
    let c := (clauseToThree 4 [.pos 0,.pos 1,.pos 2,.pos 3]).1
    let a : Literal.Assignment := fun i => decide (i < 4)
    let b : Literal.Assignment := fun i => decide (i < 5)
    (∀ i < 4, a i = b i) ∧ a 4 ≠ b 4 ∧
      (∀ k ∈ c, k.Satisfied a) ∧ (∀ k ∈ c, k.Satisfied b) := by
  dsimp only
  constructor
  · intro i hi
    simp [hi,show i < 5 by omega]
  · simp [clauseToThree,splitTail,ThreeClause.Satisfied,Literal.eval]

def negateLiteral : Literal → Literal
  | .pos i => .neg i
  | .neg i => .pos i

@[simp] theorem eval_negateLiteral (a : Literal.Assignment) (x : Literal) :
    (negateLiteral x).eval a = !(x.eval a) := by
  cases x <;> simp [negateLiteral,Literal.eval]

/-- Three clauses enforce that the output variable equals the disjunction. -/
def orGate3 (x y : Literal) (z : ℕ) : List ThreeClause :=
  [⟨negateLiteral x,.pos z,.pos z⟩,
   ⟨negateLiteral y,.pos z,.pos z⟩,
   ⟨x,y,.neg z⟩]

theorem orGate3_correct (a : Literal.Assignment) (x y : Literal) (z : ℕ) :
    (∀ c ∈ orGate3 x y z, c.Satisfied a) ↔ a z = (x.eval a || y.eval a) := by
  have hp : (Literal.pos z).eval a = a z := rfl
  have hn : (Literal.neg z).eval a = !(a z) := rfl
  simp only [orGate3,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,
    ThreeClause.Satisfied,eval_negateLiteral,hp,hn]
  cases hx : x.eval a <;> cases hy : y.eval a <;> cases hz : a z <;> simp [hx,hy,hz]

def putBit (a : Literal.Assignment) (z : ℕ) (b : Bool) : Literal.Assignment :=
  fun i => if i = z then b else a i

theorem eval_putBit (a : Literal.Assignment) (z : ℕ) (b : Bool) (x : Literal)
    (hx : x.var ≠ z) : x.eval (putBit a z b) = x.eval a := by
  cases x <;> simp_all [putBit,Literal.eval,Literal.var]

theorem orGate3_unique_extension (a : Literal.Assignment) (x y : Literal) (z : ℕ)
    (hx : x.var ≠ z) (hy : y.var ≠ z) :
    ∃! b : Bool, ∀ c ∈ orGate3 x y z, c.Satisfied (putBit a z b) := by
  refine ⟨x.eval a || y.eval a,?_,?_⟩
  · change ∀ c ∈ orGate3 x y z, ThreeClause.Satisfied (putBit a z (x.eval a || y.eval a)) c
    rw [orGate3_correct,eval_putBit a z _ x hx, eval_putBit a z _ y hy]
    simp [putBit]
  · intro b hb
    change ∀ c ∈ orGate3 x y z, ThreeClause.Satisfied (putBit a z b) c at hb
    rw [orGate3_correct,eval_putBit a z _ x hx,eval_putBit a z _ y hy] at hb
    simpa [putBit] using hb

theorem corollaryThree_of_machine_and_source
    (machine : Nonempty (TM0ComputableInPolyTime
      (fun pw : PermutationInstance × List Bool => pairBits pw.1.encode pw.2)
      Computability.encodeBool (fun pw => verifyCanonical pw.1 pw.2)))
    (source : SharpPHard ValidThreeCNF.encode countThreeSAT) :
    SharpPComplete PermutationInstance.encode countPermutationQuotients := by
  exact ⟨⟨Polynomial.X^2,verifyCanonical,machine,verifier_count_eq⟩,
    source.transfer threeSAT_parsimoniousDivision⟩

end ExplicitDivision.Counting



