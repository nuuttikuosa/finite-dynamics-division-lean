module

public import Mathlib
public import ExplicitDivision.CountingThreeClauseProg

/-! Scan every encoded clause and emit all definitional gate blocks. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

abbrev clauseCountReg : ℕ := 11

def formulaPayload (k : ℕ) (cs : List Clause) : Bits :=
  (formulaBlocks k cs).flatMap encodeThreeClause

theorem formulaPayload_cons (k : ℕ) (c : Clause) (cs : List Clause) :
    formulaPayload k (c::cs) = blockPayload k c ++ formulaPayload (k+c.lits.length+1) cs := by
  simp [formulaPayload,formulaBlocks,blockPayload,List.flatMap_append]

def clausesSeen (cs : List Clause) (i : ℕ) : Bool :=
  cs.any fun c => c.lits.any fun l => l.var == i

structure BodyOutput (s t : Store) (cs : List Clause) (tail : Bits) : Prop where
  inputCursor : t 1 = s 1+(cs.flatMap encodeClause).length
  fresh : t freshReg = blockEnd (s freshReg) cs
  out : t outputCursorReg = s outputCursorReg+(formulaPayload (s freshReg) cs).length ∧
    BitsFrom t (s outputCursorReg) (formulaPayload (s freshReg) cs)
  seen : ∀ i < s 0, t (s seenBaseReg+i) = if clausesSeen cs i then 1 else s (s seenBaseReg+i)
  data : GateScanData t tail
  frame : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ clauseLengthReg →
    r ≠ freshReg → r ≠ nextFreshReg → r ≠ outputCursorReg →
    (r < s seenBaseReg ∨ s seenBaseReg+s 0 ≤ r) →
    (r < s outputCursorReg ∨ s outputCursorReg+(formulaPayload (s freshReg) cs).length ≤ r) → t r = s r

theorem writeBody_correct_bounded (s : Store) (B : ℕ) (cs : List Clause) (tail : Bits)
    (d : GateScanData s ((cs.flatMap encodeClause) ++ tail))
    (hcount : ∀ c ∈ cs, c.lits.length+1 ≤ s 0) (hlit : ClausesVarsSat (· < s 0) cs)
    (hcap : s outputCursorReg+(formulaPayload (s freshReg) cs).length ≤ B)
    (hF : blockEnd (s freshReg) cs ≤ B) :
    BodyOutput s (loopEval writeClauseBlock cs.length s) cs tail ∧
      IteratesBounded B writeClauseBlock s cs.length := by
  induction cs generalizing s with
  | nil =>
    simp only [List.length_nil,loopEval_zero]
    refine ⟨⟨by simp,by simp [blockEnd],⟨by simp [formulaPayload,formulaBlocks],bitsFrom_nil _ _⟩,
      ?_,?_,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩,?_⟩
    · simp [clausesSeen]
    · simpa using d
    · intro _ h; omega
  | cons c cs ih =>
    have hd : GateScanData s (encodeClause c ++ (cs.flatMap encodeClause ++ tail)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using d
    have H := writeClauseBlock_correct_bounded s B c (cs.flatMap encodeClause ++ tail) hd
      (hcount c (by simp)) (hlit c (by simp))
      (by rw [formulaPayload_cons,List.length_append] at hcap; omega)
      ((blockEnd_le _ cs).trans (by rwa [← blockEnd_cons]))
    let u := writeClauseBlock.eval s
    have h := H.1
    have hLo : 50 < s seenBaseReg := by have := d.inputLo; have := d.inputHi; omega
    have hOp : 50 < s outputCursorReg := by have := d.outputLo; omega
    have hu0 : u 0 = s 0 := h.frame _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))
    have hu42 : u seenBaseReg = s seenBaseReg := h.frame _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by change 42 < _; omega)) (Or.inl (by change 42 < _; omega))
    have huF : u freshReg = s freshReg+c.lits.length+1 := h.fresh
    have huO : u outputCursorReg = s outputCursorReg+(blockPayload (s freshReg) c).length := h.out.1
    have ha := ih u h.data (fun v hv => hu0 ▸ hcount v (by simp [hv]))
      (fun v hv l hl => hu0 ▸ hlit v (by simp [hv]) l hl)
      (by rw [huO,huF,Nat.add_assoc,← List.length_append,← formulaPayload_cons]; exact hcap)
      (by rwa [huF,← blockEnd_cons])
    let t := loopEval writeClauseBlock cs.length u
    have htI : t 1 = u 1+(cs.flatMap encodeClause).length := ha.1.inputCursor
    have htF : t freshReg = blockEnd (u freshReg) cs := ha.1.fresh
    have htO : t outputCursorReg = u outputCursorReg+(formulaPayload (u freshReg) cs).length := ha.1.out.1
    have hlen : (formulaPayload (s freshReg) (c::cs)).length =
        (blockPayload (s freshReg) c).length+(formulaPayload (u freshReg) cs).length := by
      rw [huF,formulaPayload_cons,List.length_append]
    rw [List.length_cons,loopEval_succ]
    change BodyOutput s t (c::cs) tail ∧ IteratesBounded B writeClauseBlock s (cs.length+1)
    refine ⟨⟨?_,?_,⟨?_,?_⟩,?_,ha.1.data,?_⟩,iteratesBounded_cons H.2 ha.2⟩
    · have hU : u 1 = s 1+(encodeClause c).length := h.inputCursor
      simpa only [hU,List.flatMap_cons,List.length_append,Nat.add_assoc] using htI
    · rw [htF,huF,blockEnd_cons]
    · simpa [huO,hlen,Nat.add_assoc] using htO
    · have hp : BitsFrom t (s outputCursorReg) (blockPayload (s freshReg) c) := by
        apply bitsFrom_of_eq_on (hb := h.out.2)
        intro i hi
        exact ha.1.frame _ (by omega) (by omega) (by omega) (by omega)
          (by change _ ≠ 12; omega) (by change _ ≠ 13; omega) (by change _ ≠ 14; omega)
          (by change _ ≠ 40; omega)
          (Or.inr (by rw [hu42,hu0]; have := d.outputLo; omega))
          (Or.inl (by rwa [huO,Nat.add_lt_add_iff_left]))
      have hp' : BitsFrom t (s outputCursorReg+(blockPayload (s freshReg) c).length)
          (formulaPayload (s freshReg+c.lits.length+1) cs) := by
        simpa [huO,huF] using ha.1.out.2
      rw [formulaPayload_cons]
      exact hp.append hp'
    · intro i hi
      have hh := ha.1.seen i (by rwa [hu0])
      have hmask : u (s seenBaseReg+i) = if c.lits.any (fun l => l.var == i) then 1 else s (s seenBaseReg+i) :=
        h.seen i hi
      rw [hu42,hmask] at hh
      have hc : clausesSeen (c::cs) i = ((c.lits.any fun l => l.var == i) || clausesSeen cs i) := rfl
      rw [hc]
      cases h' : clausesSeen cs i <;> cases h'' : c.lits.any (fun l => l.var == i) <;>
        simpa only [h',h'',Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_true,ite_false] using hh
    · intro r h1 h2 h3 h4 h12 h13 h14 h40 hm ho
      rw [hlen] at ho
      exact (ha.1.frame _ h1 h2 h3 h4 h12 h13 h14 h40
        (by rwa [hu42,hu0]) (by rw [huO]; omega)).trans
        (h.frame _ h1 h2 h3 h4 h12 h13 h14 h40 hm (by omega))

end ExplicitDivision.Counting



