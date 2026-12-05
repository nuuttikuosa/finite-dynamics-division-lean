module

public import Mathlib
public import ExplicitDivision.CountingThreeCNF
public import NPComplete.RAMToTM.Generic.UnaryWriter

/-! Write clauses for the parsimonious compiler in the library's exact
unary-index encoding. The payload is appended at the cursor in register 40. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length)

abbrev outputCursorReg : ℕ := 40

structure ThreeWrite (s t : Store) (bs : Bits) : Prop where
  cursor : t outputCursorReg = s outputCursorReg + bs.length
  bits : BitsFrom t (s outputCursorReg) bs
  frame : ∀ r, r ≠ outputCursorReg →
    (r < s outputCursorReg ∨ s outputCursorReg+bs.length ≤ r) → t r = s r

theorem ThreeWrite.join {s t u : Store} {xs ys : Bits} (hx : ThreeWrite s t xs)
    (hy : ThreeWrite t u ys) (hs : outputCursorReg < s outputCursorReg) : ThreeWrite s u (xs++ys) := by
  have hb : BitsFrom u (s outputCursorReg) xs := by
    apply bitsFrom_of_eq_on (hb := hx.bits)
    intro i hi
    have hc := hx.cursor
    exact hy.frame _ (by have := hx.cursor; omega) (Or.inl (by omega))
  refine ⟨?_,?_,?_⟩
  · rw [hy.cursor,hx.cursor,List.length_append,Nat.add_assoc]
  · exact hb.append (by rw [← hx.cursor]; exact hy.bits)
  · intro r hr hrange
    have hxC := hx.cursor
    simp only [List.length_append] at hrange
    exact (hy.frame r hr (by omega)).trans (hx.frame r hr (by omega))

def putLiteral (p : Expr) (r : ℕ) : Program :=
  .seq (.assignInd (.reg outputCursorReg) p)
    (.seq (incr outputCursorReg) (writeUnaryProgAt 0 outputCursorReg r))

theorem putLiteral_scanFree (p : Expr) (r : ℕ) : ScanFree (putLiteral p r) :=
  ⟨trivial,ScanFree_incr _,scanFree_writeUnaryProgAt _ _ _⟩

theorem CountingThreeWriter_private_literalCode (l : Literal) :
    encodeLiteral l = (decide (literalPolarity l = 1)) :: encodeNat l.var := by
  cases l <;> rfl

theorem putLiteral_correct_bounded (s : Store) (B : ℕ) (p : Expr) (r : ℕ) (l : Literal)
    (hr : r ≠ outputCursorReg) (hs : outputCursorReg < s outputCursorReg)
    (hlo : r < s outputCursorReg) (hv : s r = l.var) (hp : p.eval s = literalPolarity l)
    (hexpr : ExprBoundedIn B s p) (hcap : s outputCursorReg+(encodeLiteral l).length ≤ B) :
    ThreeWrite s ((putLiteral p r).eval s) (encodeLiteral l) ∧
      ProgramBoundedIn B s (putLiteral p r) := by
  let c := outputCursorReg
  let o := s c
  have hco : c = outputCursorReg := rfl
  have ho : o = s outputCursorReg := rfl
  let u := writeReg s o (literalPolarity l)
  let t := writeReg u c (o+1)
  let v := (writeUnaryProgAt 0 c r).eval t
  have htc : t c = o+1 := writeReg_same ..
  have htr : t r = l.var := (writeReg_diff _ _ _ _ hr).trans
    ((writeReg_diff _ _ _ _ (by omega)).trans hv)
  have hu : u c = o := writeReg_diff _ _ _ _ (by omega)
  have hc : c ≤ B := by omega
  have hrB : r ≤ B := by omega
  have hl : (encodeLiteral l).length = l.var+2 := by rw [CountingThreeWriter_private_literalCode]; simp [encodeNat_length]
  have htbound : 0+t c+t r+1 ≤ B := by rw [htc,htr]; omega
  have hwr := writeUnaryProgAt_correct (base := 0) (c := c) (k := r) (σ := t)
    hr.symm (by rw [htc]; omega) (by rw [htc]; omega)
  have hwb := writeUnaryProgAt_bounded (base := 0) (c := c) (k := r) hr.symm
    (by rw [htc]; omega) (by rw [htc]; omega) hc hrB (by omega) htbound
  have hf (k : ℕ) (hk : k ≠ c) (hb : k < o+1 ∨ o+1+l.var+1 ≤ k) : v k = t k := by
    apply writeUnaryProgAt_frame (base := 0) (c := c) (k := r) hr.symm
      (by rw [htc]; omega) (by rw [htc]; omega) hk
    simpa [htc,htr] using hb
  have h0 : v o = literalPolarity l := by
    rw [hf o (by omega) (Or.inl (by omega))]
    change writeReg u c (o+1) o = _
    rw [writeReg_diff _ _ _ _ (by omega)]
    exact writeReg_same ..
  have he : (putLiteral p r).eval s = v := by
    simp only [putLiteral,eval_seq,eval_assignInd,Expr.eval_reg,hp,incr_eval]
    change (writeUnaryProgAt 0 c r).eval (writeReg u c (u c+1)) = v
    rw [hu]
  rw [he]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change v c = o+(encodeLiteral l).length
    rw [hl]
    simpa only [htc,htr,Nat.add_assoc,Nat.add_left_comm 1] using hwr.1
  · rw [CountingThreeWriter_private_literalCode]
    apply (bitsFrom_cons_iff _ _ _ _).mpr
    constructor
    · change v o = if decide (literalPolarity l = 1) then 1 else 0
      rw [h0]
      cases l <;> rfl
    · simpa only [Nat.zero_add,htc,htr] using hwr.2.1
  · intro k hk hrange
    have hfr : k < o ∨ o+l.var+2 ≤ k := by simpa [hl,ho,Nat.add_assoc] using hrange
    exact (hf k hk (by omega)).trans
      ((writeReg_diff _ _ _ _ hk).trans (writeReg_diff _ _ _ _ (by omega)))
  · change ProgramBoundedIn B s (.seq (.assignInd (.reg c) p)
      (.seq (incr c) (writeUnaryProgAt 0 c r)))
    refine ⟨⟨hc,hexpr,show o ≤ B by omega⟩,?_⟩
    rw [programBoundedIn_seq_iff,eval_assignInd,Expr.eval_reg,hp]
    change ProgramBoundedIn B u ((incr c).seq (writeUnaryProgAt 0 c r))
    exact ⟨incr_bounded hc (by omega) hu,by simpa only [incr_eval,hu,t] using hwb⟩

end ExplicitDivision.Counting





