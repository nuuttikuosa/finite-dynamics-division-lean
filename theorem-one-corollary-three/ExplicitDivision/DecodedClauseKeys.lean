module

public import Mathlib
public import ExplicitDivision.PaletteDivisor

/-! Interpret the decoded six-word clause row in the identifier system
used by the address construction. The decoder uses zero for a positive
literal, whereas the address uses the true bit for that literal. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT
open Section3

def decodedClauseCell (j : ℕ) : Expr :=
  .add (.add (.reg 85) (.mul (.const 6) (.reg 88))) (.const j)

def decodedLiteralVar (j : ℕ) : Expr := .regInd (decodedClauseCell (2*j+1))

def decodedLiteralPol (j : ℕ) : Expr := .regInd (decodedClauseCell (2*j))

def decodedLiteralKey (j : ℕ) : Expr :=
  .add (.mul (.const 2) (decodedLiteralVar j)) (.sub (.const 1) (decodedLiteralPol j))

def literalKey (l : Literal) : ℕ := 2*l.var+l.is_pos.toNat

theorem literalKey_eq_identifier {n : ℕ} (l : Literal) (h : l.var < n) :
    literalKey l = identifierCode (some (NPCompleteFormula.literal l h)) := by rfl

def loadClauseKeys : Program :=
  .seq (.assign 89 (decodedLiteralKey 0))
    (.seq (.assign 90 (decodedLiteralKey 1)) (.assign 91 (decodedLiteralKey 2)))

theorem loadClauseKeys_scanFree : ScanFree loadClauseKeys := ⟨trivial,trivial,trivial⟩

theorem decodedLiteralVar_correct (s : Store) (j : ℕ) (l : Literal)
    (h : LiteralAt s (s 85) (s 88) j l) :
    (decodedLiteralVar j).eval s = l.var := by
  have he : (decodedLiteralVar j).eval s = s (literalVarCell (s 85) (s 88) j) := by
    simp [decodedLiteralVar, decodedClauseCell, Expr.eval, literalVarCell, clauseCell_eq,
      literalStride, clauseStride, Nat.add_assoc]
  rw [he]
  cases l <;> exact h.2

theorem decodedLiteralKey_correct (s : Store) (j : ℕ) (l : Literal)
    (h : LiteralAt s (s 85) (s 88) j l) :
    (decodedLiteralKey j).eval s = literalKey l := by
  have he : (decodedLiteralPol j).eval s = s (literalPolCell (s 85) (s 88) j) := by
    simp [decodedLiteralPol,decodedClauseCell,Expr.eval,literalPolCell,clauseCell_eq,
      literalStride,clauseStride,Nat.add_assoc]
  simp only [decodedLiteralKey,Expr.eval_add,Expr.eval_mul,Expr.eval_sub,Expr.eval_const,
    decodedLiteralVar_correct s j l h,he]
  cases l with
  | pos v => simp [h.1,literalKey,Literal.var,Literal.is_pos]
  | neg v => simp [h.1,literalKey,Literal.var,Literal.is_pos]

theorem DecodedClauseKeys_private_literalAt_frame (s t : Store) (base i j : ℕ) (l : Literal)
    (h : LiteralAt s base i j l)
    (hp : t (literalPolCell base i j) = s (literalPolCell base i j))
    (hv : t (literalVarCell base i j) = s (literalVarCell base i j)) :
    LiteralAt t base i j l := by
  cases l <;> exact ⟨hp.trans h.1,hv.trans h.2⟩

theorem decodedClauseCell_bound (B : ℕ) (s : Store) (j : ℕ)
    (hB : 95 ≤ B) (hcap : s 85+6*s 88+j ≤ B) :
    ExprBoundedIn B s (decodedClauseCell j) :=
  ⟨⟨show 85 ≤ B by omega, ⟨show 6 ≤ B by omega,show 88 ≤ B by omega,show 6*s 88 ≤ B by omega⟩,
    show s 85+6*s 88 ≤ B by omega⟩,show j ≤ B by omega,hcap⟩

theorem decodedLiteralVar_bounded (B : ℕ) (s : Store) (j : ℕ)
    (hB : 95 ≤ B) (hcap : s 85+6*s 88+(2*j+1) ≤ B) :
    ExprBoundedIn B s (decodedLiteralVar j) := ⟨decodedClauseCell_bound B s _ hB hcap,hcap⟩

theorem DecodedClauseKeys_private_decodedLiteralKey_bounded (B : ℕ) (s : Store) (j : ℕ) (l : Literal)
    (hB : 95 ≤ B) (hcap : s 85+6*s 88+(2*j+1) ≤ B) (hkey : literalKey l ≤ B)
    (h : LiteralAt s (s 85) (s 88) j l) :
    ExprBoundedIn B s (decodedLiteralKey j) := by
  have hpol : ExprBoundedIn B s (decodedLiteralPol j) :=
    ⟨decodedClauseCell_bound B s _ hB (by omega),show s 85+6*s 88+2*j ≤ B by omega⟩
  have hl : 2*(decodedLiteralVar j).eval s ≤ B := by
    rw [decodedLiteralVar_correct s j l h]
    unfold literalKey at hkey
    omega
  exact ⟨⟨show 2 ≤ B by omega,decodedLiteralVar_bounded B s j hB hcap,hl⟩,
    ⟨show 1 ≤ B by omega,hpol,show 1 ≤ B by omega⟩,
    (decodedLiteralKey_correct s j l h).trans_le hkey⟩

theorem loadClauseKeys_correct_bounded (B : ℕ) (s : Store) (c : ThreeClause)
    (h : ThreeClauseAt s (s 85) (s 88) c) (hsrc : 95 < s 85)
    (hcap : s 85+6*s 88+6 ≤ B)
    (h1 : literalKey c.l1 ≤ B) (h2 : literalKey c.l2 ≤ B) (h3 : literalKey c.l3 ≤ B) :
    let t := loadClauseKeys.eval s
    (t 89 = literalKey c.l1 ∧ t 90 = literalKey c.l2 ∧ t 91 = literalKey c.l3 ∧
      ∀ r, r ≠ 89 → r ≠ 90 → r ≠ 91 → t r = s r) ∧
    ProgramBoundedIn B s loadClauseKeys := by
  have hB : 95 ≤ B := by omega
  let t := writeReg s 89 (literalKey c.l1)
  let u := writeReg t 90 (literalKey c.l2)
  have htF (r : ℕ) (hr : r ≠ 89) : t r = s r := writeReg_diff _ _ _ _ hr
  have huF (r : ℕ) (hr : r ≠ 89) (hr' : r ≠ 90) : u r = s r :=
    (writeReg_diff _ _ _ _ hr').trans (htF _ hr)
  have hFrame (z : Store) (q : ∀ r, r ≠ 89 → r ≠ 90 → z r = s r) (j : ℕ) (l : Literal)
      (hl : LiteralAt s (s 85) (s 88) j l) :
      LiteralAt z (z 85) (z 88) j l := by
    rw [q 85 (by decide) (by decide),q 88 (by decide) (by decide)]
    apply DecodedClauseKeys_private_literalAt_frame s _ _ _ _ _ hl
    · apply q <;> simp only [literalPolCell,clauseCell_eq,literalStride,clauseStride] <;> omega
    · apply q <;> simp only [literalVarCell,clauseCell_eq,literalStride,clauseStride] <;> omega
  have ht : LiteralAt t (t 85) (t 88) 1 c.l2 := hFrame t (fun r hr _ => htF r hr) 1 _ h.2.1
  have hu : LiteralAt u (u 85) (u 88) 2 c.l3 := hFrame u huF 2 _ h.2.2
  have hA : (Program.assign 89 (decodedLiteralKey 0)).eval s = t := by
    rw [eval_assign,decodedLiteralKey_correct s 0 _ h.1]
  have hB' : (Program.assign 90 (decodedLiteralKey 1)).eval t = u := by
    rw [eval_assign,decodedLiteralKey_correct t 1 _ ht]
  have hC : (Program.assign 91 (decodedLiteralKey 2)).eval u = writeReg u 91 (literalKey c.l3) := by
    rw [eval_assign,decodedLiteralKey_correct u 2 _ hu]
  simp only [loadClauseKeys,eval_seq,programBoundedIn_seq_iff,hA,hB',hC]
  refine ⟨⟨by simp [u,t,writeReg_diff],by simp [u,writeReg_diff],by simp,?_⟩,?_,?_,?_⟩
  · intro r hr hr' hr''
    exact (writeReg_diff _ _ _ _ hr'').trans (huF r hr hr')
  · exact ⟨show 89 ≤ B by omega,DecodedClauseKeys_private_decodedLiteralKey_bounded B s 0 _ hB (by omega) h1 h.1⟩
  · exact ⟨show 90 ≤ B by omega,DecodedClauseKeys_private_decodedLiteralKey_bounded B t 1 _ hB
      (by rw [htF 85 (by decide),htF 88 (by decide)]; omega) h2 ht⟩
  · exact ⟨show 91 ≤ B by omega,DecodedClauseKeys_private_decodedLiteralKey_bounded B u 2 _ hB
      (by rw [huF 85 (by decide) (by decide),huF 88 (by decide) (by decide)]; omega) h3 hu⟩

end ExplicitDivision.TheoremOne
