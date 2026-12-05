module

public import Mathlib
public import ExplicitDivision.CountingThreeWriter

/-! Small fixed programs write unit clauses and the three clauses of an OR
gate directly in the target bit encoding. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

inductive OperandSign
  | fixed : Bool → OperandSign
  | fromReg : ℕ → Bool → OperandSign

def OperandSign.read (m : OperandSign) (s : Store) : Bool :=
  match m with
  | .fixed b => b
  | .fromReg r invert => s r == (if invert then 0 else 1)

def OperandSign.expr (m : OperandSign) : Expr :=
  match m with
  | .fixed b => .const b.toNat
  | .fromReg r invert => .eq (.reg r) (.const (if invert then 0 else 1))

def OperandSign.safe (m : OperandSign) : Prop :=
  match m with
  | .fixed _ => True
  | .fromReg r _ => r < outputCursorReg

def OperandSign.neg (m : OperandSign) : OperandSign :=
  match m with
  | .fixed b => .fixed (!b)
  | .fromReg r b => .fromReg r (!b)

theorem OperandSign.eval_expr (m : OperandSign) (s : Store) :
    m.expr.eval s = (m.read s).toNat := by
  cases m with
  | fixed b => simp [OperandSign.expr,OperandSign.read,Expr.eval]
  | fromReg r b =>
    change (if s r = (if b then 0 else 1) then 1 else 0) =
      (s r == (if b then 0 else 1)).toNat
    cases h : (s r == (if b then 0 else 1))
    · have hne : s r ≠ (if b then 0 else 1) := fun he => by simp [he] at h
      rw [ite_eq_right hne]
      rfl
    · have he := beq_iff_eq.mp h
      rw [ite_eq_left he]
      rfl

theorem OperandSign.bounded (m : OperandSign) (s : Store) (B : ℕ)
    (hs : m.safe) (hB : outputCursorReg ≤ B) :
    ExprBoundedIn B s m.expr := by
  cases m with
  | fixed b =>
    cases b
    · exact Nat.zero_le _
    · change 1 ≤ B
      have hh : 1 ≤ outputCursorReg := by decide
      exact hh.trans hB
  | fromReg r b =>
    have hr : r < outputCursorReg := hs
    exact ⟨hr.le.trans hB,le_trans (show (if b then 0 else 1) ≤ 1 by split <;> decide)
      ((show 1 ≤ outputCursorReg by decide).trans hB)⟩

structure LitOperand where
  sign : OperandSign
  index : ℕ

def LitOperand.read (o : LitOperand) (s : Store) : Literal :=
  if o.sign.read s then .neg (s o.index) else .pos (s o.index)

def LitOperand.safe (o : LitOperand) : Prop :=
  o.sign.safe ∧ o.index < outputCursorReg

def LitOperand.neg (o : LitOperand) : LitOperand := ⟨o.sign.neg,o.index⟩

def posOperand (r : ℕ) : LitOperand := ⟨.fixed false,r⟩

def negOperand (r : ℕ) : LitOperand := ⟨.fixed true,r⟩

@[simp] theorem posOperand_read (r : ℕ) (s : Store) : (posOperand r).read s = .pos (s r) := rfl
@[simp] theorem negOperand_read (r : ℕ) (s : Store) : (negOperand r).read s = .neg (s r) := rfl

theorem LitOperand.read_frame (o : LitOperand) {s t : Store}
    (h : o.safe) (hf : ∀ r < outputCursorReg, t r = s r) : o.read t = o.read s := by
  have hin := hf o.index h.2
  obtain ⟨m,r⟩ := o
  cases m with
  | fixed b => simp [LitOperand.read,OperandSign.read,hin]
  | fromReg p b =>
    have hp : p < outputCursorReg := h.1
    simp [LitOperand.read,OperandSign.read,hin,hf p hp]

theorem LitOperand.read_neg (o : LitOperand) (s : Store)
    (h : ∀ r, o.sign = OperandSign.fromReg r false ∨ o.sign = .fromReg r true → s r ≤ 1) :
    o.neg.read s = negateLiteral (o.read s) := by
  obtain ⟨m,r⟩ := o
  cases m with
  | fixed b => cases b <;> rfl
  | fromReg p flip =>
    have h' := h p (by cases flip <;> simp)
    rcases (show s p = 0 ∨ s p = 1 by omega) with hp | hp <;> cases flip <;>
      simp [LitOperand.neg,LitOperand.read,OperandSign.neg,OperandSign.read,hp,negateLiteral]

theorem LitOperand.safe_neg (o : LitOperand) (h : o.safe) : o.neg.safe := by
  obtain ⟨m,r⟩ := o
  cases m <;> exact h

def emitLiterals : List LitOperand → Program
  | [] => .skip
  | o::os => (putLiteral o.sign.expr o.index).seq (emitLiterals os)

def operandPayload (s : Store) (os : List LitOperand) : Bits :=
  os.flatMap fun o => encodeLiteral (o.read s)

theorem emitLiterals_scanFree (os : List LitOperand) : ScanFree (emitLiterals os) := by
  induction os with
  | nil => trivial
  | cons o os ih => exact ⟨putLiteral_scanFree _ _,ih⟩

theorem emitLiterals_correct_bounded (s : Store) (B : ℕ) (os : List LitOperand)
    (hsafe : ∀ o ∈ os, o.safe) (hs : outputCursorReg < s outputCursorReg)
    (hcap : s outputCursorReg+(operandPayload s os).length ≤ B) :
    ThreeWrite s ((emitLiterals os).eval s) (operandPayload s os) ∧
      ProgramBoundedIn B s (emitLiterals os) := by
  induction os generalizing s with
  | nil =>
    simp only [emitLiterals,eval_skip,operandPayload,List.flatMap_nil]
    exact ⟨⟨by simp,bitsFrom_nil _ _,fun _ _ _ => rfl⟩,trivial⟩
  | cons o os ih =>
    have hos := hsafe o (by simp)
    let l := o.read s
    have hc : outputCursorReg ≤ B := by omega
    have hv : s o.index = l.var := by
      unfold l LitOperand.read
      split <;> rfl
    have hp : o.sign.expr.eval s = literalPolarity l := by
      rw [OperandSign.eval_expr]
      unfold l LitOperand.read
      cases h : o.sign.read s <;> simp [h,literalPolarity]
    have hcap' : s outputCursorReg+(encodeLiteral l).length+(operandPayload s os).length ≤ B := by
      simpa only [operandPayload,List.flatMap_cons,List.length_append,Nat.add_assoc] using hcap
    have hw := putLiteral_correct_bounded s B o.sign.expr o.index l
      (Nat.ne_of_lt hos.2) hs (hos.2.trans hs) hv hp (o.sign.bounded s B hos.1 hc) (by omega)
    let t := (putLiteral o.sign.expr o.index).eval s
    have ht : t outputCursorReg = s outputCursorReg+(encodeLiteral l).length := hw.1.cursor
    have hframe (r : ℕ) (hr : r < outputCursorReg) : t r = s r :=
      hw.1.frame _ (Nat.ne_of_lt hr) (Or.inl (hr.trans hs))
    have hpay : operandPayload t os = operandPayload s os := by
      unfold operandPayload
      apply List.flatMap_congr
      intro q hq
      rw [q.read_frame (hsafe q (by simp [hq])) hframe]
    have hw' := ih t (fun q hq => hsafe q (by simp [hq])) (by omega)
      (by rw [ht,hpay]; exact hcap')
    have hj := hw.1.join hw'.1 hs
    rw [hpay] at hj
    refine ⟨?_,⟨hw.2,hw'.2⟩⟩
    simpa only [emitLiterals,eval_seq,operandPayload,List.flatMap_cons,t,l] using hj

def unitOperands (o : LitOperand) : List LitOperand := [o,o,o]

def gateOperands (x y z : LitOperand) : List LitOperand :=
  [x.neg,z,z,y.neg,z,z,x,y,z.neg]

theorem unitOperands_payload (s : Store) (o : LitOperand) :
    operandPayload s (unitOperands o) = encodeThreeClause (forceBit (o.read s)) := by
  simp [operandPayload,unitOperands,encodeThreeClause,forceBit,List.append_assoc]

theorem gateOperands_payload (s : Store) (r : ℕ) (x y : LitOperand)
    (hx : ∀ i, x.sign = OperandSign.fromReg i false ∨ x.sign = .fromReg i true → s i ≤ 1)
    (hy : ∀ i, y.sign = OperandSign.fromReg i false ∨ y.sign = .fromReg i true → s i ≤ 1) :
    operandPayload s (gateOperands x y (posOperand r)) =
      (orGate3 (x.read s) (y.read s) (s r)).flatMap encodeThreeClause := by
  have hz : (posOperand r).neg.read s = .neg (s r) := rfl
  simp [operandPayload,gateOperands,orGate3,encodeThreeClause,List.append_assoc,
    x.read_neg s hx,y.read_neg s hy,hz]

end ExplicitDivision.Counting



