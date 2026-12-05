module

public import Mathlib
public import ExplicitDivision.FaceBackendLayout
public import ExplicitDivision.MarkFaceBudget

/-! Compute the backend reserves from the input bit length and variable
count. Every power here has a fixed exponent, independent of the input. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT Section3 Section33

def fixedPowerExpr (e : Expr) : ℕ → Expr
  | 0 => .const 1
  | k+1 => .mul e (fixedPowerExpr e k)

theorem fixedPowerExpr_value (s : Store) (e : Expr) (k : ℕ) :
    (fixedPowerExpr e k).eval s = (e.eval s)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fixedPowerExpr,Expr.eval,ih,pow_succ']

theorem fixedPowerExpr_bounded (B : ℕ) (s : Store) (e : Expr) (k : ℕ)
    (hB : 1 ≤ B) (hE : ExprBoundedIn B s e) (hPos : 1 ≤ e.eval s)
    (hPow : (e.eval s)^k ≤ B) :
    ExprBoundedIn B s (fixedPowerExpr e k) := by
  induction k with
  | zero => exact hB
  | succ k ih =>
    have hk : (e.eval s)^k ≤ B :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)).trans hPow
    refine ⟨hE,ih hk,?_⟩
    change e.eval s*(fixedPowerExpr e k).eval s ≤ B
    rw [fixedPowerExpr_value,← pow_succ']
    exact hPow

def scaleExpr (r : ℕ) : Expr :=
  fixedPowerExpr (.add (.mul (.const 2) (.reg r)) (.const 4)) 4

theorem scaleExpr_value (s : Store) (r : ℕ) : (scaleExpr r).eval s = (2*s r+4)^4 :=
  fixedPowerExpr_value s _ 4

theorem scaleExpr_bounded (B : ℕ) (s : Store) (r : ℕ) (k : ℕ)
    (hB : 4 ≤ B) (hr : r ≤ B) (hk : 0 < k)
    (hCap : ((2*s r+4)^4)^k ≤ B) :
    ExprBoundedIn B s (fixedPowerExpr (scaleExpr r) k) := by
  let a := 2*s r+4
  have ha : 1 ≤ a := by omega
  have h1 : a^4 ≤ B := by
    have := Nat.pow_le_pow_right (show 0 < a^4 from pow_pos (by omega) _) (show 1 ≤ k by omega)
    rw [pow_one] at this
    exact this.trans hCap
  have h2 := Nat.pow_le_pow_right (show 0 < a by omega) (show 1 ≤ 4 by decide)
  rw [pow_one] at h2
  have h3 := h2.trans h1
  have hE : ExprBoundedIn B s (.add (.mul (.const 2) (.reg r)) (.const 4)) := by
    change (2 ≤ B ∧ r ≤ B ∧ 2*s r ≤ B) ∧ 4 ≤ B ∧ 2*s r+4 ≤ B
    have H : 2*s r+4 ≤ B := h3
    omega
  have hInner := fixedPowerExpr_bounded B s _ 4 (by omega) hE ha h1
  have hp : 1 ≤ (scaleExpr r).eval s := by
    rw [scaleExpr_value]
    exact Nat.one_le_of_lt (pow_pos (by omega) _)
  apply fixedPowerExpr_bounded B s (scaleExpr r) k (by omega) hInner hp
  rw [scaleExpr_value]
  exact hCap

def reserveWordExpr : Expr := .mul (.const 2) (.add (.reg 50) (.const 1))

def reserveBitExpr : Expr :=
  .mul reserveWordExpr (.add (.mul (.const 2) (.reg 50)) (.const 1))

def generateBackendReserves : Program :=
  .seq (.assign 54 (.add (fixedPowerExpr (scaleExpr 2) 97) (.const 1)))
    (.seq (.assign 50 (fixedPowerExpr (scaleExpr 0) 212))
      (.seq (.assign 51 reserveBitExpr) (.assign 50 reserveWordExpr)))

theorem generateBackendReserves_scanFree : ScanFree generateBackendReserves :=
  ⟨trivial,trivial,trivial,trivial⟩

abbrev BackendReserveKeeps (r : ℕ) : Prop := r ≠ 54 ∧ r ≠ 50 ∧ r ≠ 51

set_option maxHeartbeats 1300000 in
theorem generateBackendReserves_correct_bounded (B : ℕ) (s : Store)
    (hB : 95 ≤ B) (hP : scale (s 2)^97+1 ≤ B)
    (hOut : 2*(stateBound (s 0)+1)*(2*stateBound (s 0)+1) ≤ B) :
    let t := generateBackendReserves.eval s
    (t 54 = scale (s 2)^97+1 ∧ t 50 = 2*(stateBound (s 0)+1) ∧
      t 51 = 2*(stateBound (s 0)+1)*(2*stateBound (s 0)+1) ∧
      ∀ r, BackendReserveKeeps r → t r = s r) ∧
    ProgramBoundedIn B s generateBackendReserves := by
  let m := stateBound (s 0)
  let t := writeReg s 54 (scale (s 2)^97+1)
  let u := writeReg t 50 m
  let v := writeReg u 51 (2*(m+1)*(2*m+1))
  let w := writeReg v 50 (2*(m+1))
  change 2*(m+1)*(2*m+1) ≤ B at hOut
  have hM : m ≤ B := by
    have ht := Nat.mul_le_mul_left (2*(m+1)) (show 1 ≤ 2*m+1 by omega)
    rw [Nat.mul_one] at ht
    omega
  have e54 : (Program.assign 54 (.add (fixedPowerExpr (scaleExpr 2) 97) (.const 1))).eval s = t := by
    rw [eval_assign]
    change writeReg s 54 ((fixedPowerExpr (scaleExpr 2) 97).eval s+1) = t
    rw [fixedPowerExpr_value,scaleExpr_value]
    rfl
  have ht0 : t 0 = s 0 := writeReg_diff _ _ _ _ (by decide)
  have e50 : (Program.assign 50 (fixedPowerExpr (scaleExpr 0) 212)).eval t = u := by
    rw [eval_assign,fixedPowerExpr_value,scaleExpr_value,ht0]
    rfl
  have u50 : u 50 = m := writeReg_same _ _ _
  have v50 : v 50 = m := (writeReg_diff _ _ _ _ (by decide)).trans u50
  have e51 : (Program.assign 51 reserveBitExpr).eval u = v := by
    simp [eval_assign,reserveBitExpr,reserveWordExpr,Expr.eval,u50,v]
  have e50' : (Program.assign 50 reserveWordExpr).eval v = w := by
    simp [eval_assign,reserveWordExpr,Expr.eval,v50,w]
  have hb54 : ProgramBoundedIn B s (.assign 54 (.add (fixedPowerExpr (scaleExpr 2) 97) (.const 1))) := by
    refine ⟨by omega,scaleExpr_bounded B s 2 97 (by omega) (by omega) (by decide) ?_,show 1 ≤ B by omega,?_⟩
    · change scale (s 2)^97 ≤ B
      omega
    · change (fixedPowerExpr (scaleExpr 2) 97).eval s+1 ≤ B
      rw [fixedPowerExpr_value,scaleExpr_value]
      exact hP
  have hb50 : ProgramBoundedIn B t (.assign 50 (fixedPowerExpr (scaleExpr 0) 212)) := by
    refine ⟨by omega,scaleExpr_bounded B t 0 212 (by omega) (by omega) (by decide) ?_⟩
    rw [ht0]
    exact hM
  have hM1 : 2*(m+1) ≤ B := by
    have h := Nat.mul_le_mul_left (2*(m+1)) (show 1 ≤ 2*m+1 by omega)
    rw [Nat.mul_one] at h
    exact h.trans hOut
  have hb51 : ProgramBoundedIn B u (.assign 51 reserveBitExpr) := by
    have hTwo : 2*m+1 ≤ B := by omega
    change 51 ≤ B ∧ (2 ≤ B ∧ (50 ≤ B ∧ 1 ≤ B ∧ u 50+1 ≤ B) ∧ 2*(u 50+1) ≤ B) ∧
      ((2 ≤ B ∧ 50 ≤ B ∧ 2*u 50 ≤ B) ∧ 1 ≤ B ∧ 2*u 50+1 ≤ B) ∧
      2*(u 50+1)*(2*u 50+1) ≤ B
    rw [u50]
    omega
  have hb50' : ProgramBoundedIn B v (.assign 50 reserveWordExpr) := by
    change 50 ≤ B ∧ 2 ≤ B ∧ (50 ≤ B ∧ 1 ≤ B ∧ v 50+1 ≤ B) ∧ 2*(v 50+1) ≤ B
    rw [v50]
    omega
  simp only [generateBackendReserves,eval_seq,programBoundedIn_seq_iff,e54,e50,e51,e50']
  refine ⟨⟨?_,?_,?_,?_⟩,hb54,hb50,hb51,hb50'⟩
  · simp [w,v,u,t,writeReg_diff]
  · simp [w,m]
  · simp [w,v,m,writeReg_diff]
  · intro r hr
    rcases hr with ⟨h54,h50,h51⟩
    simp [w,v,u,t,writeReg_diff,h54,h50,h51]

end ExplicitDivision.TheoremOne
