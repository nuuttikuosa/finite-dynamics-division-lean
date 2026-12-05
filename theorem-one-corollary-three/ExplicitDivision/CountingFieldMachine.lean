module

public import Mathlib
public import ExplicitDivision.CountingMarkMachine

/-! Read a single little-endian multiplicity field. The reader saturates at
one more than the maximum legal multiplicity, even on invalid witnesses. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

def fieldBit (s : Store) (N i j : ℕ) : ℕ :=
  if s (s 5 + N*i + (N-1-j)) = 1 then 1 else 0

def fieldPrefix (s : Store) (N i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * fieldPrefix s N i k + fieldBit s N i k

def fieldAddress : Expr :=
  .add (.add (.reg 5) (.mul (.reg 7) (.reg 11)))
    (.sub (.sub (.reg 7) (.const 1)) (.reg 12))

def fieldStep : Program :=
  .seq (.assign 13 (.add (.mul (.const 2) (.reg 13)) (.eq (.regInd fieldAddress) (.const 1))))
    (.ifNZ (.lt (.reg 7) (.reg 13)) (.assign 13 (.add (.reg 7) (.const 1))) .skip)

def loadField : Program := .seq (.assign 13 (.const 0)) (forCnt 12 7 fieldStep)

theorem loadField_scanFree : ScanFree loadField :=
  ⟨trivial,ScanFree_forCnt ⟨trivial,trivial,trivial⟩⟩

theorem CountingFieldMachine_private_min_horner (c a b : ℕ) : min c (2 * min c a + b) = min c (2*a+b) := by
  by_cases h : a ≤ c
  · rw [min_eq_right h]
  · have hc : c ≤ a := by omega
    rw [min_eq_left hc,min_eq_left (by omega : c ≤ 2*c+b), min_eq_left (by omega : c ≤ 2*a+b)]

theorem loadField_correct_bounded (s : Store) (B N i : ℕ)
    (hN : s 7 = N) (hi : s 11 = i) (hbase : 13 < s 5)
    (hcap : s 5 + N*i + N ≤ B) (hB : 13 ≤ B) (hnum : 2*(N+1)+1 ≤ B)
    (hV : StoreValuesLe B s) :
    let t := loadField.eval s
    t 13 = min (N+1) (fieldPrefix s N i N) ∧
      (∀ r, r ≠ 12 → r ≠ 13 → t r = s r) ∧ ProgramBoundedIn B s loadField := by
  let Q : Store → Prop := fun t => ∀ r, r ≠ 12 → r ≠ 13 → t r = s r
  let P : ℕ → Store → Prop := fun j t => t 13 = min (N+1) (fieldPrefix s N i j)
  have w12 {t : Store} (ht : Q t) (v : ℕ) : Q (writeReg t 12 v) := by
    intro r hr hr'
    rw [writeReg_diff _ _ _ _ hr, ht r hr hr']
  have w13 {t : Store} (ht : Q t) (v : ℕ) : Q (writeReg t 13 v) := by
    intro r hr hr'
    rw [writeReg_diff _ _ _ _ hr', ht r hr hr']
  have one (j : ℕ) (hj : j < N) (t : Store) (hj' : t 12 = j) (ht : Q t) (hp : P j t) :
      let u := fieldStep.eval t
      Q u ∧ u 12 = j ∧ P (j+1) u ∧ ProgramBoundedIn B t fieldStep := by
    have ht7 : t 7 = N := (ht 7 (by decide) (by decide)).trans hN
    have ht11 : t 11 = i := (ht 11 (by decide) (by decide)).trans hi
    have ht5 : t 5 = s 5 := ht 5 (by decide) (by decide)
    let addr := s 5 + N*i + (N-1-j)
    have haddr : fieldAddress.eval t = addr := by simp [fieldAddress,Expr.eval,ht5,ht7,ht11,hj',addr]
    have haV : (Expr.eq (.regInd fieldAddress) (.const 1)).eval t = fieldBit s N i j := by
      rw [Expr.eval_eq,Expr.eval_regInd,haddr, ht addr (by dsimp [addr]; omega) (by dsimp [addr]; omega)]
      rfl
    have hbit : fieldBit s N i j ≤ 1 := by unfold fieldBit; split <;> omega
    let x := 2*t 13 + fieldBit s N i j
    let v := writeReg t 13 x
    have hev : (Program.assign 13 (.add (.mul (.const 2) (.reg 13))
        (.eq (.regInd fieldAddress) (.const 1)))).eval t = v := by
      rw [eval_assign,Expr.eval_add,haV]
      rfl
    have haux : (fieldStep.eval t) = writeReg t 13 (min (N+1) x) := by
      have hv7 : v 7 = N := by simp [v,writeReg_diff _ _ _ _ (by decide : (7 : ℕ) ≠ 13),ht7]
      have hv13 : v 13 = x := writeReg_same ..
      unfold fieldStep
      rw [eval_seq,hev]
      by_cases h : N < x
      · have hm : N+1 ≤ x := by omega
        simp only [eval_ifNZ,Expr.eval,hv7,hv13,ite_eq_left h,
          eval_assign,min_eq_left hm,v]
        funext r
        by_cases hr : r = 13
        · subst r; simp
        · simp [writeReg_diff _ _ _ _ hr]
      · simp only [eval_ifNZ,Expr.eval,hv7,hv13,ite_eq_right h,ne_eq,not_true_eq_false,ite_false,eval_skip,
          min_eq_right (by omega : x ≤ N+1),v]

    refine ⟨?_,?_,?_,?_⟩
    · rw [haux]; exact w13 ht _
    · rw [haux,writeReg_diff _ _ _ _ (by decide : (12 : ℕ) ≠ 13),hj']
    · change fieldStep.eval t 13 = _
      rw [haux,writeReg_same]
      simp only [x,show t 13 = _ from hp,fieldPrefix,CountingFieldMachine_private_min_horner]
    · have hpartial : s 5+N*i ≤ B := by omega
      have hac : addr ≤ B := by dsimp [addr]; omega
      have ht13 : t 13 ≤ N+1 := hp.trans_le (min_le_left _ _)
      have hd : ProgramBoundedIn B t
          (.assign 13 (.add (.mul (.const 2) (.reg 13)) (.eq (.regInd fieldAddress) (.const 1)))) := by
        refine ⟨hB,⟨show 2 ≤ B by omega,hB,?_⟩,⟨?_,show 1 ≤ B by omega⟩,?_⟩
        · simp only [Expr.eval]; omega
        · refine ⟨?_,haddr ▸ hac⟩
          unfold fieldAddress
          simp only [ExprBoundedIn,Expr.eval,ht7,ht5,ht11,hj']
          exact ⟨⟨by omega,⟨by omega,by omega,by omega⟩,hpartial⟩,
            ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩,hac⟩
        · simp only [Expr.eval_mul,Expr.eval_const,Expr.eval_reg,haV]; omega
      refine ⟨hd,?_⟩
      rw [hev]
      have hv7 : v 7 = N := by simp [v,writeReg_diff _ _ _ _ (by decide : (7 : ℕ) ≠ 13),ht7]
      exact ⟨⟨show 7 ≤ B by omega,hB⟩,⟨hB,show 7 ≤ B by omega,show 1 ≤ B by omega,
        show v 7+1 ≤ B by rw [hv7]; omega⟩,trivial⟩
  have hc : CntStep 12 7 fieldStep N B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,⟨trivial,trivial,trivial⟩,
      (fun t v h => w12 h v),?_,?_,?_,?_⟩
    · intro j t v ht
      exact (writeReg_diff _ _ _ _ (by decide : (13 : ℕ) ≠ 12)).trans ht
    · intro t ht
      exact (ht 7 (by decide) (by decide)).trans hN
    · intro j hj t hj' ht hp _
      exact ⟨(one j hj t hj' ht hp).1,(one j hj t hj' ht hp).2.1,(one j hj t hj' ht hp).2.2.1⟩
    · intro j hj t hj' ht hp _
      exact (one j hj t hj' ht hp).2.2.2
  let t := writeReg s 13 0
  have hq : Q t := w13 (fun _ _ _ => rfl) 0
  have hp : P 0 t := by simp [P,t,fieldPrefix]
  have hv := storeValuesLe_writeReg hV 13 (show 0 ≤ B by omega)
  have er : loadField.eval s = (forCnt 12 7 fieldStep).eval t := by
    simp [loadField,t,eval_seq,eval_assign,Expr.eval]
  have hrun := forCnt_eval hc t hq hp hv
  have hbounded := forCnt_bounded hc t hq hp hv
  dsimp only
  rw [er]
  refine ⟨hrun.2.1,hrun.1,⟨⟨hB,Nat.zero_le _⟩,?_⟩⟩
  simpa only [eval_assign,Expr.eval,t] using hbounded

end ExplicitDivision.Counting




