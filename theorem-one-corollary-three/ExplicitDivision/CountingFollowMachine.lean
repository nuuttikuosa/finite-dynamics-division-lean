module

public import Mathlib
public import ExplicitDivision.CountingVerifier
public import ExplicitDivision.EncodedTableReader

/-! Running a single table iterate on the verified table decoder's memory layout. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 FinitePermutation TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev followReg : ℕ := 47

def followLoadedStep (base : ℕ) : Program :=
  .assign followReg (.regInd (.add (.reg base) (.reg followReg)))

def followLoaded (base exponent : ℕ) : Program :=
  .forN (.reg exponent) (followLoadedStep base)

theorem followLoaded_scanFree (base exponent : ℕ) : ScanFree (followLoaded base exponent) :=
  trivial

theorem CountingFollowMachine_private_followLoadedStep_eval (base : ℕ) (s : Store) :
    (followLoadedStep base).eval s = writeReg s followReg (cell s base (s followReg)) := by simp [followLoadedStep,cell,eval_assign,Expr.eval]

theorem followLoaded_correct_bounded {s : Store} {T : SuccessorTable}
    (base count exponent B : ℕ) (i : T.State)
    (ht : TableAt s base count T) (hi : s followReg = i.val)
    (hb : base ≠ followReg) (hbase : followReg < s base)
    (hcap : s base + T.size ≤ B) (hregs : base ≤ B ∧ exponent ≤ B ∧ followReg ≤ B) :
    let t := (followLoaded base exponent).eval s
    t followReg = (followTable T (s exponent) i).val ∧
      (∀ r ≠ followReg, t r = s r) ∧
      ProgramBoundedIn B s (followLoaded base exponent) := by
  let body := followLoadedStep base
  have inv (k : ℕ) :
      let u := loopEval body k s
      u followReg = (followTable T k i).val ∧ (∀ r ≠ followReg, u r = s r) := by
    induction k with
    | zero => simpa [followTable] using And.intro hi (fun (r : ℕ) (_ : r ≠ followReg) => (rfl : s r = s r))
    | succ k ih =>
      rw [loopEval_succ_snoc]
      simp only [body,CountingFollowMachine_private_followLoadedStep_eval,writeReg_same]
      constructor
      · let u := loopEval body k s
        have hread :
            cell u base (u followReg) = (T.next (followTable T k i)).val := by
          unfold cell
          change u ((loopEval body k s) base + (loopEval body k s) followReg) = _
          rw [ih.2 base hb,ih.1]
          calc
            u (s base+(followTable T k i).val) =
                s (s base+(followTable T k i).val) :=
              ih.2 _ (by omega)
            _ = _ := ht.row _
        exact hread
      · intro r hr
        rw [writeReg_diff _ _ _ _ hr]
        exact ih.2 r hr
  have he : (followLoaded base exponent).eval s = loopEval body (s exponent) s := by
    simp [followLoaded,body,Expr.eval]
  dsimp only
  rw [he]
  refine ⟨(inv (s exponent)).1,(inv (s exponent)).2,?_⟩
  rw [followLoaded,programBoundedIn_forN_iff]
  refine ⟨hregs.2.1,fun k _ => ?_⟩
  simp only [followLoadedStep,ProgramBoundedIn,ExprBoundedIn,Expr.eval]
  change followReg ≤ B ∧
    (base ≤ B ∧ followReg ≤ B ∧ (loopEval body k s) base + (loopEval body k s) followReg ≤ B) ∧
    (loopEval body k s) base + (loopEval body k s) followReg ≤ B
  rw [(inv k).1,(inv k).2 base hb]
  have hk : (followTable T k i).val < T.size := (followTable T k i).isLt
  have ha := (Nat.add_le_add_left hk.le (s base)).trans hcap
  exact ⟨hregs.2.2,⟨hregs.1,hregs.2.2,ha⟩,ha⟩

theorem followLoaded_instruction_cost (base exponent : ℕ) (s : Store) :
    (followLoaded base exponent).cost s = 5*s exponent+2 := by
  have h (k : ℕ) (t : Store) : loopCost (followLoadedStep base) k t = 5*k := by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [loopCost_succ,ih]
      simp [followLoadedStep,Expr.cost]
      omega
  unfold followLoaded
  rw [cost_forN,h]
  simp [Expr.eval,Expr.cost,Nat.add_comm]

end ExplicitDivision.Counting



