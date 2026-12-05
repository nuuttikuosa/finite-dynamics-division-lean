module

public import Mathlib
public import ExplicitDivision.ExpandCycles

/-! Expand packed pairs of length and multiplicity. Input descriptors are read
in order and remain available after the loop. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def expandedLengths (cycles : List (ℕ × ℕ)) : List ℕ :=
  cycles.flatMap fun dm => List.replicate dm.2 dm.1

def descriptorWords (cycles : List (ℕ × ℕ)) : List ℕ :=
  cycles.flatMap fun dm => [dm.1, dm.2]

@[simp] theorem descriptorWords_length (cycles : List (ℕ × ℕ)) :
    (descriptorWords cycles).length = 2*cycles.length := by
  induction cycles with
  | nil => rfl
  | cons dm ds ih =>
    simp only [descriptorWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    rw [show (List.flatMap (fun dm : ℕ × ℕ => [dm.1, dm.2]) ds).length =
        2*ds.length from ih, Nat.mul_succ, Nat.add_comm]

def DescriptorData (s : Store) (p : ℕ) (cycles : List (ℕ × ℕ)) : Prop :=
  ∀ i (hi : i < (descriptorWords cycles).length),
    s (p+i) = (descriptorWords cycles)[i]

abbrev DescriptorRun (r : ℕ) : Prop := CellRun r ∧ r ≠ 45 ∧ r ≠ 49 ∧ r ≠ 50

def loadDescriptor : Program :=
  .seq (.assign 49 (.regInd (.reg 45))) (.assign 50 (.regInd (.add (.reg 45) (.const 1))))

def writeDescriptor : Program :=
  .seq loadDescriptor (.seq writeCopies (.assign 45 (.add (.reg 45) (.const 2))))

def writeDescriptors : Program := .forN (.reg 46) writeDescriptor

theorem writeDescriptor_scanFree : ScanFree writeDescriptor :=
  ⟨⟨trivial, trivial⟩, writeCopies_scanFree, trivial⟩

theorem writeDescriptors_scanFree : ScanFree writeDescriptors := writeDescriptor_scanFree

theorem ExpandDescriptors_private_single_descriptor (B : ℕ) (s : Store) (hstore : StoreValuesLe B s)
    (hbase : 63 < s 47) (hp : 63 < s 45) (hp' : s 45+2 ≤ s 47)
    (hd : s 47+s (s 45)*s (s 45+1) ≤ B) (ha : s 48+s (s 45)*s (s 45+1) ≤ B) :
    let t := writeDescriptor.eval s
    (t 45 = s 45+2 ∧ RowsAppended DescriptorRun s t
      (rowsFrom (s 48) (List.replicate (s (s 45+1)) (s (s 45))))) ∧
      ProgramBoundedIn B s writeDescriptor := by
  let t := loadDescriptor.eval s
  let u := writeCopies.eval t
  let v := writeReg u 45 (u 45+2)
  have h47 : s 47 ≤ B := hstore 47
  have hB : 64 ≤ B := le_trans hbase (hstore 47)
  have ht : t = writeReg (writeReg s 49 (s (s 45))) 50 (s (s 45+1)) := by
    simp [t, loadDescriptor, eval_seq, eval_assign, Expr.eval, writeReg_diff,
      show s 45+1 ≠ 49 by omega]
  have htFrame (r : ℕ) (h49 : r ≠ 49) (h50 : r ≠ 50) : t r = s r := by
    simp [ht, writeReg_diff, h49, h50]
  have ht47 : t 47 = s 47 := htFrame 47 (by decide) (by decide)
  have ht48 : t 48 = s 48 := htFrame 48 (by decide) (by decide)
  have ht49 : t 49 = s (s 45) := by simp [ht, writeReg_diff]
  have ht50 : t 50 = s (s 45+1) := by simp [ht]
  have ht45 : t 45 = s 45 := htFrame 45 (by decide) (by decide)
  have hLoad : ProgramBoundedIn B s loadDescriptor := by
    simp only [loadDescriptor, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨⟨show 49 ≤ B by omega, show 45 ≤ B by omega, hstore 45⟩,
      by
        have he : (writeReg s 49 (s (s 45))) 45 = s 45 := by simp [writeReg_diff]
        exact ⟨show 50 ≤ B by omega, ⟨show 45 ≤ B by omega, show 1 ≤ B by omega,
          show (writeReg s 49 (s (s 45))) 45+1 ≤ B by omega⟩,
          show (writeReg s 49 (s (s 45))) 45+1 ≤ B by omega⟩⟩
  have htStore : StoreValuesLe B t :=
    program_eval_storeValuesLe s loadDescriptor (by omega) hstore hLoad ⟨trivial, trivial⟩
  obtain ⟨hCopy, hCopyBound⟩ := writeCopies_correct_bounded B t htStore
    (by omega) (by rw [ht47, ht49, ht50]; exact hd) (by rw [ht48, ht49, ht50]; exact ha)
  have hu45 : u 45 = s 45 :=
    (hCopy.frame 45 (by decide) (Or.inl (by omega))).trans ht45
  have hInc : ProgramBoundedIn B u (.assign 45 (.add (.reg 45) (.const 2))) :=
    ⟨show 45 ≤ B by omega, show 45 ≤ B by omega, show 2 ≤ B by omega,
      show u 45+2 ≤ B by omega⟩
  simp only [writeDescriptor, eval_seq, eval_assign, Expr.eval]
  change (v 45 = s 45+2 ∧ RowsAppended DescriptorRun s v _) ∧ _
  refine ⟨⟨by simp [v, hu45], ?_⟩, ⟨hLoad, hCopyBound, hInc⟩⟩
  rw [← ht48, ← ht49, ← ht50]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : u 47 = t 47 + (rowsFrom (t 48) (List.replicate (t 50) (t 49))).length :=
      hCopy.address
    rw [show v 47 = u 47 by exact writeReg_diff _ _ _ _ (by decide), hh, ht47]
  · have hh : u 48 = t 48 + (rowsFrom (t 48) (List.replicate (t 50) (t 49))).length :=
      hCopy.state
    calc
      v 48 = u 48 := writeReg_diff _ _ _ _ (by decide)
      _ = t 48 + (rowsFrom (t 48) (List.replicate (t 50) (t 49))).length := hh
      _ = s 48 + (rowsFrom (t 48) (List.replicate (t 50) (t 49))).length :=
        congrArg (· + _) ht48
  · intro j hj
    exact (writeReg_diff _ _ _ _ (by omega : s 47+j ≠ 45)).trans
      (by rw [← ht47]; exact hCopy.read j hj)
  · intro r hr hr'
    exact (writeReg_diff _ _ _ _ hr.2.1).trans
      ((hCopy.frame r hr.1 (by simpa only [ht47] using hr')).trans
        (htFrame r hr.2.2.1 hr.2.2.2))

theorem ExpandDescriptors_private_descriptor_loop (B : ℕ) (cs : List (ℕ × ℕ)) (s : Store)
    (hstore : StoreValuesLe B s) (hbase : 63 < s 45)
    (hp : s 45+2*cs.length ≤ s 47) (hdata : DescriptorData s (s 45) cs)
    (hd : s 47+(expandedLengths cs).sum ≤ B) (ha : s 48+(expandedLengths cs).sum ≤ B) :
    let t := loopEval writeDescriptor cs.length s
    (t 45 = s 45+2*cs.length ∧
      RowsAppended DescriptorRun s t (rowsFrom (s 48) (expandedLengths cs))) ∧
    ∀ j, j < cs.length → ProgramBoundedIn B (loopEval writeDescriptor j s) writeDescriptor := by
  induction cs generalizing s with
  | nil =>
    simpa [rowsFrom, expandedLengths] using RowsAppended.nil DescriptorRun s
  | cons dm cs ih =>
    have hsplit : expandedLengths (dm :: cs) =
        List.replicate dm.2 dm.1 ++ expandedLengths cs := rfl
    have hsum : (List.replicate dm.2 dm.1).sum = dm.1*dm.2 := by simp [Nat.mul_comm]
    rw [hsplit, List.sum_append, hsum] at hd ha
    have hlen : (rowsFrom (s 48) (List.replicate dm.2 dm.1)).length = dm.1*dm.2 := by
      simp [Nat.mul_comm]
    have hval0 : s (s 45) = dm.1 := by
      simpa [descriptorWords] using hdata 0 (by simp [descriptorWords])
    have hval1 : s (s 45+1) = dm.2 := by
      simpa [descriptorWords] using hdata 1 (by simp [descriptorWords])
    have hp' : s 45+2 ≤ s 47 := by simp only [List.length_cons, Nat.mul_succ] at hp; omega
    let t := writeDescriptor.eval s
    obtain ⟨⟨ht45, ht⟩, hb⟩ := ExpandDescriptors_private_single_descriptor B s hstore (by omega) hbase hp'
      (by rw [hval0, hval1]; omega) (by rw [hval0, hval1]; omega)
    change t 45 = s 45+2 at ht45
    rw [hval0, hval1] at ht
    change RowsAppended DescriptorRun s t (rowsFrom (s 48) (List.replicate dm.2 dm.1)) at ht
    have ht47 : t 47 = s 47+dm.1*dm.2 := by simpa only [hlen] using ht.address
    have ht48 : t 48 = s 48+dm.1*dm.2 := by simpa only [hlen] using ht.state
    have htData : DescriptorData t (t 45) cs := by
      intro j hj
      have hnear : 63 < t 45+j := by omega
      have haddr : t 45+j < s 47 := by
        rw [descriptorWords_length] at hj
        simp only [List.length_cons, Nat.mul_succ] at hp
        omega
      rw [ht.frame _ ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
        (Or.inl haddr), ht45, Nat.add_assoc]
      have hnext : 2+j < (descriptorWords (dm :: cs)).length := by
        simp only [descriptorWords_length, List.length_cons, Nat.mul_succ] at hj ⊢
        omega
      have hh := hdata (2+j) hnext
      simpa [descriptorWords, List.getElem_append_right, Nat.add_comm] using hh
    have hB : 1 ≤ B := le_trans (by omega : 1 ≤ s 45) (hstore 45)
    have htStore := program_eval_storeValuesLe s writeDescriptor hB hstore hb writeDescriptor_scanFree
    obtain ⟨⟨hu45, hu⟩, huB⟩ := ih t htStore (by omega)
      (by simp only [List.length_cons, Nat.mul_succ] at hp; omega)
      htData (by omega) (by omega)
    have hcat := ht.append hu (fun r hr =>
      ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩)
    simp only [List.length_cons, loopEval_succ, hsplit]
    refine ⟨⟨by rw [hu45, ht45, Nat.mul_succ]; omega, ?_⟩, ?_⟩
    · rw [rowsFrom_append, hsum]
      simpa only [ht48] using hcat
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using hb
      | succ j =>
        rw [loopEval_succ]
        exact huB j (by omega)

theorem writeDescriptors_correct_bounded (B : ℕ) (s : Store) (cs : List (ℕ × ℕ))
    (hstore : StoreValuesLe B s) (hbase : 63 < s 45) (hp : s 45+2*cs.length ≤ s 47)
    (hc : s 46 = cs.length) (hdata : DescriptorData s (s 45) cs)
    (hd : s 47+(expandedLengths cs).sum ≤ B) (ha : s 48+(expandedLengths cs).sum ≤ B) :
    (writeDescriptors.eval s 45 = s 45+2*cs.length ∧
      RowsAppended DescriptorRun s (writeDescriptors.eval s)
        (rowsFrom (s 48) (expandedLengths cs))) ∧ ProgramBoundedIn B s writeDescriptors := by
  obtain ⟨h, hb⟩ := ExpandDescriptors_private_descriptor_loop B cs s hstore hbase hp hdata hd ha
  simp only [writeDescriptors, eval_forN, Expr.eval, programBoundedIn_forN_iff, hc]
  exact ⟨h, show 46 ≤ B by have := hstore 45; omega, hb⟩

end ExplicitDivision.TheoremOne
