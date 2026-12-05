module

public import Mathlib
public import ExplicitDivision.OutputABI
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Consecutive cycle blocks as explicit successor rows. Register 47 is the
next row address, 48 the next state label and 49 the current cycle length.
Register 51 is the row index inside one cycle. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section33

def cycleRows (start d : ℕ) : List ℕ :=
  List.ofFn fun i : Fin d => if i.val + 1 = d then start else start + i.val + 1

@[simp] theorem cycleRows_length (start d : ℕ) : (cycleRows start d).length = d := by
  simp [cycleRows]

def rowsFrom (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => cycleRows start d ++ rowsFrom (start+d) ds

@[simp] theorem rowsFrom_length (start : ℕ) (ds : List ℕ) :
    (rowsFrom start ds).length = ds.sum := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih => simp [rowsFrom, ih]

theorem rowsFrom_append (start : ℕ) (ds es : List ℕ) :
    rowsFrom start (ds ++ es) = rowsFrom start ds ++ rowsFrom (start+ds.sum) es := by
  induction ds generalizing start with
  | nil => simp [rowsFrom]
  | cons d ds ih => simp [rowsFrom, ih, Nat.add_assoc, List.append_assoc]

abbrev CellRun (r : ℕ) : Prop := r ≠ 47 ∧ r ≠ 48 ∧ r ≠ 51

structure RowsAppended (F : ℕ → Prop) (s t : Store) (xs : List ℕ) : Prop where
  address : t 47 = s 47 + xs.length
  state : t 48 = s 48 + xs.length
  read : ∀ i (hi : i < xs.length), t (s 47+i) = xs[i]
  frame : ∀ r, F r → r < s 47 ∨ s 47+xs.length ≤ r → t r = s r

theorem RowsAppended.nil (F : ℕ → Prop) (s : Store) : RowsAppended F s s [] :=
  ⟨by simp, by simp, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ _ => rfl⟩

theorem RowsAppended.weaken {F G : ℕ → Prop} {s t : Store} {xs : List ℕ}
    (h : RowsAppended F s t xs) (hf : ∀ r, G r → F r) : RowsAppended G s t xs :=
  ⟨h.address, h.state, h.read, fun r hr => h.frame r (hf r hr)⟩

theorem RowsAppended.append {F : ℕ → Prop} {s t u : Store} {xs ys : List ℕ}
    (h : RowsAppended F s t xs) (h' : RowsAppended F t u ys)
    (hmem : ∀ r, s 47 ≤ r → F r) : RowsAppended F s u (xs++ys) := by
  have ht := h.address
  refine ⟨by rw [h'.address, h.address, List.length_append]; omega,
    by rw [h'.state, h.state, List.length_append]; omega, ?_, ?_⟩
  · intro j hj
    by_cases hlt : j < xs.length
    · rw [List.getElem_append_left hlt, h'.frame _ (hmem _ (by omega)) (Or.inl (by omega))]
      exact h.read j hlt
    · have hlt' : j-xs.length < ys.length := by simp only [List.length_append] at hj; omega
      rw [List.getElem_append_right (by omega)]
      have hh := h'.read (j-xs.length) hlt'
      have he : t 47+(j-xs.length) = s 47+j := by omega
      rwa [he] at hh
  · intro r hr hr'
    simp only [List.length_append] at hr'
    rcases hr' with hb | ha
    · exact (h'.frame r hr (Or.inl (by omega))).trans (h.frame r hr (Or.inl hb))
    · exact (h'.frame r hr (Or.inr (by omega))).trans (h.frame r hr (Or.inr (by omega)))

def cycleRowAddress : Expr := .add (.reg 47) (.reg 51)

def cycleRowIndex : Expr := .add (.reg 51) (.const 1)

def writeCycleCell : Program :=
  .ifNZ (.eq cycleRowIndex (.reg 49)) (.assignInd cycleRowAddress (.reg 48))
    (.assignInd cycleRowAddress (.add (.reg 48) cycleRowIndex))

def advanceCycle : Program :=
  .seq (.assign 47 (.add (.reg 47) (.reg 49))) (.assign 48 (.add (.reg 48) (.reg 49)))

def writeCycleRows : Program := .seq (forCnt 51 49 writeCycleCell) advanceCycle

theorem ExpandCycles_private_writeCycleCell_scanFree : ScanFree writeCycleCell := ⟨trivial, trivial⟩

theorem writeCycleRows_scanFree : ScanFree writeCycleRows :=
  ⟨ScanFree_forCnt ExpandCycles_private_writeCycleCell_scanFree, trivial, trivial⟩

theorem ExpandCycles_private_writeCycleCell_eval (s : Store) :
    writeCycleCell.eval s = writeReg s (s 47+s 51)
      (if s 51+1 = s 49 then s 48 else s 48+(s 51+1)) := by
  by_cases h : s 51+1 = s 49 <;>
    simp [writeCycleCell, cycleRowAddress, cycleRowIndex, Expr.eval, eval_assignInd, h]

theorem ExpandCycles_private_writeCycleCell_bounded (B : ℕ) (s : Store) (hb : 51 ≤ B)
    (hi : s 51 < s 49) (hd : s 47+s 49 ≤ B) (ha : s 48+s 49 ≤ B) :
    ProgramBoundedIn B s writeCycleCell := by
  have hc : ExprBoundedIn B s cycleRowAddress :=
    ⟨show 47 ≤ B by omega, hb, show s 47+s 51 ≤ B by omega⟩
  have hp : ExprBoundedIn B s cycleRowIndex :=
    ⟨hb, show 1 ≤ B by omega, show s 51+1 ≤ B by omega⟩
  have hl : ExprBoundedIn B s (.reg 48) := show 48 ≤ B by omega
  have haddr : cycleRowAddress.eval s ≤ B := show s 47+s 51 ≤ B by omega
  exact ⟨⟨hp, show 49 ≤ B by omega⟩, ⟨hc, hl, haddr⟩,
    ⟨hc, ⟨hl, hp, show s 48+(s 51+1) ≤ B by omega⟩, haddr⟩⟩

theorem writeCycleRows_correct_bounded (B : ℕ) (s : Store)
    (hstore : StoreValuesLe B s) (hbase : 63 < s 47)
    (hd : s 47+s 49 ≤ B) (ha : s 48+s 49 ≤ B) :
    RowsAppended CellRun s (writeCycleRows.eval s) (cycleRows (s 48) (s 49)) ∧
      ProgramBoundedIn B s writeCycleRows := by
  let d := s 49
  let o := s 47
  let a := s 48
  let rows := cycleRows a d
  let Q (τ : Store) : Prop :=
    ∀ r, r ≠ 51 → r < o ∨ o+d ≤ r → τ r = s r
  let P (k : ℕ) (τ : Store) : Prop :=
    ∀ i (hi : i < rows.length), i < k → τ (o+i) = rows[i]
  have hqb {τ : Store} (h : Q τ) : τ 47 = o ∧ τ 48 = a ∧ τ 49 = d :=
    ⟨h 47 (by decide) (Or.inl (by omega)), h 48 (by decide) (Or.inl (by omega)),
      h 49 (by decide) (Or.inl (by omega))⟩
  have hd' : d < B := by omega
  have hrowLen : rows.length = d := cycleRows_length _ _
  have hx : CntStep 51 49 writeCycleCell d B Q P := by
    refine ⟨by decide, by omega, hd', by omega, ExpandCycles_private_writeCycleCell_scanFree, ?_, ?_,
      fun _ h => (hqb h).2.2, ?_, ?_⟩
    · intro τ v h r hr hb
      rw [writeReg_diff _ _ _ _ hr, h r hr hb]
    · intro j τ v h i hi hij
      rw [writeReg_diff _ _ _ _ (by omega : o+i ≠ 51), h i hi hij]
    · intro j hj τ hjτ hq hp _
      obtain ⟨ho, haa, hlen⟩ := hqb hq
      have hw : writeCycleCell.eval τ =
          writeReg τ (o+j) (if j+1=d then a else a+(j+1)) := by
        rw [ExpandCycles_private_writeCycleCell_eval, ho, haa, hlen, hjτ]
      have hframe (r : ℕ) (hr : r ≠ o+j) : writeCycleCell.eval τ r = τ r := by
        rw [hw, writeReg_diff _ _ _ _ hr]
      refine ⟨?_, (hframe 51 (by omega)).trans hjτ, ?_⟩
      · intro r hr hb
        rw [hframe r (by omega), hq r hr hb]
      · intro i hi hij
        by_cases he : i = j
        · subst i
          rw [hw, writeReg_same]
          simp [rows, cycleRows, Nat.add_assoc]
        · rw [hframe _ (by omega), hp i hi (by omega)]
    · intro j hj τ hjτ hq _ _
      obtain ⟨ho, haa, hlen⟩ := hqb hq
      exact ExpandCycles_private_writeCycleCell_bounded B τ (by omega) (by omega) (by omega) (by omega)
  have hQ : Q s := fun _ _ _ => rfl
  have h := forCnt_eval hx s hQ (by intro i hi h; omega) hstore
  have hb := forCnt_bounded hx s hQ (by intro i hi h; omega) hstore
  let t := (forCnt 51 49 writeCycleCell).eval s
  have htQ : Q t := h.1
  have htP : P d t := h.2.1
  obtain ⟨ht47, ht48, ht49⟩ := hqb htQ
  let u := writeReg (writeReg t 47 (o+d)) 48 (a+d)
  have he : writeCycleRows.eval s = u := by
    simp only [writeCycleRows, advanceCycle, eval_seq, eval_assign, Expr.eval]
    change writeReg (writeReg t 47 (t 47+t 49)) 48
      ((writeReg t 47 (t 47+t 49)) 48 + (writeReg t 47 (t 47+t 49)) 49) = u
    rw [writeReg_diff _ _ _ _ (by decide : (48 : ℕ) ≠ 47),
      writeReg_diff _ _ _ _ (by decide : (49 : ℕ) ≠ 47), ht47, ht48, ht49]
  have hpost : ProgramBoundedIn B t advanceCycle := by
    have hh : ProgramBoundedIn B (writeReg t 47 (t 47+t 49))
        (.assign 48 (.add (.reg 48) (.reg 49))) := by
      exact ⟨show 48 ≤ B by omega, show 48 ≤ B by omega, show 49 ≤ B by omega,
        show (writeReg t 47 (t 47+t 49)) 48 + (writeReg t 47 (t 47+t 49)) 49 ≤ B by
          simp [writeReg_diff, ht48, ht49, a, d, ha]⟩
    simp only [advanceCycle, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨⟨show 47 ≤ B by omega, show 47 ≤ B by omega, show 49 ≤ B by omega,
      show t 47+t 49 ≤ B by omega⟩, hh⟩
  refine ⟨?_, ⟨hb, hpost⟩⟩
  rw [he]
  change RowsAppended _ s u rows
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [u, writeReg_diff, hrowLen, o]
  · simp [u, hrowLen, a]
  · intro i hi
    have hh := htP i hi (by omega)
    unfold u
    rw [writeReg_diff _ _ _ _ (by omega : o+i ≠ 48),
      writeReg_diff _ _ _ _ (by omega : o+i ≠ 47)]
    exact hh
  · intro r hf hr
    unfold CellRun at hf
    exact (writeReg_diff _ _ _ _ hf.2.1).trans
      ((writeReg_diff _ _ _ _ hf.1).trans (htQ r hf.2.2 (by simpa only [hrowLen] using hr)))

def writeCopies : Program := .forN (.reg 50) writeCycleRows

theorem writeCopies_scanFree : ScanFree writeCopies := writeCycleRows_scanFree

theorem ExpandCycles_private_repeatRows_length (a d k : ℕ) :
    (rowsFrom a (List.replicate k d)).length = d*k := by
  simp [Nat.mul_comm]

theorem ExpandCycles_private_writeCopies_loop (B k : ℕ) (s : Store) (hstore : StoreValuesLe B s)
    (hbase : 63 < s 47) (hd : s 47+s 49*k ≤ B) (ha : s 48+s 49*k ≤ B) :
    RowsAppended CellRun s (loopEval writeCycleRows k s)
      (rowsFrom (s 48) (List.replicate k (s 49))) ∧
    ∀ j, j < k → ProgramBoundedIn B (loopEval writeCycleRows j s) writeCycleRows := by
  induction k generalizing s with
  | zero =>
    simpa only [loopEval_zero, List.replicate_zero, rowsFrom, Nat.not_lt_zero, false_implies,
      implies_true, and_true] using RowsAppended.nil CellRun s
  | succ k ih =>
    rw [Nat.mul_succ] at hd ha
    let t := writeCycleRows.eval s
    obtain ⟨ht, htBound⟩ := writeCycleRows_correct_bounded B s hstore hbase
      (by omega) (by omega)
    have ht47 : t 47 = s 47+s 49 := by simpa only [cycleRows_length] using ht.address
    have ht48 : t 48 = s 48+s 49 := by simpa only [cycleRows_length] using ht.state
    have ht49 : t 49 = s 49 := ht.frame _ (by decide) (Or.inl (by omega))
    have htStore : StoreValuesLe B t :=
      program_eval_storeValuesLe s writeCycleRows (by omega) hstore htBound writeCycleRows_scanFree
    obtain ⟨hh, hb⟩ := ih t htStore (by omega) (by rw [ht47, ht49]; omega)
      (by rw [ht48, ht49]; omega)
    have hcat := ht.append hh (fun r hr => ⟨by omega, by omega, by omega⟩)
    refine ⟨?_, ?_⟩
    · rw [loopEval_succ]
      simpa only [ht48, ht49, List.replicate_succ, rowsFrom] using hcat
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using htBound
      | succ j =>
        rw [loopEval_succ]
        exact hb j (by omega)

theorem writeCopies_correct_bounded (B : ℕ) (s : Store) (hstore : StoreValuesLe B s)
    (hbase : 63 < s 47) (hd : s 47+s 49*s 50 ≤ B) (ha : s 48+s 49*s 50 ≤ B) :
    RowsAppended CellRun s (writeCopies.eval s) (rowsFrom (s 48) (List.replicate (s 50) (s 49))) ∧
    ProgramBoundedIn B s writeCopies := by
  obtain ⟨h, hb⟩ := ExpandCycles_private_writeCopies_loop B (s 50) s hstore hbase hd ha
  simp only [writeCopies, eval_forN, Expr.eval, programBoundedIn_forN_iff]
  exact ⟨h, show 50 ≤ B by omega, hb⟩

end ExplicitDivision.TheoremOne

