module

public import Mathlib
public import ExplicitDivision.CountingHistogramMachine

/-! Compare the marks of the product with the marks of the target at every
relevant exponent, including zero for the state-count equation. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev countCoreAddress (r : ℕ) : Prop :=
  r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 10 ∨ r = 22 ∨ r = 28 ∨ 50 ≤ r

def CountCore (s t : Store) : Prop := ∀ r, countCoreAddress r → t r = s r

theorem CountingExponentMachine_private_core_high {r : ℕ} (h : 50 ≤ r) : countCoreAddress r := by
  unfold countCoreAddress
  omega

theorem CountingExponentMachine_private_core_ne {r : ℕ}
    (hr : countCoreAddress r) {k : ℕ}
    (hk : k = 4 ∨ k = 15 ∨ k = 29 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 46 ∨ k = 47 ∨ k = 48) :
    r ≠ k := by
  unfold countCoreAddress at hr
  omega

def prepareExponent : Program :=
  .seq (marksLoaded 9 6 4)
    (.seq (.assign 29 (.reg 48))
      (.seq (marksLoaded 10 7 4) markHistogram))

def compareExponent : Program :=
  .seq prepareExponent (requireTrue (.eq (.mul (.reg 29) (.reg 33)) (.reg 48)))

def compareAllExponents : Program := forCnt 4 28 compareExponent

theorem prepareExponent_scanFree : ScanFree prepareExponent :=
  ⟨marksLoaded_scanFree _ _ _,trivial,marksLoaded_scanFree _ _ _,markHistogram_scanFree⟩

theorem compareExponent_scanFree : ScanFree compareExponent :=
  ⟨prepareExponent_scanFree,trivial,trivial⟩

theorem compareAllExponents_scanFree : ScanFree compareAllExponents :=
  ScanFree_forCnt compareExponent_scanFree

structure ExponentData (s : Store) (A T : SuccessorTable) (v : ℕ → ℕ) (B : ℕ) : Prop where
  tableA : TableAt s 9 6 A
  tableB : TableAt s 10 7 T
  exponentCount : s 28 = T.size+1
  baseA : 50 ≤ s 9
  baseB : 50 ≤ s 10
  baseHist : 50 ≤ s 22
  endA : s 9+A.size ≤ B
  endB : s 10+T.size ≤ B
  endHist : multiplicityBase s+T.size ≤ B
  entries : ∀ i < T.size, s (multiplicityBase s+i) = v i
  entryBound : ∀ i < T.size, v i ≤ T.size+1
  sumBound : T.size*(T.size*(T.size+1)) ≤ B
  productBound : A.size*(T.size*(T.size*(T.size+1))) ≤ B

theorem CountingExponentMachine_private_core_table {s t : Store} {n a : ℕ} {T : SuccessorTable}
    (hs : CountCore s t) (ha : countCoreAddress a) (hn : countCoreAddress n)
    (hbase : 50 ≤ s a) (hT : TableAt s a n T) : TableAt t a n T := by
  refine ⟨(hs n hn).trans hT.size_eq,?_⟩
  intro i
  unfold cell
  rw [hs a ha,hs _ (CountingExponentMachine_private_core_high (by omega))]
  exact hT.row _

theorem ExponentData.transfer {s t : Store} {A T : SuccessorTable} {v : ℕ → ℕ} {B : ℕ}
    (d : ExponentData s A T v B) (h : CountCore s t) : ExponentData t A T v B := by
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h22 := h 22 (by decide)
  have h7 := h 7 (by decide)
  have hbase : multiplicityBase t = multiplicityBase s := by simp [multiplicityBase,h22,h7]
  refine ⟨CountingExponentMachine_private_core_table h (by decide) (by decide) d.baseA d.tableA,
    CountingExponentMachine_private_core_table h (by decide) (by decide) d.baseB d.tableB,
    (h 28 (by decide)).trans d.exponentCount,?_,?_,?_,?_,?_,?_,?_,d.entryBound,d.sumBound,d.productBound⟩
  · rw [h9]; exact d.baseA
  · rw [h10]; exact d.baseB
  · rw [h22]; exact d.baseHist
  · rw [h9]; exact d.endA
  · rw [h10]; exact d.endB
  · rw [hbase]; exact d.endHist
  · intro j hj
    have hh := d.baseHist
    rw [hbase,h _ (CountingExponentMachine_private_core_high (by unfold multiplicityBase; omega))]
    exact d.entries j hj

theorem CountingExponentMachine_private_tableMarks_le (T : SuccessorTable) (m : ℕ) : tableMarks T m ≤ T.size := by
  rw [← markPrefix_all]
  exact markPrefix_le _ _ _

theorem CountingExponentMachine_private_prepareExponent_correct_bounded {s : Store} {A T : SuccessorTable} {v : ℕ → ℕ} {B : ℕ}
    (d : ExponentData s A T v B) (hV : StoreValuesLe B s) :
    let t := prepareExponent.eval s
    (t 29 = tableMarks A (s 4) ∧ t 48 = tableMarks T (s 4) ∧ t 33 = rowMark v (s 4) T.size ∧
      t 15 = s 15 ∧ t 4 = s 4 ∧ CountCore s t) ∧ ProgramBoundedIn B s prepareExponent := by
  let a := (marksLoaded 9 6 4).eval s
  let b := writeReg a 29 (a 48)
  let c := (marksLoaded 10 7 4).eval b
  let t := markHistogram.eval c
  have hA := d.endA
  have hAB : marksReg+A.size+1 ≤ B := by change 48+A.size+1 ≤ B; have := d.baseA; omega
  have hBB : marksReg+T.size+1 ≤ B := by change 48+T.size+1 ≤ B; have := d.baseB; have := d.endB; omega
  have hB : 50 ≤ B := by have := d.baseA; omega
  have ha := marksLoaded_correct_bounded 9 6 4 B d.tableA (by decide) (by decide) (by decide)
    (by change 48 < s 9; have := d.baseA; omega) d.endA hAB hV
  have frameA (r : ℕ) (h1 : r ≠ 46) (h2 : r ≠ 47) (h3 : r ≠ 48) : a r = s r :=
    ha.2.1 r h1 h2 h3
  have haV : StoreValuesLe B a :=
    program_eval_storeValuesLe _ _ (by omega) hV ha.2.2 (marksLoaded_scanFree _ _ _)
  have hbV : StoreValuesLe B b := storeValuesLe_writeReg haV 29 (haV 48)
  have hb9 : CountCore s b := by
    intro r hr
    exact (writeReg_diff _ _ _ _ (CountingExponentMachine_private_core_ne hr (by decide))).trans
      (frameA r (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide)))
  have dB := d.transfer hb9
  have hb4 : b 4 = s 4 :=
    (writeReg_diff _ _ _ _ (by decide)).trans (frameA _ (by decide) (by decide) (by decide))
  have hb15 : b 15 = s 15 :=
    (writeReg_diff _ _ _ _ (by decide)).trans (frameA _ (by decide) (by decide) (by decide))
  have hb29 : b 29 = tableMarks A (s 4) := (writeReg_same ..).trans ha.1
  have hc := marksLoaded_correct_bounded 10 7 4 B dB.tableB (by decide) (by decide) (by decide)
    (by change 48 < b 10; have := dB.baseB; omega) dB.endB hBB hbV
  have frameC (r : ℕ) (h1 : r ≠ 46) (h2 : r ≠ 47) (h3 : r ≠ 48) : c r = b r :=
    hc.2.1 r h1 h2 h3
  have hcV : StoreValuesLe B c :=
    program_eval_storeValuesLe _ _ (by omega) hbV hc.2.2 (marksLoaded_scanFree _ _ _)
  have hcCore : CountCore s c := fun r hr =>
    (frameC r (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide))).trans
      (hb9 r hr)
  have dC := d.transfer hcCore
  have hc4 : c 4 = s 4 := (frameC _ (by decide) (by decide) (by decide)).trans hb4
  have ht := markHistogram_correct_bounded c T.size (s 4) B v dC.tableB.size_eq hc4
    (hV 4) (by have := dC.baseHist; omega) dC.endHist dC.entries dC.entryBound dC.sumBound hcV
  have frameT (r : ℕ) (h1 : r ≠ 31) (h2 : r ≠ 32) (h3 : r ≠ 33) : t r = c r :=
    ht.2.1 r h1 h2 h3
  have hex : prepareExponent.eval s = t := by
    simp [prepareExponent,eval_seq,eval_assign,Expr.eval,a,b,c,t]
  dsimp only
  rw [hex]
  refine ⟨⟨?_,?_,ht.1,?_,?_,?_⟩,?_⟩
  · exact (frameT _ (by decide) (by decide) (by decide)).trans
      ((frameC _ (by decide) (by decide) (by decide)).trans hb29)
  · exact (frameT _ (by decide) (by decide) (by decide)).trans (hc.1.trans (by rw [hb4]))
  · exact (frameT _ (by decide) (by decide) (by decide)).trans
      ((frameC _ (by decide) (by decide) (by decide)).trans hb15)
  · exact (frameT _ (by decide) (by decide) (by decide)).trans hc4
  · intro r hr
    exact (frameT r (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide)) (CountingExponentMachine_private_core_ne hr (by decide))).trans (hcCore r hr)
  · refine ⟨ha.2.2,⟨show 29 ≤ B by omega,show 48 ≤ B by omega⟩,?_,?_⟩
    · simpa only [eval_assign,Expr.eval,b] using hc.2.2
    · simpa only [eval_assign,Expr.eval,b,c] using ht.2.2

theorem CountingExponentMachine_private_compareExponent_step {s : Store} {A T : SuccessorTable} {v : ℕ → ℕ} {B m : ℕ}
    (d : ExponentData s A T v B) (hm : s 4 = m) (hV : StoreValuesLe B s) :
    let t := compareExponent.eval s
    (t 15 = 1 ↔ s 15 = 1 ∧ tableMarks A m * rowMark v m T.size = tableMarks T m) ∧
      t 4 = m ∧ CountCore s t ∧ ProgramBoundedIn B s compareExponent := by
  let u := prepareExponent.eval s
  have h := CountingExponentMachine_private_prepareExponent_correct_bounded d hV
  obtain ⟨⟨h29,h48,h33,h15,h4,hkeep⟩,hb⟩ := h
  have ha : u 29 = tableMarks A m := h29.trans (by rw [hm])
  have ht : u 48 = tableMarks T m := h48.trans (by rw [hm])
  have hs : u 33 = rowMark v m T.size := h33.trans (by rw [hm])
  have hB : 50 ≤ B := by have := d.baseA; have := d.endA; omega
  have hprod : u 29*u 33 ≤ B := by
    rw [ha,hs]
    exact (Nat.mul_le_mul (CountingExponentMachine_private_tableMarks_le A m) (rowMark_le _ _ _ _ le_rfl d.entryBound)).trans d.productBound
  have htest : ProgramBoundedIn B u
      (requireTrue (.eq (.mul (.reg 29) (.reg 33)) (.reg 48))) := by
    exact ⟨⟨⟨show 29 ≤ B by omega,show 33 ≤ B by omega,hprod⟩,show 48 ≤ B by omega⟩,
      trivial,show 15 ≤ B by omega,Nat.zero_le _⟩
  have hex : compareExponent.eval s =
      if u 29*u 33 = u 48 then u else writeReg u 15 0 := by
    by_cases h : u 29*u 33 = u 48 <;>
      simp [compareExponent,eval_seq,requireTrue,Expr.eval,acceptReg,u,h,eval_assign]
  dsimp only
  refine ⟨?_,?_,?_,⟨hb,htest⟩⟩
  · rw [hex,ha,hs,ht]
    by_cases h : tableMarks A m * rowMark v m T.size = tableMarks T m
    · simp [h,show u 15 = s 15 from h15]
    · simp [h]
  · rw [hex]
    split
    · exact h4.trans hm
    · exact (writeReg_diff _ _ _ _ (by decide)).trans (h4.trans hm)
  · intro r hr
    rw [hex]
    split
    · exact hkeep r hr
    · exact (writeReg_diff _ _ _ _ (CountingExponentMachine_private_core_ne hr (by decide))).trans (hkeep r hr)

theorem compareAllExponents_correct_bounded {s : Store} {A T : SuccessorTable} {v : ℕ → ℕ} {B : ℕ}
    (d : ExponentData s A T v B) (hV : StoreValuesLe B s) :
    let t := compareAllExponents.eval s
    (t 15 = 1 ↔ s 15 = 1 ∧ ∀ m ≤ T.size,
      tableMarks A m * rowMark v m T.size = tableMarks T m) ∧
      ProgramBoundedIn B s compareAllExponents := by
  let Q : Store → Prop := CountCore s
  let H : ℕ → Prop := fun m => tableMarks A m * rowMark v m T.size = tableMarks T m
  have hB : 50+T.size ≤ B := by have := d.baseB; have := d.endB; omega
  have hall : Checked B Q compareAllExponents (∀ j < T.size+1, H j) := by
    apply Checked.all (i := 4) (c := 28) (by decide) (by decide)
      (by omega) (by omega) (by omega) compareExponent_scanFree
    · intro t ht
      exact (ht 28 (by decide)).trans d.exponentCount
    · intro t x ht r hr
      rw [writeReg_diff _ _ _ _ (CountingExponentMachine_private_core_ne hr (by decide)),ht r hr]
    · intro j _ 
      refine ⟨compareExponent_scanFree,?_,?_,?_⟩
      · intro t ⟨ht,hj⟩ hv
        exact (CountingExponentMachine_private_compareExponent_step (d.transfer ht) hj hv).2.2.2
      · intro t ⟨ht,hj⟩ hv
        have h := CountingExponentMachine_private_compareExponent_step (d.transfer ht) hj hv
        exact ⟨fun r hr => (h.2.2.1 r hr).trans (ht r hr),h.2.1⟩
      · intro t ⟨ht,hj⟩ hv
        exact (CountingExponentMachine_private_compareExponent_step (d.transfer ht) hj hv).1
  exact ⟨by simpa only [Nat.lt_succ_iff] using hall.accepts s (fun _ _ => rfl) hV,
    hall.bounded s (fun _ _ => rfl) hV⟩

end ExplicitDivision.Counting



