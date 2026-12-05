module

public import Mathlib
public import ExplicitDivision.CountingRowsMachine

/-! Compute the weighted sum of the decoded entries whose lengths divide the
current exponent. Repeated subtraction uses at most the exponent many steps. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

def histDegree : Expr := .add (.reg 31) (.const 1)

def reduceRemainder : Program :=
  .ifNZ (.lt (.reg 32) histDegree) .skip (.assign 32 (.sub (.reg 32) histDegree))

def histogramRemainder : Program :=
  .seq (.assign 32 (.reg 4)) (.forN (.reg 4) reduceRemainder)

theorem CountingHistogramMachine_private_reduceRemainder_eval (s : Store) :
    reduceRemainder.eval s = if s 32 < s 31+1 then s else writeReg s 32 (s 32-(s 31+1)) := by
  by_cases h : s 32 < s 31+1 <;> simp [reduceRemainder,Expr.eval,h,histDegree,eval_assign]

theorem CountingHistogramMachine_private_reduceRemainder_loop_frame (s : Store) (k r : ℕ) (hr : r ≠ 32) :
    (loopEval reduceRemainder k s) r = s r := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ_snoc,CountingHistogramMachine_private_reduceRemainder_eval]; split <;> simp [ih,writeReg_diff _ _ _ _ hr]

theorem CountingHistogramMachine_private_reduceRemainder_small (s : Store) (n : ℕ) (h : s 32 < s 31+1) :
    loopEval reduceRemainder n s = s := by
  induction n with
  | zero => simp
  | succ n ih => rw [loopEval_succ,CountingHistogramMachine_private_reduceRemainder_eval,ite_eq_left h,ih]

theorem CountingHistogramMachine_private_reduceRemainder_loop_correct (s : Store) (n : ℕ) (h : s 32 ≤ n) :
    loopEval reduceRemainder n s 32 = s 32 % (s 31+1) := by
  induction n generalizing s with
  | zero =>
    have h0 : s 32 = 0 := by omega
    simp [h0]
  | succ n ih =>
    by_cases hl : s 32 < s 31+1
    · rw [CountingHistogramMachine_private_reduceRemainder_small _ _ hl,Nat.mod_eq_of_lt hl]
    · let t := writeReg s 32 (s 32-(s 31+1))
      have ht31 : t 31 = s 31 := writeReg_diff _ _ _ _ (by decide)
      have ht32 : t 32 = s 32-(s 31+1) := writeReg_same ..
      rw [loopEval_succ,CountingHistogramMachine_private_reduceRemainder_eval,ite_eq_right hl]
      change loopEval reduceRemainder n t 32 = _
      rw [ih t (by omega),ht31,ht32]
      exact (Nat.mod_eq_sub_mod (show s 31+1 ≤ s 32 by omega)).symm

theorem histogramRemainder_scanFree : ScanFree histogramRemainder :=
  ⟨trivial,trivial,trivial⟩

theorem histogramRemainder_correct_bounded (s : Store) (B : ℕ) (hB : 32 ≤ B)
    (hdeg : s 31+1 ≤ B) (hm : s 4 ≤ B) :
    let t := histogramRemainder.eval s
    t 32 = s 4 % (s 31+1) ∧ (∀ r ≠ 32, t r = s r) ∧ ProgramBoundedIn B s histogramRemainder := by
  let v := writeReg s 32 (s 4)
  have he : histogramRemainder.eval s = loopEval reduceRemainder (s 4) v := by
    simp [histogramRemainder,v,Expr.eval,eval_seq,eval_assign,writeReg_diff]
  have hv4 : v 4 = s 4 := writeReg_diff _ _ _ _ (by decide)
  have hv31 : v 31 = s 31 := writeReg_diff _ _ _ _ (by decide)
  have hv32 : v 32 = s 4 := writeReg_same ..
  have hcorrect := CountingHistogramMachine_private_reduceRemainder_loop_correct v (s 4) hv32.le
  have inv (k : ℕ) : loopEval reduceRemainder k v 32 ≤ s 4 := by
    induction k with
    | zero => simpa using hv32.le
    | succ k ih =>
      rw [loopEval_succ_snoc,CountingHistogramMachine_private_reduceRemainder_eval]
      split
      · exact ih
      · rw [writeReg_same]
        exact (Nat.sub_le _ _).trans ih
  dsimp only
  rw [he]
  refine ⟨by simpa only [hv31,hv32] using hcorrect,?_,?_⟩
  · intro r hr
    exact (CountingHistogramMachine_private_reduceRemainder_loop_frame v _ r hr).trans (writeReg_diff _ _ _ _ hr)
  · refine ⟨⟨hB,show 4 ≤ B by omega⟩,show 4 ≤ B by omega,?_⟩
    intro k _
    simp only [eval_assign,Expr.eval]
    change ProgramBoundedIn B (loopEval reduceRemainder k v) reduceRemainder
    let u := loopEval reduceRemainder k v
    have hu31 : u 31 = s 31 := (CountingHistogramMachine_private_reduceRemainder_loop_frame v k 31 (by decide)).trans hv31
    have hd : ExprBoundedIn B u histDegree := ⟨show 31 ≤ B by omega,show 1 ≤ B by omega,
      show u 31+1 ≤ B by rwa [hu31]⟩
    exact ⟨⟨hB,hd⟩,trivial,hB,hB,hd,(inv k).trans hm⟩

def rowWeight (v : ℕ → ℕ) (m i : ℕ) : ℕ :=
  if i+1 ∣ m then (i+1)*v i else 0

def rowMark (v : ℕ → ℕ) (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, rowWeight v m i

theorem rowMark_le (v : ℕ → ℕ) (m N k : ℕ) (hk : k ≤ N)
    (hv : ∀ i < N, v i ≤ N+1) :
    rowMark v m k ≤ k*(N*(N+1)) := by
  unfold rowMark
  calc
    _ ≤ ∑ _i ∈ Finset.range k, N*(N+1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hil := Finset.mem_range.mp hi
      unfold rowWeight
      split
      · exact Nat.mul_le_mul (by omega) (hv i (by omega))
      · exact Nat.zero_le _
    _ = _ := by simp

theorem rowMark_eq (N : ℕ) (v : ℕ → ℕ) (a : Histogram N)
    (ha : ∀ i : Fin N, v i.val = (a i).val) (m : ℕ) :
    rowMark v m N = histogramMarks a m := by
  rw [rowMark,← Fin.sum_univ_eq_sum_range]
  unfold histogramMarks
  exact Finset.sum_congr rfl fun i _ => by rw [rowWeight,ha]

def getMultiplicity : Expr :=
  .regInd (.add (.add (.reg 22) (.mul (.reg 7) (.reg 7))) (.reg 31))

def addWeight : Program :=
  .ifNZ (.eq (.reg 32) (.const 0))
    (.assign 33 (.add (.reg 33) (.mul histDegree getMultiplicity))) .skip

def markRow : Program := .seq histogramRemainder addWeight

def markHistogram : Program := .seq (.assign 33 (.const 0)) (forCnt 31 7 markRow)

theorem markHistogram_scanFree : ScanFree markHistogram :=
  ⟨trivial,ScanFree_forCnt ⟨histogramRemainder_scanFree,trivial,trivial⟩⟩

theorem markHistogram_correct_bounded (s : Store) (N m B : ℕ) (v : ℕ → ℕ)
    (hN : s 7 = N) (hm : s 4 = m) (hmB : m ≤ B)
    (hrows : 33 < s 22) (haddr : multiplicityBase s + N ≤ B)
    (hdata : ∀ i < N, s (multiplicityBase s+i) = v i)
    (hv : ∀ i < N, v i ≤ N+1) (hsum : N*(N*(N+1)) ≤ B)
    (hV : StoreValuesLe B s) :
    let t := markHistogram.eval s
    t 33 = rowMark v m N ∧ (∀ r, r ≠ 31 → r ≠ 32 → r ≠ 33 → t r = s r) ∧
      ProgramBoundedIn B s markHistogram := by
  let safe (r : ℕ) := r ≠ 31 ∧ r ≠ 32 ∧ r ≠ 33
  let Q : Store → Prop := fun t => ∀ r, safe r → t r = s r
  let P : ℕ → Store → Prop := fun j t => t 33 = rowMark v m j
  have hlow : 33 < multiplicityBase s := by unfold multiplicityBase; omega
  have hB : 34 ≤ B := by omega
  have hNB : N < B := by omega
  have keepWrite {t : Store} {r : ℕ} (hr : ¬ safe r) (x : ℕ) (ht : Q t) : Q (writeReg t r x) := by
    intro i hi
    rw [writeReg_diff _ _ _ _ (by rintro rfl; exact hr hi),ht i hi]
  have one (j : ℕ) (hj : j < N) (t : Store) (hj' : t 31 = j) (hq : Q t) (hp : P j t) :
      let u := markRow.eval t
      Q u ∧ u 31 = j ∧ P (j+1) u ∧ ProgramBoundedIn B t markRow := by
    let u := histogramRemainder.eval t
    have ht4 : t 4 = m := (hq 4 (by decide)).trans hm
    have hrem := histogramRemainder_correct_bounded t B (by omega) (by rw [hj']; omega)
      (by rwa [ht4])
    have hu32 : u 32 = m % (j+1) := by
      simpa only [hj',ht4] using hrem.1
    have qu : Q u := fun r hr => (hrem.2.1 r hr.2.1).trans (hq _ hr)
    have hu31 : u 31 = j := (hrem.2.1 _ (by decide)).trans hj'
    have hu33 : u 33 = rowMark v m j := (hrem.2.1 _ (by decide)).trans hp
    have hu7 : u 7 = N := (qu 7 (by decide)).trans hN
    have hu22 : u 22 = s 22 := qu 22 (by decide)
    have huA : multiplicityBase u = multiplicityBase s := by simp [multiplicityBase,hu7,hN,hu22]
    have hvalue : getMultiplicity.eval u = v j := by
      have he : getMultiplicity.eval u = u (multiplicityBase u+u 31) := rfl
      rw [he,huA,hu31,qu _ (by unfold safe multiplicityBase; omega),hdata j hj]
    have hdegree : histDegree.eval u = j+1 := by simp [histDegree,Expr.eval,hu31]
    have hstep : markRow.eval t =
        if j+1 ∣ m then writeReg u 33 (rowMark v m j+(j+1)*v j) else u := by
      simp only [markRow,eval_seq]
      change addWeight.eval u = _
      by_cases h : j+1 ∣ m
      · have hz := Nat.mod_eq_zero_of_dvd h
        have htest : u 32 = 0 := by rw [hu32,hz]
        simp [addWeight,eval_ifNZ,Expr.eval_eq,Expr.eval_reg,Expr.eval_const,htest,
          eval_assign,Expr.eval_add,Expr.eval_mul,hdegree,hvalue,hu33,h]
      · have hz : u 32 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero (hu32 ▸ h0))
        simp [addWeight,Expr.eval,hz,h]
    have hp' : P (j+1) (markRow.eval t) := by
      change markRow.eval t 33 = _
      have hr : rowMark v m (j+1) = rowMark v m j + rowWeight v m j := by
        simp only [rowMark,Finset.sum_range_succ]
      rw [hstep,hr,rowWeight]
      by_cases hh : j+1 ∣ m <;> simp [hh,hu33]
    refine ⟨?_,?_,hp',⟨hrem.2.2,?_⟩⟩
    · rw [hstep]
      split
      · exact keepWrite (by simp [safe]) _ qu
      · exact qu
    · rw [hstep]
      split
      · exact (writeReg_diff _ _ _ _ (by decide : (31 : ℕ) ≠ 33)).trans hu31
      · exact hu31
    · change ProgramBoundedIn B u addWeight
      have hNcap : s 22+N*N+N ≤ B := by simpa [multiplicityBase,hN] using haddr
      have hvA : ExprBoundedIn B u getMultiplicity := by
        unfold getMultiplicity
        simp only [ExprBoundedIn,Expr.eval,hu7,hu22,hu31]
        exact ⟨⟨⟨by omega,⟨by omega,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,by omega⟩
      have hvD : ExprBoundedIn B u histDegree := ⟨show 31 ≤ B by omega,show 1 ≤ B by omega,
        show u 31+1 ≤ B by rw [hu31]; omega⟩
      have hw : (j+1)*v j ≤ N*(N+1) := Nat.mul_le_mul (by omega) (hv j hj)
      have hs := rowMark_le v m N j hj.le hv
      have hs' : rowMark v m j+(j+1)*v j ≤ B := by
        calc
          _ ≤ j*(N*(N+1))+N*(N+1) := Nat.add_le_add hs hw
          _ = (j+1)*(N*(N+1)) := by rw [Nat.succ_mul]
          _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)).trans hsum
      refine ⟨⟨show 32 ≤ B by omega,Nat.zero_le _⟩,
        ⟨show 33 ≤ B by omega,show 33 ≤ B by omega,⟨hvD,hvA,?_⟩,?_⟩,trivial⟩
      · rw [hdegree,hvalue]
        exact (Nat.le_add_left _ _).trans hs'
      · rw [Expr.eval_reg,Expr.eval_mul,hdegree,hvalue,hu33]
        exact hs'
  have cs : CntStep 31 7 markRow N B Q P := by
    refine ⟨by decide,by omega,hNB,by omega,⟨histogramRemainder_scanFree,trivial,trivial⟩,
      ?_,?_,?_,?_,?_⟩
    · intro t x ht
      exact keepWrite (by simp [safe]) x ht
    · intro j t x ht
      exact (writeReg_diff _ _ _ _ (by decide : (33 : ℕ) ≠ 31)).trans ht
    · intro t ht
      exact (ht 7 (by decide)).trans hN
    · intro j hj t hj' hq hp _
      have h := one j hj t hj' hq hp
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro j hj t hj' hq hp _
      exact (one j hj t hj' hq hp).2.2.2
  let t := writeReg s 33 0
  have hq : Q t := keepWrite (by simp [safe]) 0 (fun _ _ => rfl)
  have hp : P 0 t := by simp [P,t,rowMark]
  have hvt := storeValuesLe_writeReg hV 33 (show 0 ≤ B by omega)
  have hr := forCnt_eval cs t hq hp hvt
  have hb := forCnt_bounded cs t hq hp hvt
  have hex : markHistogram.eval s = (forCnt 31 7 markRow).eval t := by
    simp [markHistogram,t,eval_seq,eval_assign,Expr.eval]
  dsimp only
  rw [hex]
  refine ⟨hr.2.1,fun r h1 h2 h3 => hr.1 r ⟨h1,h2,h3⟩,⟨⟨by omega,Nat.zero_le _⟩,?_⟩⟩
  simpa only [eval_assign,Expr.eval,t] using hb

end ExplicitDivision.Counting




