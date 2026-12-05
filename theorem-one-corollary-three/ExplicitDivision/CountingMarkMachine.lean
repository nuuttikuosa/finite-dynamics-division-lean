module

public import Mathlib
public import ExplicitDivision.CountingFollowMachine

/-! Count fixed points at one exponent, preserving both decoded tables. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 FinitePermutation TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev startReg : ℕ := 46
abbrev marksReg : ℕ := 48

def markPrefix (T : SuccessorTable) (m j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : T.State => i.val < j ∧ followTable T m i = i).card

@[simp] theorem markPrefix_zero (T : SuccessorTable) (m : ℕ) : markPrefix T m 0 = 0 := by
  simp [markPrefix]

theorem markPrefix_le (T : SuccessorTable) (m j : ℕ) : markPrefix T m j ≤ T.size := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset T.State))
    (p := fun i => i.val < j ∧ followTable T m i = i)
  simpa [markPrefix,SuccessorTable.State] using h

theorem markPrefix_all (T : SuccessorTable) (m : ℕ) : markPrefix T m T.size = tableMarks T m := by
  unfold markPrefix tableMarks
  congr 1
  ext i
  simp [show i.val < T.size from i.isLt]

theorem markPrefix_succ (T : SuccessorTable) (m j : ℕ) (hj : j < T.size) :
    markPrefix T m (j+1) =
      markPrefix T m j + if followTable T m ⟨j,hj⟩ = ⟨j,hj⟩ then 1 else 0 := by
  let i : T.State := ⟨j,hj⟩
  let before := Finset.univ.filter fun x : T.State => x.val < j ∧ followTable T m x = x
  let after := Finset.univ.filter fun x : T.State => x.val < j+1 ∧ followTable T m x = x
  change after.card = before.card + if followTable T m i = i then 1 else 0
  by_cases hf : followTable T m i = i
  · have he : after = insert i before := by
      ext k
      simp only [after,before,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨hk,hfixed⟩
        by_cases he : k.val = j
        · exact Or.inl (Fin.ext he)
        · exact Or.inr ⟨by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,hfixed⟩
      · rintro (rfl | ⟨hk,hfixed⟩)
        · exact ⟨Nat.lt_succ_self _,hf⟩
        · exact ⟨by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,hfixed⟩
    rw [he,Finset.card_insert_of_notMem,if_pos hf]
    simp [before,i]
  · have he : after = before := by
      ext k
      simp only [after,before,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hk,hfixed⟩
        refine ⟨?_,hfixed⟩
        by_contra ht
        have hval : k.val = j := by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega
        have hki : k = i := Fin.ext hval
        exact hf (hki ▸ hfixed)
      · rintro ⟨hk,hfixed⟩
        exact ⟨by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,hfixed⟩
    simp [he,hf]

def addMark : Program :=
  .ifNZ (.eq (.reg followReg) (.reg startReg)) (incr marksReg) .skip

def markOnePoint (base exp : ℕ) : Program :=
  .seq (.assign followReg (.reg startReg)) (.seq (followLoaded base exp) addMark)

def marksLoaded (base count exp : ℕ) : Program :=
  .seq (.assign marksReg (.const 0)) (forCnt startReg count (markOnePoint base exp))

theorem markOnePoint_scanFree (base exp : ℕ) : ScanFree (markOnePoint base exp) :=
  ⟨trivial,followLoaded_scanFree _ _,trivial,trivial⟩

theorem marksLoaded_scanFree (base count exp : ℕ) : ScanFree (marksLoaded base count exp) :=
  ⟨trivial,ScanFree_forCnt (markOnePoint_scanFree _ _)⟩

/-- All addresses read or written during the scan are confined to the same budget (B). -/
theorem marksLoaded_correct_bounded {s : Store} {T : SuccessorTable}
    (base count exp B : ℕ) (ht : TableAt s base count T)
    (hbase : base < startReg) (hcount : count < startReg) (hexp : exp < startReg)
    (hrows : marksReg < s base) (hcap : s base + T.size ≤ B)
    (hB : marksReg+T.size+1 ≤ B) (hV : StoreValuesLe B s) :
    let t := (marksLoaded base count exp).eval s
    t marksReg = tableMarks T (s exp) ∧
      (∀ r, r ≠ startReg → r ≠ followReg → r ≠ marksReg → t r = s r) ∧
      ProgramBoundedIn B s (marksLoaded base count exp) := by
  let safe (r : ℕ) := r ≠ startReg ∧ r ≠ followReg ∧ r ≠ marksReg
  let Q : Store → Prop := fun τ => ∀ r, safe r → τ r = s r
  let P : ℕ → Store → Prop := fun j τ => τ marksReg = markPrefix T (s exp) j
  have keepWrite {τ : Store} {r : ℕ} (hr : ¬ safe r) (v : ℕ) (h : Q τ) : Q (writeReg τ r v) := by
    intro k hk
    rw [writeReg_diff _ _ _ _ (by rintro rfl; exact hr hk)]
    exact h k hk
  have hb : safe base := by unfold safe; simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega
  have hc : safe count := by unfold safe; simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega
  have he : safe exp := by unfold safe; simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega
  have row {τ : Store} (hq : Q τ) : TableAt τ base count T := by
    refine ⟨(hq count hc).trans ht.size_eq,?_⟩
    intro i
    unfold cell
    rw [hq base hb,hq _ (by unfold safe; simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega)]
    exact ht.row _
  have sub (j : ℕ) (hj : j < T.size) (τ : Store) (hi : τ startReg = j)
      (hq : Q τ) (hp : P j τ) :
      let u := (markOnePoint base exp).eval τ
      Q u ∧ u startReg = j ∧ P (j+1) u ∧ ProgramBoundedIn B τ (markOnePoint base exp) := by
    let a := writeReg τ followReg j
    let v := (followLoaded base exp).eval a
    have qa : Q a := keepWrite (by simp [safe]) j hq
    have hv := followLoaded_correct_bounded base count exp B ⟨j,hj⟩ (row qa)
      (by simp [a]) (by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega) (by rw [qa base hb]; simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega) (by rwa [qa base hb])
      (by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega)
    have hnext : v followReg = (followTable T (s exp) ⟨j,hj⟩).val := by
      rw [← qa exp he]
      exact hv.1
    have qv : Q v := fun r hr => (hv.2.1 r hr.2.1).trans (qa r hr)
    have vi : v startReg = j := by
      exact (hv.2.1 startReg (by decide)).trans ((writeReg_diff _ _ _ _ (by decide)).trans hi)
    have vm : v marksReg = markPrefix T (s exp) j := by
      exact (hv.2.1 marksReg (by decide)).trans ((writeReg_diff _ _ _ _ (by decide)).trans hp)
    have hu : (markOnePoint base exp).eval τ = addMark.eval v := by
      simp [markOnePoint,eval_seq,eval_assign,Expr.eval,hi,a,v]
    have htest : v followReg = v startReg ↔ followTable T (s exp) ⟨j,hj⟩ = ⟨j,hj⟩ := by
      rw [hnext,vi]
      constructor
      · intro hh; exact Fin.ext hh
      · intro hh; exact congrArg Fin.val hh
    have hbound : ProgramBoundedIn B v addMark := by
      have hfB : followReg ≤ B := by change 47 ≤ B; change 48+T.size+1 ≤ B at hB; omega
      have hsB : startReg ≤ B := by change 46 ≤ B; change 48+T.size+1 ≤ B at hB; omega
      have hmB : marksReg ≤ B := by change 48 ≤ B; change 48+T.size+1 ≤ B at hB; omega
      refine ⟨⟨hfB,hsB⟩,incr_bounded hmB ?_ vm,trivial⟩
      have hh := markPrefix_le T (s exp) j
      omega
    have hfB : followReg ≤ B := by change 47 ≤ B; change 48+T.size+1 ≤ B at hB; omega
    have hsB : startReg ≤ B := by change 46 ≤ B; change 48+T.size+1 ≤ B at hB; omega
    refine ⟨?_,?_,?_,⟨⟨hfB,hsB⟩,?_,?_⟩⟩
    · rw [hu]
      by_cases h : v followReg = v startReg
      · simpa [addMark,Program.eval,Expr.eval,h,incr_eval] using
          keepWrite (r := marksReg) (by simp [safe]) (v marksReg+1) qv
      · simpa [addMark,Program.eval,Expr.eval,h] using qv
    · rw [hu]
      by_cases h : v followReg = v startReg
      · have ht : v followReg = j := h.trans vi
        simp [addMark,Program.eval,Expr.eval,h,ht,incr_eval,writeReg_diff,
          show startReg ≠ marksReg by decide,vi]
      · have ht : v followReg ≠ j := fun hh => h (hh.trans vi.symm)
        simp [addMark,Program.eval,Expr.eval,h,ht,vi]
    · rw [hu]
      change addMark.eval v marksReg = markPrefix T (s exp) (j+1)
      rw [markPrefix_succ T _ _ hj]
      by_cases h : v followReg = v startReg
      · simp [addMark,Program.eval,Expr.eval,h,incr_eval,vm,htest.mp h]
      · simp [addMark,Program.eval,Expr.eval,h,vm,mt htest.mpr h]
    · simpa [eval_assign,Expr.eval,hi,a] using hv.2.2
    · simpa [eval_assign,eval_seq,Expr.eval,hi,a,v] using hbound
  have cs : CntStep startReg count (markOnePoint base exp) T.size B Q P := by
    refine ⟨by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega,markOnePoint_scanFree _ _,?_,?_,?_,?_,?_⟩
    · intro τ v h
      exact keepWrite (by simp [safe]) v h
    · intro j τ v h
      simpa [P,writeReg_diff,show marksReg ≠ startReg by decide] using h
    · intro τ h
      exact (row h).size_eq
    · intro j hj τ hi hq hp _
      exact ⟨(sub j hj τ hi hq hp).1,(sub j hj τ hi hq hp).2.1,(sub j hj τ hi hq hp).2.2.1⟩
    · intro j hj τ hi hq hp _
      exact (sub j hj τ hi hq hp).2.2.2
  let s' := writeReg s marksReg 0
  have hq : Q s' := keepWrite (by simp [safe]) 0 (fun _ _ => rfl)
  have hp : P 0 s' := by simp [P,s']
  have hv := storeValuesLe_writeReg hV marksReg (show 0 ≤ B by simp (config := { failIfUnchanged := false }) only [startReg,followReg,marksReg] at *; omega)
  have hs := forCnt_eval cs s' hq hp hv
  have hsB := forCnt_bounded cs s' hq hp hv
  have ht' : (marksLoaded base count exp).eval s =
      (forCnt startReg count (markOnePoint base exp)).eval s' := by
    simp [marksLoaded,s',eval_seq,eval_assign,Expr.eval]
  dsimp only
  constructor
  · rw [ht']
    exact hs.2.1.trans (markPrefix_all _ _)
  · refine ⟨?_,?_⟩
    · intro r h1 h2 h3
      rw [ht']
      exact hs.1 r ⟨h1,h2,h3⟩
    · refine ⟨⟨by simp only [marksReg] at *; omega,Nat.zero_le _⟩,?_⟩
      simpa only [eval_assign,Expr.eval,s'] using hsB


theorem marksLoaded_instruction_cost (base count exp : ℕ) (s : Store)
    (hexp : exp < startReg) :
    (marksLoaded base count exp).cost s ≤ 6 + s count * (5*s exp+16) := by
  have heStart : exp ≠ startReg := Nat.ne_of_lt hexp
  have heFollow : exp ≠ followReg := by
    change exp < 46 at hexp
    change exp ≠ 47
    omega
  have heMarks : exp ≠ marksReg := by
    change exp < 46 at hexp
    change exp ≠ 48
    omega
  have hfollow (τ : Store) : (followLoaded base exp).eval τ exp = τ exp := by
    have hh (k : ℕ) : loopEval (followLoadedStep base) k τ exp = τ exp := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [loopEval_succ_snoc]
        have hs (r : Store) : (followLoadedStep base).eval r exp = r exp := by
          simp only [followLoadedStep,eval_assign,writeReg_diff _ _ _ _ heFollow]
        rw [hs,ih]
    simp only [followLoaded,eval_forN,Expr.eval,hh]
  have hadd (τ : Store) : addMark.eval τ exp = τ exp := by
    by_cases h : τ followReg = τ startReg <;>
      simp [addMark,Program.eval,Expr.eval,h,incr_eval,writeReg_diff _ _ _ _ heMarks]
  have hbody (τ : Store) : ((markOnePoint base exp).seq (incr startReg)).eval τ exp = τ exp := by
    simp [markOnePoint,eval_seq,eval_assign,Expr.eval,incr_eval,writeReg_diff _ _ _ _ heStart,
      writeReg_diff _ _ _ _ heFollow,hfollow,hadd]
  have hcost (τ : Store) :
      ((markOnePoint base exp).seq (incr startReg)).cost τ ≤ 5*τ exp+16 := by
    have hAdd (ρ : Store) : addMark.cost ρ ≤ 8 := by
      simp only [addMark,cost_ifNZ,Expr.cost]
      split <;> simp [incr,Expr.cost,Program.cost]
    simp only [cost_seq,markOnePoint,cost_assign,Expr.cost,followLoaded_instruction_cost,
      eval_assign,Expr.eval,writeReg_diff _ _ _ _ heFollow]
    have hinc (ρ : Store) : (incr startReg).cost ρ = 4 := by simp [incr,Expr.cost]
    have h := hAdd ((followLoaded base exp).eval ((Program.assign followReg (.reg startReg)).eval τ))
    simp only [eval_assign,Expr.eval,eval_seq] at h
    rw [hinc]
    omega
  let t := writeReg (writeReg s marksReg 0) startReg 0
  have hp : t exp = s exp := by simp [t,writeReg_diff _ _ _ _ heStart,writeReg_diff _ _ _ _ heMarks]
  let body := (markOnePoint base exp).seq (incr startReg)
  have hc := loopCost_le_of_body_le_inv body (fun τ => τ exp = s exp) (5*s exp+16)
    (fun τ h => (hbody τ).trans h)
    (fun τ h => by simpa [body,h] using hcost τ) (t count) t hp
  have hb : (marksLoaded base count exp).cost s = 6 + loopCost body (t count) t := by
    simp [marksLoaded,forCnt,t,body,cost_seq,cost_assign,cost_forN,eval_assign,Expr.eval,Expr.cost]
    omega
  rw [hb]
  have hcnt : t count ≤ s count := by
    by_cases h1 : count = startReg
    · subst count
      change writeReg (writeReg s marksReg 0) startReg 0 startReg ≤ s startReg
      rw [writeReg_same]
      exact Nat.zero_le _
    by_cases h2 : count = marksReg
    · subst count
      change writeReg (writeReg s marksReg 0) startReg 0 marksReg ≤ s marksReg
      rw [writeReg_diff _ _ _ _ h1,writeReg_same]
      exact Nat.zero_le _
    · change writeReg (writeReg s marksReg 0) startReg 0 count ≤ s count
      rw [writeReg_diff _ _ _ _ h1,writeReg_diff _ _ _ _ h2]
  exact Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_right _ hcnt)) _

end ExplicitDivision.Counting







