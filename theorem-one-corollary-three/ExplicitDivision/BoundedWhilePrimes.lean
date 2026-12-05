module

public import Mathlib
public import ExplicitDivision.BoundedWhileClauses
public import ExplicitDivision.Section33PrimeSearch

/-! Trial division in the bounded-while DSL. The trial candidate and divisor
are preserved while the remainder is computed by bounded subtraction. -/

@[expose] public section

namespace ExplicitDivision.BoundedWhilePrimes

open NPComplete.BoundedWhile NPComplete.RAMToTM

def remainderStep (value divisor : ℕ) : Program :=
  .ifNZ (.lt (.reg value) (.reg divisor)) .skip
    (.assign value (.sub (.reg value) (.reg divisor)))

def remainderProgram (value divisor : ℕ) : Program :=
  .forN (.reg value) (remainderStep value divisor)

theorem BoundedWhilePrimes_private_remainderStep_eval (value divisor : ℕ) (σ : Store) :
    (remainderStep value divisor).eval σ =
      if σ value < σ divisor then σ else writeReg σ value (σ value - σ divisor) := by
  by_cases h : σ value < σ divisor <;> simp [remainderStep, Expr.eval, h]

theorem BoundedWhilePrimes_private_remainderLoop_frame (value divisor k r : ℕ) (σ : Store) (hr : r ≠ value) :
    (loopEval (remainderStep value divisor) k σ) r = σ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopEval_succ_snoc, BoundedWhilePrimes_private_remainderStep_eval]
    split
    · exact ih
    · rw [writeReg_diff _ _ _ _ hr, ih]

theorem remainderProgram_frame (value divisor r : ℕ) (σ : Store) (hr : r ≠ value) :
    (remainderProgram value divisor).eval σ r = σ r := by
  rw [remainderProgram, eval_forN, BoundedWhilePrimes_private_remainderLoop_frame _ _ _ _ _ hr]

theorem BoundedWhilePrimes_private_remainderLoop_small (value divisor k : ℕ) (σ : Store)
    (h : σ value < σ divisor) :
    loopEval (remainderStep value divisor) k σ = σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ, BoundedWhilePrimes_private_remainderStep_eval, ite_eq_left h, ih]

theorem BoundedWhilePrimes_private_remainderLoop_correct (value divisor k : ℕ) (σ : Store)
    (hd : divisor ≠ value) (hdpos : 0 < σ divisor) (hk : σ value ≤ k) :
    (loopEval (remainderStep value divisor) k σ) value = σ value % σ divisor := by
  induction k generalizing σ with
  | zero =>
    have hz : σ value = 0 := by omega
    simp [hz]
  | succ k ih =>
    rw [loopEval_succ, BoundedWhilePrimes_private_remainderStep_eval]
    by_cases h : σ value < σ divisor
    · rw [ite_eq_left h, BoundedWhilePrimes_private_remainderLoop_small _ _ _ _ h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h]
      rw [ih _ (by simpa only [writeReg_diff _ _ _ _ hd] using hdpos)
        (by simp only [writeReg_same]; omega)]
      simp only [writeReg_same, writeReg_diff _ _ _ _ hd]
      calc
        (σ value - σ divisor) % σ divisor =
            ((σ value - σ divisor) + σ divisor) % σ divisor := by simp
        _ = _ := by rw [Nat.sub_add_cancel (by omega : σ divisor ≤ σ value)]

theorem remainderProgram_correct (value divisor : ℕ) (σ : Store)
    (hd : divisor ≠ value) (hpos : 0 < σ divisor) :
    (remainderProgram value divisor).eval σ value = σ value % σ divisor := by
  rw [remainderProgram, eval_forN, Expr.eval]
  exact BoundedWhilePrimes_private_remainderLoop_correct _ _ _ _ hd hpos le_rfl

theorem remainderProgram_bounded (B value divisor : ℕ) (σ : Store)
    (hv : value ≤ B) (hd : divisor ≤ B) (hx : σ value ≤ B) :
    ProgramBoundedIn B σ (remainderProgram value divisor) := by
  have inv (k : ℕ) : (loopEval (remainderStep value divisor) k σ) value ≤ B := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [loopEval_succ_snoc, BoundedWhilePrimes_private_remainderStep_eval]
      split
      · exact ih
      · rw [writeReg_same]; exact (Nat.sub_le _ _).trans ih
  refine ⟨hv, fun k _ => ?_⟩
  exact ⟨⟨hv, hd⟩, trivial, hv, hv, hd, inv k⟩

/-- Input is in register 14. Scratch register 15 iterates over trial divisors,
16 holds the remainder, and the final flag is in register 17. -/
def trialStep : Program :=
  .seq (.assign 16 (.reg 14))
  <| .seq (remainderProgram 16 15)
  <| .seq (.ifNZ (.eq (.reg 16) (.const 0)) (.assign 17 (.const 0)) .skip)
      (.assign 15 (.add (.reg 15) (.const 1)))

def primeTest : Program :=
  .seq (.assign 17 (.lt (.const 1) (.reg 14)))
  <| .seq (.assign 15 (.const 2))
      (.forN (.sub (.reg 14) (.const 2)) trialStep)

theorem BoundedWhilePrimes_private_trialStep_frame (σ : Store) (r : ℕ)
    (h15 : r ≠ 15) (h16 : r ≠ 16) (h17 : r ≠ 17) : trialStep.eval σ r = σ r := by
  simp only [trialStep, eval_seq, eval_assign, writeReg_diff _ _ _ _ h15]
  let τ := (remainderProgram 16 15).eval (writeReg σ 16 (σ 14))
  have hτ : τ r = σ r :=
    (remainderProgram_frame 16 15 r _ h16).trans (writeReg_diff _ _ _ _ h16)
  change (Program.ifNZ _ _ _).eval τ r = σ r
  simp only [Program.eval]
  split <;> simpa only [eval_assign, writeReg_diff _ _ _ _ h17, eval_skip] using hτ

theorem BoundedWhilePrimes_private_trialStep_eval (σ : Store) (hd : 0 < σ 15) :
    trialStep.eval σ 15 = σ 15 + 1 ∧
      trialStep.eval σ 17 = if σ 14 % σ 15 = 0 then 0 else σ 17 := by
  let s := writeReg σ 16 (σ 14)
  let t := (remainderProgram 16 15).eval s
  have hs : s 15 = σ 15 := writeReg_diff _ _ _ _ (by decide)
  have ht15 : t 15 = σ 15 := (remainderProgram_frame 16 15 15 s (by decide)).trans hs
  have ht17 : t 17 = σ 17 :=
    (remainderProgram_frame 16 15 17 s (by decide)).trans (writeReg_diff _ _ _ _ (by decide))
  have hx : t 16 = σ 14 % σ 15 := by
    rw [show t 16 = _ from remainderProgram_correct 16 15 s (by decide) (by rwa [hs]), hs]
    simp [s]
  let c := Program.ifNZ (.eq (.reg 16) (.const 0)) (.assign 17 (.const 0)) .skip
  have he : trialStep.eval σ = writeReg (c.eval t) 15 ((c.eval t) 15 + 1) := by
    simp only [trialStep, c, t, s, eval_seq, eval_assign, Expr.eval]
  have hc : c.eval t = if σ 14 % σ 15 = 0 then writeReg t 17 0 else t := by
    by_cases h : σ 14 % σ 15 = 0 <;> simp [c, Expr.eval, hx, h]
  rw [he, writeReg_same, writeReg_diff _ _ _ _ (by decide : (17 : ℕ) ≠ 15), hc]
  by_cases h : σ 14 % σ 15 = 0 <;> simp [h, ht15, ht17, writeReg_diff]

theorem BoundedWhilePrimes_private_primeLoop_inv (σ : Store) (hn : σ 15 = 2) (k : ℕ) :
    let τ := loopEval trialStep k σ
    τ 14 = σ 14 ∧ τ 15 = k + 2 ∧
      (τ 17 = 1 ↔ σ 17 = 1 ∧ ∀ d, 2 ≤ d → d < k + 2 → ¬ d ∣ σ 14) := by
  induction k with
  | zero => simp [hn]; omega
  | succ k ih =>
    let s := loopEval trialStep k σ
    change s 14 = _ ∧ s 15 = _ ∧ _ at ih
    obtain ⟨hd, hs, hb⟩ := ih
    dsimp only
    rw [loopEval_succ_snoc]
    have h := BoundedWhilePrimes_private_trialStep_eval s (by omega)
    refine ⟨(BoundedWhilePrimes_private_trialStep_frame s 14 (by decide) (by decide) (by decide)).trans hd,
      by rw [show trialStep.eval s 15 = _ from h.1, hs], ?_⟩
    rw [show trialStep.eval s 17 = _ from h.2, hd, hs]
    by_cases hdiv : k + 2 ∣ σ 14
    · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hdiv)]
      simp only [Nat.zero_ne_one, false_iff, not_and]
      intro _ hall
      exact hall (k + 2) (by omega) (by omega) hdiv
    · rw [ite_eq_right (fun h => hdiv (Nat.dvd_of_mod_eq_zero h)), hb]
      constructor
      · rintro ⟨hinit, hall⟩
        refine ⟨hinit, fun d hlow hhigh => ?_⟩
        by_cases he : d = k + 2
        · rwa [he]
        · exact hall d hlow (by omega)
      · rintro ⟨hinit, hall⟩
        exact ⟨hinit, fun d hlow hhigh => hall d hlow (by omega)⟩

theorem primeTest_correct (σ : Store) : primeTest.eval σ 17 = 1 ↔ Nat.Prime (σ 14) := by
  let s := writeReg (writeReg σ 17 (if 1 < σ 14 then 1 else 0)) 15 2
  have h14 : s 14 = σ 14 := by simp [s, writeReg_diff]
  have h15 : s 15 = 2 := by simp [s]
  have h17 : s 17 = (if 1 < σ 14 then 1 else 0) := by simp [s, writeReg_diff]
  have hrun : primeTest.eval σ = loopEval trialStep (σ 14 - 2) s := by
    simp only [primeTest, eval_seq, eval_assign, eval_forN, Expr.eval]
    change loopEval trialStep (s 14 - 2) s = _
    rw [h14]
  rw [hrun, (BoundedWhilePrimes_private_primeLoop_inv s h15 (σ 14 - 2)).2.2, Nat.prime_def_lt', h14, h17]
  by_cases h : 2 ≤ σ 14
  · rw [ite_eq_left (by omega : 1 < σ 14), show σ 14 - 2 + 2 = σ 14 by omega]
    simp [h]
  · rw [ite_eq_right (by omega : ¬ 1 < σ 14)]
    simp [h]

theorem BoundedWhilePrimes_private_trialStep_bounded (B : ℕ) (σ : Store) (hB : 17 ≤ B)
    (hn : σ 14 ≤ B) (hd : σ 15 + 1 ≤ B) :
    ProgramBoundedIn B σ trialStep := by
  let s := writeReg σ 16 (σ 14)
  let t := (remainderProgram 16 15).eval s
  let c := Program.ifNZ (.eq (.reg 16) (.const 0)) (.assign 17 (.const 0)) .skip
  have hd' : t 15 = σ 15 :=
    (remainderProgram_frame 16 15 15 s (by decide)).trans (writeReg_diff _ _ _ _ (by decide))
  have he : c.eval t 15 = σ 15 := by
    simp only [c, Program.eval]
    split <;> simpa only [eval_assign, writeReg_diff _ _ _ _ (by decide : (15 : ℕ) ≠ 17),
      eval_skip] using hd'
  have hg : ProgramBoundedIn B (c.eval t) (.assign 15 (.add (.reg 15) (.const 1))) :=
    ⟨show 15 ≤ B by omega, show 15 ≤ B by omega, show 1 ≤ B by omega,
      by simpa only [Expr.eval, he] using hd⟩
  have h₁ : ProgramBoundedIn B s (remainderProgram 16 15) :=
    remainderProgram_bounded B 16 15 s (by omega) (by omega) (by simpa [s] using hn)
  have h₂ : ProgramBoundedIn B t c := by
    simp [c, ProgramBoundedIn, ExprBoundedIn]; omega
  have h₀ : ProgramBoundedIn B σ (.assign 16 (.reg 14)) :=
    ⟨show 16 ≤ B by omega, show 14 ≤ B by omega⟩
  simp only [trialStep, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨h₀, h₁, h₂, hg⟩

theorem primeTest_bounded (B : ℕ) (σ : Store) (hB : 17 ≤ B) (hn : σ 14 ≤ B) :
    ProgramBoundedIn B σ primeTest := by
  let t := writeReg σ 17 (if 1 < σ 14 then 1 else 0)
  let s := writeReg t 15 2
  have h14 : s 14 = σ 14 := by simp [s, t, writeReg_diff]
  have h15 : s 15 = 2 := by simp [s]
  have h₀ : ProgramBoundedIn B σ (.assign 17 (.lt (.const 1) (.reg 14))) :=
    ⟨hB, show 1 ≤ B by omega, show 14 ≤ B by omega⟩
  have h₁ : ProgramBoundedIn B t (.assign 15 (.const 2)) :=
    ⟨show 15 ≤ B by omega, show 2 ≤ B by omega⟩
  have h₂ : ExprBoundedIn B s (.sub (.reg 14) (.const 2)) :=
    ⟨show 14 ≤ B by omega, show 2 ≤ B by omega, h14.trans_le hn⟩
  have hloop : ∀ k < s 14 - 2, ProgramBoundedIn B (loopEval trialStep k s) trialStep := by
    intro k hk
    obtain ⟨hd, hs, _⟩ := BoundedWhilePrimes_private_primeLoop_inv s h15 k
    apply BoundedWhilePrimes_private_trialStep_bounded _ _ hB
    · exact hd.trans_le (h14.trans_le hn)
    · omega
  simp only [primeTest, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨h₀, h₁, h₂, hloop⟩

theorem primeTest_scanFree : ScanFree primeTest := by
  simp [primeTest, trialStep, remainderProgram, remainderStep, ScanFree]


theorem primeTest_frame (σ : Store) (r : ℕ)
    (h15 : r ≠ 15) (h16 : r ≠ 16) (h17 : r ≠ 17) : primeTest.eval σ r = σ r := by
  have h (k : ℕ) (s : Store) : (loopEval trialStep k s) r = s r := by
    induction k with
    | zero => simp
    | succ k ih => rw [loopEval_succ_snoc, BoundedWhilePrimes_private_trialStep_frame _ _ h15 h16 h17, ih]
  simp only [primeTest, eval_seq, eval_forN, h, eval_assign, writeReg_diff _ _ _ _ h15,
    writeReg_diff _ _ _ _ h17]

/-- Scan all candidates below register 20. Store the primes in increasing
order starting at the address in register 18, with the count in register 19. -/
def appendPrime : Program :=
  .ifNZ (.eq (.reg 17) (.const 1))
    (.seq (.assignInd (.add (.reg 18) (.reg 19)) (.reg 14))
      (.assign 19 (.add (.reg 19) (.const 1)))) .skip

def paletteStep : Program :=
  .seq primeTest (.seq appendPrime (.assign 14 (.add (.reg 14) (.const 1))))

def primePalette : Program :=
  .seq (.assign 14 (.const 0))
    (.seq (.assign 19 (.const 0)) (.forN (.reg 20) paletteStep))

theorem BoundedWhilePrimes_private_paletteStep_eval (σ : Store) (hb : 20 < σ 18) :
    let t := primeTest.eval σ
    paletteStep.eval σ = writeReg
      (if Nat.Prime (σ 14) then
        writeReg (writeReg t (σ 18 + σ 19) (σ 14)) 19 (σ 19 + 1)
      else t) 14 (σ 14 + 1) := by
  dsimp only
  let t := primeTest.eval σ
  have h14 : t 14 = σ 14 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have h18 : t 18 = σ 18 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have h19 : t 19 = σ 19 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have h19' : 19 ≠ σ 18 + σ 19 := by omega
  have h14' : 14 ≠ σ 18 + σ 19 := by omega
  simp only [paletteStep, eval_seq]
  change (Program.assign 14 _).eval (appendPrime.eval t) = _
  have htest := primeTest_correct σ
  by_cases hp : Nat.Prime (σ 14)
  · have hflag : t 17 = 1 := htest.mpr hp
    simp [appendPrime, eval_seq, eval_assign, eval_assignInd, Expr.eval, hflag, hp, h18, h19,
      h14, writeReg_diff _ _ _ _ h19', writeReg_diff _ _ _ _ h14', writeReg_diff]
    rfl
  · have hflag : t 17 ≠ 1 := fun h => hp (htest.mp h)
    simp [appendPrime, eval_assign, Expr.eval, hflag, hp, h14]
    rfl

theorem BoundedWhilePrimes_private_paletteLoop_inv (k : ℕ) (σ : Store) (hb : 20 < σ 18)
    (h14 : σ 14 = 0) (h19 : σ 19 = 0) :
    let τ := loopEval paletteStep k σ
    τ 14 = k ∧ τ 18 = σ 18 ∧ τ 19 = Nat.count Nat.Prime k ∧
      (∀ p < k, Nat.Prime p → τ (σ 18 + Nat.count Nat.Prime p) = p) := by
  induction k with
  | zero => simp [h14, h19]
  | succ k ih =>
    let s := loopEval paletteStep k σ
    change s 14 = k ∧ s 18 = σ 18 ∧ s 19 = Nat.count Nat.Prime k ∧ _ at ih
    obtain ⟨hs14, hs18, hs19, hprev⟩ := ih
    dsimp only
    rw [loopEval_succ_snoc, BoundedWhilePrimes_private_paletteStep_eval s (by omega), hs14, hs18, hs19, Nat.count_succ]
    have ht (r : ℕ) (h15 : r ≠ 15) (h16 : r ≠ 16) (h17 : r ≠ 17) :
        primeTest.eval s r = s r :=
      primeTest_frame s r h15 h16 h17
    have ha (p : ℕ) : 14 ≠ σ 18 + p ∧ 18 ≠ σ 18 + p ∧ 19 ≠ σ 18 + p := by omega
    by_cases hp : Nat.Prime k
    · simp only [hp, ite_true, writeReg_same,
        writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 14),
        writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 19),
        writeReg_diff _ _ _ _ (ha _).2.1, ht 18 (by decide) (by decide) (by decide), hs18,
        writeReg_diff _ _ _ _ (by decide : (19 : ℕ) ≠ 14), true_and]
      intro p hpk hprime
      rw [writeReg_diff _ _ _ _ (by omega : σ 18 + Nat.count Nat.Prime p ≠ 14),
        writeReg_diff _ _ _ _ (by omega : σ 18 + Nat.count Nat.Prime p ≠ 19)]
      by_cases h : p = k
      · rw [h, writeReg_same]
      · have hlt : p < k := by omega
        have hrank : Nat.count Nat.Prime p < Nat.count Nat.Prime k :=
          Nat.lt_of_succ_le (by
            have hh := Nat.count_monotone (p := Nat.Prime) (show p + 1 ≤ k by omega)
            rw [Nat.count_succ_eq_succ_count_iff.mpr hprime] at hh
            exact hh)
        rw [writeReg_diff _ _ _ _ (by omega : σ 18 + Nat.count Nat.Prime p ≠
          σ 18 + Nat.count Nat.Prime k), ht _ (by omega) (by omega) (by omega)]
        exact hprev p hlt hprime
    · simp only [hp, ite_false, Nat.add_zero, writeReg_same,
        writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 14),
        writeReg_diff _ _ _ _ (by decide : (19 : ℕ) ≠ 14),
        ht 18 (by decide) (by decide) (by decide), ht 19 (by decide) (by decide) (by decide),
        hs18, hs19, true_and]
      intro p hpk hprime
      have hlt : p < k := by
        by_contra h
        have he : p = k := by omega
        exact hp (he ▸ hprime)
      rw [writeReg_diff _ _ _ _ (by omega : σ 18 + Nat.count Nat.Prime p ≠ 14),
        ht _ (by omega) (by omega) (by omega)]
      exact hprev p hlt hprime

theorem primePalette_correct (σ : Store) (hb : 20 < σ 18) :
    let τ := primePalette.eval σ
    τ 18 = σ 18 ∧ τ 19 = Nat.count Nat.Prime (σ 20) ∧
      (∀ p < σ 20, Nat.Prime p → τ (σ 18 + Nat.count Nat.Prime p) = p) := by
  let s := writeReg (writeReg σ 14 0) 19 0
  have h18 : s 18 = σ 18 := by simp [s, writeReg_diff]
  have h20 : s 20 = σ 20 := by simp [s, writeReg_diff]
  have h14 : s 14 = 0 := by simp [s, writeReg_diff]
  have h19 : s 19 = 0 := writeReg_same _ _ _
  have he : primePalette.eval σ = loopEval paletteStep (σ 20) s := by
    simp only [primePalette, eval_seq, eval_assign, eval_forN, Expr.eval]
    change loopEval paletteStep (s 20) s = _
    rw [h20]
  dsimp only
  rw [he]
  simpa only [h18] using (BoundedWhilePrimes_private_paletteLoop_inv (σ 20) s (h18 ▸ hb) h14 h19).2

theorem primePalette_labels (σ : Store) (k : ℕ) (hb : 20 < σ 18)
    (hcap : ExplicitDivision.Section33.primeSearchBound k < σ 20) :
    ∀ i : Fin k, (primePalette.eval σ) (σ 18 + (i.val + 1)) =
      (ExplicitDivision.Section33.generatePrimeLabels k)[i.val]'(by
        simp [ExplicitDivision.Section33.generatePrimeLabels, i.isLt]) := by
  intro i
  rw [ExplicitDivision.Section33.generatePrimeLabels_entry k i]
  let p := Nat.nth Nat.Prime (i.val + 1)
  have hlt : p < σ 20 := by
    have hi : i.val + 1 ≤ k := i.isLt
    calc
      p ≤ 16 * (i.val + 1 + 1) ^ 2 := ExplicitDivision.Section33.nth_prime_le _
      _ ≤ ExplicitDivision.Section33.primeSearchBound k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < σ 20 := hcap
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hr : Nat.count Nat.Prime p = i.val + 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  simpa only [hr] using (primePalette_correct σ hb).2.2 p hlt hp


theorem BoundedWhilePrimes_private_appendPrime_frame (σ : Store) (r : ℕ) (hcount : r ≠ 19)
    (haddr : r ≠ σ 18 + σ 19) : appendPrime.eval σ r = σ r := by
  by_cases h : σ 17 = 1 <;> simp [appendPrime, eval_seq, eval_assign, eval_assignInd,
    Expr.eval, h, writeReg_diff _ _ _ _ hcount, writeReg_diff _ _ _ _ haddr]

theorem BoundedWhilePrimes_private_paletteStep_bounded (B : ℕ) (σ : Store)
    (hbase : 20 < σ 18) (haddr : σ 18 + σ 19 ≤ B) (hnum : σ 14 + 1 ≤ B) :
    ProgramBoundedIn B σ paletteStep := by
  let t := primeTest.eval σ
  have ht14 : t 14 = σ 14 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have ht18 : t 18 = σ 18 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have ht19 : t 19 = σ 19 := primeTest_frame _ _ (by decide) (by decide) (by decide)
  have htaddr : t 18 + t 19 ≤ B := by rw [ht18, ht19]; exact haddr
  have hcount : 19 ≠ t 18 + t 19 := by omega
  have hnext : (appendPrime.eval t) 14 = σ 14 :=
    (BoundedWhilePrimes_private_appendPrime_frame t 14 (by decide) (by omega)).trans ht14
  refine ⟨primeTest_bounded B σ (by omega) (by omega), ?_, ?_⟩
  · have hwrite : ProgramBoundedIn B t (.assignInd (.add (.reg 18) (.reg 19)) (.reg 14)) :=
      ⟨⟨show 18 ≤ B by omega, show 19 ≤ B by omega, htaddr⟩, show 14 ≤ B by omega, htaddr⟩
    have hinc : ProgramBoundedIn B (writeReg t (t 18 + t 19) (t 14))
        (.assign 19 (.add (.reg 19) (.const 1))) := by
      change 19 ≤ B ∧ 19 ≤ B ∧ 1 ≤ B ∧
        writeReg t (t 18 + t 19) (t 14) 19 + 1 ≤ B
      rw [writeReg_diff _ _ _ _ hcount]
      omega
    unfold appendPrime
    refine ⟨⟨show 17 ≤ B by omega, show 1 ≤ B by omega⟩, ⟨hwrite, ?_⟩, trivial⟩
    simpa only [eval_assignInd, Expr.eval] using hinc
  · change 14 ≤ B ∧ 14 ≤ B ∧ 1 ≤ B ∧ (appendPrime.eval t) 14 + 1 ≤ B
    omega

theorem primePalette_bounded (B : ℕ) (σ : Store)
    (hbase : 20 < σ 18) (hB : σ 18 + σ 20 ≤ B) :
    ProgramBoundedIn B σ primePalette := by
  let s := writeReg (writeReg σ 14 0) 19 0
  have hs18 : s 18 = σ 18 := by simp [s, writeReg_diff]
  have hs20 : s 20 = σ 20 := by simp [s, writeReg_diff]
  have hs14 : s 14 = 0 := by simp [s, writeReg_diff]
  have hs19 : s 19 = 0 := by simp [s]
  have hloop (i : ℕ) (hi : i < s 20) :
      ProgramBoundedIn B (loopEval paletteStep i s) paletteStep := by
    let τ := loopEval paletteStep i s
    have h : τ 14 = i ∧ τ 18 = s 18 ∧ τ 19 = Nat.count Nat.Prime i ∧ _ :=
      BoundedWhilePrimes_private_paletteLoop_inv i s (by omega) hs14 hs19
    have hc : Nat.count Nat.Prime i ≤ i := Nat.count_le _
    apply BoundedWhilePrimes_private_paletteStep_bounded B τ <;> omega
  simp only [primePalette, programBoundedIn_seq_iff, eval_assign, Expr.eval]
  exact ⟨⟨show 14 ≤ B by omega, Nat.zero_le _⟩, ⟨show 19 ≤ B by omega, Nat.zero_le _⟩,
    show 20 ≤ B by omega, hloop⟩

theorem primePalette_scanFree : ScanFree primePalette :=
  ⟨trivial, trivial, primeTest_scanFree, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩


open NPComplete.SAT ExplicitDivision.BoundedWhileInput ExplicitDivision.BoundedWhileGrid
  ExplicitDivision.BoundedWhileClauses ExplicitDivision.Section3 ExplicitDivision.Section33

def paletteWidth : Expr := .add (.mul (.mul (.const 6) (.reg 6)) (.reg 5)) (.const 4)

def paletteCap : Expr :=
  .add (.mul (.const 16) (.mul paletteWidth paletteWidth)) (.const 1)

def paletteInit : Program := .seq (.assign 18 (.reg 10)) (.assign 20 paletteCap)

def paletteCompiler : Program := .seq clauseProgram (.seq paletteInit primePalette)

def labelCount (n : ℕ) : ℕ := 6 * digitCount n * alphabetSize n + 3

def paletteBase (f : ValidThreeCNF) : ℕ := inputBound f.encode.length + 6 * f.val.clauses.length

theorem BoundedWhilePrimes_private_paletteInit_eval (σ : Store) :
    paletteInit.eval σ =
      writeReg (writeReg σ 18 (σ 10)) 20
        (primeSearchBound (6 * σ 6 * σ 5 + 3) + 1) := by
  simp only [paletteInit, eval_seq, eval_assign, paletteCap, paletteWidth, Expr.eval,
    writeReg_diff _ _ _ _ (by decide : (6 : ℕ) ≠ 18),
    writeReg_diff _ _ _ _ (by decide : (5 : ℕ) ≠ 18), primeSearchBound, pow_two]

theorem paletteCompiler_labels (f : ValidThreeCNF) :
    ∀ i : Fin (labelCount f.val.numVars),
      (paletteCompiler.eval (bitInputStore f.encode)) (paletteBase f + (i.val + 1)) =
        (generatePrimeLabels (labelCount f.val.numVars))[i.val]'(by
          simp [generatePrimeLabels, i.isLt]) := by
  let s := clauseProgram.eval (bitInputStore f.encode)
  let t := paletteInit.eval s
  have h := clauseProgram_correct f
  have hu : s 5 = alphabetSize f.val.numVars := h.2.2.2.1
  have hg : s 6 = digitCount f.val.numVars := h.2.2.2.2.1
  have h10 : s 10 = paletteBase f := h.2.2.2.2.2.1
  have h18 : t 18 = paletteBase f := by
    unfold t
    rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 20), writeReg_same, h10]
  have h20 : t 20 = primeSearchBound (labelCount f.val.numVars) + 1 := by
    unfold t
    rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_same, hu, hg, labelCount]
  have hbase : 20 < t 18 := by rw [h18]; unfold paletteBase inputBound relocateControlGap; omega
  have hcap : primeSearchBound (labelCount f.val.numVars) < t 20 := by rw [h20]; omega
  intro i
  have he : paletteCompiler.eval (bitInputStore f.encode) = primePalette.eval t := by
    simp only [paletteCompiler, eval_seq, s, t]
  rw [he, ← h18]
  exact primePalette_labels t _ hbase hcap i

def paletteSearchLimit (L : ℕ) : ℕ := 16 * (6 * (2 * L + 4)^2 + 4)^2 + 1

def paletteCompilerBound (L : ℕ) : ℕ :=
  clauseBound L + inputBound L + 6 * L + paletteSearchLimit L

theorem paletteCompiler_bounded (f : ValidThreeCNF) :
    ProgramBoundedIn (paletteCompilerBound f.encode.length) (bitInputStore f.encode) paletteCompiler := by
  let L := f.encode.length
  let B := paletteCompilerBound L
  let s := clauseProgram.eval (bitInputStore f.encode)
  let t := paletteInit.eval s
  let c := 6 * s 6 * s 5 + 4
  have h := clauseProgram_correct f
  have hu : s 5 = alphabetSize f.val.numVars := h.2.2.2.1
  have hg : s 6 = digitCount f.val.numVars := h.2.2.2.2.1
  have h10 : s 10 = inputBound L + 6 * f.val.clauses.length := h.2.2.2.2.2.1
  have hcount : f.val.clauses.length + 1 ≤ L := encodeThreeCNF_clauseCount_succ_le f.val
  have hn : f.val.numVars + 1 ≤ L := encodeThreeCNF_numVars_succ_le f.val
  have hα := alphabetSize_spec f.val.numVars
  have hm : alphabetSize f.val.numVars ≤ 2 * L + 4 := by
    apply alphabetSize_min
    · omega
    · have h : identifierCount f.val.numVars ≤ 2 * L + 4 := by unfold identifierCount; omega
      exact h.trans (by
        calc
          _ = (2 * L + 4)^1 := by simp
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))
  have hg' : s 6 ≤ 2 * L + 4 := by rw [hg]; exact (digitCount_le_alphabetSize _).trans hm
  have huc : 1 ≤ s 5 := by rw [hu]; omega
  have hcm : c ≤ 6 * (2 * L + 4)^2 + 4 := by
    unfold c
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg') (by rwa [hu])) _
  have hlimit : 16 * (c*c) + 1 ≤ paletteSearchLimit L := by
    unfold paletteSearchLimit
    rw [pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hcm hcm)) _
  have hL : B ≥ 16 * (c*c) + 1 := by unfold B paletteCompilerBound; omega
  have hb : 20 ≤ B := by unfold B paletteCompilerBound inputBound relocateControlGap; omega
  have hc : 1 ≤ c := by unfold c; omega
  have hprod1 : s 6 * 6 ≤ c := by
    have hh := Nat.mul_le_mul_left (6 * s 6) huc
    simp only [mul_one] at hh
    unfold c
    rw [Nat.mul_comm (s 6) 6]
    omega
  have hsq : c ≤ c*c := by simpa only [one_mul] using Nat.mul_le_mul_right c hc
  have haux : c*c ≤ B := by
    have hc' := Nat.mul_le_mul_right (c*c) (show 1 ≤ 16 by decide)
    simp only [one_mul] at hc'
    omega
  have h18 : t 18 = s 10 := by
    unfold t
    rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 20), writeReg_same]
  have h20 : t 20 = 16 * (c*c) + 1 := by
    unfold t
    rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_same]
    simp only [c, primeSearchBound, pow_two]
  have hinit : ProgramBoundedIn B s paletteInit := by
    have hwidth : ExprBoundedIn B (writeReg s 18 (s 10)) paletteWidth := by
      simp only [paletteWidth, ExprBoundedIn, Expr.eval,
        writeReg_diff _ _ _ _ (by decide : (6 : ℕ) ≠ 18),
        writeReg_diff _ _ _ _ (by decide : (5 : ℕ) ≠ 18)]
      have hCB := hsq.trans haux
      have hmid : 6 * s 6 * s 5 ≤ c := Nat.le_add_right _ _
      have hsmall : 6 * s 6 ≤ c := (Nat.mul_comm _ _).trans_le hprod1
      change ((6 ≤ B ∧ 6 ≤ B ∧ 6 * s 6 ≤ B) ∧ 5 ≤ B ∧
        6 * s 6 * s 5 ≤ B) ∧ 4 ≤ B ∧ c ≤ B
      exact ⟨⟨⟨by omega, by omega, hsmall.trans hCB⟩, by omega,
        hmid.trans hCB⟩, by omega, hCB⟩
    have hval : paletteWidth.eval (writeReg s 18 (s 10)) = c := by
      simp [paletteWidth, Expr.eval, c, writeReg_diff]
    have hcap : ExprBoundedIn B (writeReg s 18 (s 10)) paletteCap := by
      simp only [paletteCap, ExprBoundedIn, Expr.eval_mul, Expr.eval_const, hval]
      exact ⟨⟨show 16 ≤ B by omega, ⟨hwidth, hwidth, haux⟩, show 16 * (c*c) ≤ B by omega⟩,
        show 1 ≤ B by omega, hL⟩
    unfold paletteInit
    refine ⟨⟨show 18 ≤ B by omega, show 10 ≤ B by omega⟩, show 20 ≤ B by omega, ?_⟩
    simpa only [eval_assign, Expr.eval] using hcap
  have hs : ProgramBoundedIn B t primePalette := by
    apply primePalette_bounded B t
    · rw [h18, h10]; unfold inputBound relocateControlGap; omega
    · rw [h18, h10, h20]; unfold B paletteCompilerBound; omega
  exact ⟨programBoundedIn_mono _ (by unfold paletteCompilerBound; omega) (clauseProgram_bounded f),
    hinit, hs⟩

theorem paletteCompiler_scanFree : ScanFree paletteCompiler := by
  refine ⟨⟨⟨?_, gridProgram_scanFree⟩, trivial, ?_⟩, ⟨trivial, trivial⟩, primePalette_scanFree⟩
  · simp [inputProgram, initCursor, decodeHeader, relocateProg, relocateSetup, relocateStep,
      relocateCtlAssign, decodeThreeCNFHeaderProgAt, decodeUnaryProgAt, decodeUnaryStep, ScanFree]
  · simp [rowStep, rowDecoder, decodeThreeClauseProgAt, decodeLiteralProgAt,
      readBitAdvanceProg, decodeUnaryProgAt, decodeUnaryStep, ScanFree]

theorem paletteCompiler_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, paletteCompiler.cost (bitInputStore f.encode) ≤
        c * (f.encode.length + 1) ^ c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c * (f.encode.length + 1) ^ bit_c ∧
        CompiledOperandBound paletteCompiler f.encode W) := by
  let input : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (relocateControlGap + 8)
  let m : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ^ 2
  let rows : Polynomial ℕ := input + Polynomial.C 6 * Polynomial.X
  let limit : Polynomial ℕ := Polynomial.C 16 * (Polynomial.C 6 * m + Polynomial.C 4)^2 + 1
  let q := m + input + Polynomial.C 4 * (rows + 1) + rows + limit
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode paletteCompiler paletteCompilerBound q
  · intro length
    simp [q, rows, limit, m, input, paletteCompilerBound, clauseBound, dimensionBound, inputBound,
      paletteSearchLimit, Nat.add_assoc]
  · exact paletteCompiler_scanFree
  · exact paletteCompiler_bounded


theorem BoundedWhilePrimes_private_paletteLoop_frame (σ : Store) (k r : ℕ) (hb : 20 < σ 18) (hr : r < σ 18)
    (h14 : σ 14 = 0) (h19 : σ 19 = 0) (hout : r < 14 ∨ 20 < r) :
    (loopEval paletteStep k σ) r = σ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    let s := loopEval paletteStep k σ
    have hs : s 18 = σ 18 := (BoundedWhilePrimes_private_paletteLoop_inv k σ hb h14 h19).2.1
    rw [loopEval_succ_snoc, BoundedWhilePrimes_private_paletteStep_eval s (by omega), writeReg_diff _ _ _ _ (by omega : r ≠ 14)]
    split
    · rw [writeReg_diff _ _ _ _ (by omega : r ≠ 19),
        writeReg_diff _ _ _ _ (by omega : r ≠ s 18 + s 19)]
      exact (primeTest_frame s r (by omega) (by omega) (by omega)).trans ih
    · exact (primeTest_frame s r (by omega) (by omega) (by omega)).trans ih

theorem primePalette_frame (σ : Store) (r : ℕ) (hb : 20 < σ 18) (hr : r < σ 18)
    (hout : r < 14 ∨ 20 < r) : primePalette.eval σ r = σ r := by
  let s := writeReg (writeReg σ 14 0) 19 0
  have hs : s 18 = σ 18 := by simp [s, writeReg_diff]
  have h14 : s 14 = 0 := by simp [s, writeReg_diff]
  have h19 : s 19 = 0 := by simp [s]
  have h : primePalette.eval σ = loopEval paletteStep (s 20) s := by
    simp only [primePalette, eval_seq, eval_assign, eval_forN, Expr.eval, s]
  rw [h, BoundedWhilePrimes_private_paletteLoop_frame s (s 20) r (by omega) (by omega) h14 h19 hout]
  unfold s
  rw [writeReg_diff _ _ _ _ (by omega : r ≠ 19), writeReg_diff _ _ _ _ (by omega : r ≠ 14)]

/-- The palette is created immediately after the clause arena, and all prior
stored data below that arena's end are preserved outside the scratch registers. -/
theorem paletteCompiler_frame (f : ValidThreeCNF) (r : ℕ)
    (hr : r < paletteBase f) (hout : r < 14 ∨ 20 < r) :
    (paletteCompiler.eval (bitInputStore f.encode)) r =
      (clauseProgram.eval (bitInputStore f.encode)) r := by
  let s := clauseProgram.eval (bitInputStore f.encode)
  let t := paletteInit.eval s
  have h10 : s 10 = paletteBase f := (clauseProgram_correct f).2.2.2.2.2.1
  have h18 : t 18 = paletteBase f := by
    unfold t
    rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_diff _ _ _ _ (by decide : (18 : ℕ) ≠ 20), writeReg_same, h10]
  have hb : 20 < t 18 := by rw [h18]; unfold paletteBase inputBound relocateControlGap; omega
  have h : paletteCompiler.eval (bitInputStore f.encode) = primePalette.eval t := by
    simp only [paletteCompiler, eval_seq, s, t]
  rw [h, primePalette_frame t r hb (by omega) hout]
  unfold t
  rw [BoundedWhilePrimes_private_paletteInit_eval, writeReg_diff _ _ _ _ (by omega : r ≠ 20),
    writeReg_diff _ _ _ _ (by omega : r ≠ 18)]

theorem paletteCompiler_compiledOperands (f : ValidThreeCNF) :
    CompiledOperandBound paletteCompiler f.encode
      (NPComplete.BitCostRAM.bitLen (paletteCompilerBound f.encode.length)) := by
  let L := f.encode.length
  have hb : L + 1 ≤ paletteCompilerBound L := by
    unfold paletteCompilerBound inputBound
    omega
  apply compiledOperandBound_of_programBoundedIn paletteCompiler f.encode (paletteCompilerBound L)
    (by omega) _ (paletteCompiler_bounded f) paletteCompiler_scanFree
  intro i
  exact (storeValuesLe_bitInputStore_length f.encode i).trans hb

theorem paletteCompiler_clauses (f : ValidThreeCNF) :
    ∀ i (hi : i < f.val.clauses.length),
      ThreeClauseAt (paletteCompiler.eval (bitInputStore f.encode))
        (inputBound f.encode.length) i f.val.clauses[i] := by
  intro i hi
  let b := inputBound f.encode.length
  have hframe (j : ℕ) (hj : j < 6) :
      (paletteCompiler.eval (bitInputStore f.encode)) (clauseCell b i j) =
        (clauseProgram.eval (bitInputStore f.encode)) (clauseCell b i j) := by
    apply paletteCompiler_frame f
    · unfold paletteBase
      simp only [clauseCell_eq, clauseStride, b]
      omega
    · right
      simp only [clauseCell_eq, b, inputBound, relocateControlGap]
      omega
  have hp (j : ℕ) (hj : j < 3) :=
    hframe (2 * j) (by omega)
  have hv (j : ℕ) (hj : j < 3) :=
    hframe (2 * j + 1) (by omega)
  let c := f.val.clauses[i]
  have hcl : ThreeClauseAt (clauseProgram.eval (bitInputStore f.encode)) b i c :=
    (clauseProgram_correct f).2.2.2.2.2.2 i hi
  change ThreeClauseAt _ b i c
  simp only [ThreeClauseAt, LiteralAt, literalPolCell, literalVarCell, literalStride] at hcl ⊢
  cases h1 : c.l1 <;> cases h2 : c.l2 <;> cases h3 : c.l3 <;>
    simp only [h1, h2, h3] at hcl <;>
    rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
      hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)] <;> exact hcl

end ExplicitDivision.BoundedWhilePrimes





