module

public import Mathlib
public import ExplicitDivision.Section3Grid
public import ExplicitDivision.BoundedWhileInput

/-! Address-grid arithmetic in the bounded-while DSL. A capped power decides its
threshold test without ever constructing the potentially enormous full power. -/

@[expose] public section

namespace ExplicitDivision.BoundedWhileGrid

open NPComplete.BoundedWhile NPComplete.RAMToTM
open ExplicitDivision.Section3

def cappedPowerStep (out base cap : ℕ) : Program :=
  let product := Expr.mul (.reg out) (.reg base)
  .ifNZ (.lt product (.reg cap)) (.assign out product) (.assign out (.reg cap))

def cappedPower (out base exp cap : ℕ) : Program :=
  .seq (.assign out (.const 1)) (.forN (.reg exp) (cappedPowerStep out base cap))

theorem cappedPowerStep_scanFree (out base cap : ℕ) :
    ScanFree (cappedPowerStep out base cap) :=
  ⟨trivial, trivial⟩

theorem cappedPower_scanFree (out base exp cap : ℕ) :
    ScanFree (cappedPower out base exp cap) :=
  ⟨trivial, cappedPowerStep_scanFree out base cap⟩

theorem BoundedWhileGrid_private_cappedPowerStep_eval (out base cap : ℕ) (σ : Store) :
    (cappedPowerStep out base cap).eval σ =
      writeReg σ out (min (σ cap) (σ out * σ base)) := by
  by_cases h : σ out * σ base < σ cap
  · simp [cappedPowerStep, Program.eval, Expr.eval, h, min_eq_right h.le]
  · simp [cappedPowerStep, Program.eval, Expr.eval, h, min_eq_left (Nat.le_of_not_gt h)]

theorem BoundedWhileGrid_private_clipped_mul (cap a b : ℕ) (hb : 1 ≤ b) :
    min cap (min cap a * b) = min cap (a * b) := by
  by_cases h : a ≤ cap
  · rw [min_eq_right h]
  · have hc : cap ≤ a := by omega
    rw [min_eq_left hc, min_eq_left (by simpa using Nat.mul_le_mul_left cap hb),
      min_eq_left (by simpa using Nat.mul_le_mul hc hb)]

theorem BoundedWhileGrid_private_powerLoop_frame (out base cap r k : ℕ) (σ : Store) (hr : r ≠ out) :
    (loopEval (cappedPowerStep out base cap) k σ) r = σ r := by
  induction k with
  | zero => simp
  | succ k ih => rw [loopEval_succ_snoc, BoundedWhileGrid_private_cappedPowerStep_eval, writeReg_diff _ _ _ _ hr, ih]

theorem BoundedWhileGrid_private_powerLoop_value (out base cap k : ℕ) (σ : Store)
    (hb : base ≠ out) (hc : cap ≠ out) (hbase : 1 ≤ σ base) (hcap : 1 ≤ σ cap)
    (hinit : σ out = 1) :
    (loopEval (cappedPowerStep out base cap) k σ) out = min (σ cap) (σ base ^ k) := by
  induction k with
  | zero => simp [hinit, min_eq_right hcap]
  | succ k ih =>
    rw [loopEval_succ_snoc, BoundedWhileGrid_private_cappedPowerStep_eval, writeReg_same,
      BoundedWhileGrid_private_powerLoop_frame _ _ _ _ _ _ hc, BoundedWhileGrid_private_powerLoop_frame _ _ _ _ _ _ hb, ih,
      BoundedWhileGrid_private_clipped_mul _ _ _ hbase, pow_succ]

theorem cappedPower_frame (out base exp cap r : ℕ) (σ : Store) (hr : r ≠ out) :
    (cappedPower out base exp cap).eval σ r = σ r := by
  rw [cappedPower, eval_seq, eval_forN, BoundedWhileGrid_private_powerLoop_frame _ _ _ _ _ _ hr, eval_assign,
    writeReg_diff _ _ _ _ hr]

theorem cappedPower_correct (out base exp cap : ℕ) (σ : Store)
    (hb : base ≠ out) (he : exp ≠ out) (hc : cap ≠ out)
    (hbase : 1 ≤ σ base) (hcap : 1 ≤ σ cap) :
    (cappedPower out base exp cap).eval σ out = min (σ cap) (σ base ^ σ exp) := by
  rw [cappedPower, eval_seq, eval_forN, eval_assign]
  simp only [Expr.eval, writeReg_diff _ _ _ _ he]
  rw [BoundedWhileGrid_private_powerLoop_value _ _ _ _ _ hb hc]
  · rw [writeReg_diff _ _ _ _ hc, writeReg_diff _ _ _ _ hb]
  · simpa only [writeReg_diff _ _ _ _ hb] using hbase
  · simpa only [writeReg_diff _ _ _ _ hc] using hcap
  · exact writeReg_same _ _ _

theorem cappedPower_bounded (B out base exp cap : ℕ) (σ : Store)
    (hr : out ≤ B ∧ base ≤ B ∧ exp ≤ B ∧ cap ≤ B)
    (hb : base ≠ out) (hc : cap ≠ out)
    (hbase : 1 ≤ σ base) (hcap : 1 ≤ σ cap)
    (hproduct : σ cap * σ base ≤ B) :
    ProgramBoundedIn B σ (cappedPower out base exp cap) := by
  have hB : 1 ≤ B := (Nat.mul_pos (by omega : 0 < σ cap) (by omega : 0 < σ base)).trans_le hproduct
  unfold cappedPower
  refine ⟨⟨hr.1, hB⟩, hr.2.2.1, ?_⟩
  intro k _
  let σ₀ := writeReg σ out 1
  let τ := loopEval (cappedPowerStep out base cap) k σ₀
  have hv : τ out ≤ σ cap := by
    have hh := BoundedWhileGrid_private_powerLoop_value out base cap k σ₀ hb hc
      (by simpa only [σ₀, writeReg_diff _ _ _ _ hb] using hbase)
      (by simpa only [σ₀, writeReg_diff _ _ _ _ hc] using hcap)
      (by simp [σ₀])
    unfold τ
    rw [hh]
    simpa only [σ₀, writeReg_diff _ _ _ _ hc] using min_le_left (σ₀ cap) (σ₀ base ^ k)
  have he : τ base = σ base := by
    unfold τ σ₀
    rw [BoundedWhileGrid_private_powerLoop_frame _ _ _ _ _ _ hb, writeReg_diff _ _ _ _ hb]
  have hp : τ out * τ base ≤ B := by rw [he]; exact (Nat.mul_le_mul_right _ hv).trans hproduct
  have hmul : ExprBoundedIn B τ (.mul (.reg out) (.reg base)) := ⟨hr.1, hr.2.1, hp⟩
  have hstep : ProgramBoundedIn B τ (cappedPowerStep out base cap) :=
    ⟨⟨hmul, hr.2.2.2⟩, ⟨hr.1, hmul⟩, ⟨hr.1, hr.2.2.2⟩⟩
  simpa only [τ, σ₀, eval_assign, Expr.eval] using hstep

/-- Test the threshold and advance the candidate by one only while it fails.
For the alphabet, the candidate register is also the base register. -/
def thresholdStep (candidate base cap out : ℕ) : Program :=
  .seq (cappedPower out base candidate cap)
    (.ifNZ (.lt (.reg out) (.reg cap))
      (.assign candidate (.add (.reg candidate) (.const 1))) .skip)

def thresholdSearch (candidate base cap out start : ℕ) : Program :=
  .seq (.assign candidate (.const start)) (.forN (.reg cap) (thresholdStep candidate base cap out))

theorem thresholdStep_scanFree (candidate base cap out : ℕ) :
    ScanFree (thresholdStep candidate base cap out) :=
  ⟨cappedPower_scanFree out base candidate cap, trivial, trivial⟩

theorem thresholdSearch_scanFree (candidate base cap out start : ℕ) :
    ScanFree (thresholdSearch candidate base cap out start) :=
  ⟨trivial, thresholdStep_scanFree candidate base cap out⟩

theorem BoundedWhileGrid_private_thresholdStep_frame (candidate base cap out r : ℕ) (σ : Store)
    (hro : r ≠ out) (hrc : r ≠ candidate) :
    (thresholdStep candidate base cap out).eval σ r = σ r := by
  simp only [thresholdStep, eval_seq]
  let τ := (cappedPower out base candidate cap).eval σ
  have he : τ r = σ r := cappedPower_frame _ _ _ _ _ _ hro
  change (Program.ifNZ _ _ _).eval τ r = σ r
  simp only [Program.eval]
  split <;> simpa only [eval_assign, writeReg_diff _ _ _ _ hrc, eval_skip] using he

theorem thresholdSearch_frame (candidate base cap out start r : ℕ) (σ : Store)
    (hro : r ≠ out) (hrc : r ≠ candidate) :
    (thresholdSearch candidate base cap out start).eval σ r = σ r := by
  have frame (k : ℕ) (τ : Store) :
      (loopEval (thresholdStep candidate base cap out) k τ) r = τ r := by
    induction k with
    | zero => simp
    | succ k ih => rw [loopEval_succ_snoc, BoundedWhileGrid_private_thresholdStep_frame _ _ _ _ _ _ hro hrc, ih]
  rw [thresholdSearch, eval_seq, eval_forN, frame, eval_assign, writeReg_diff _ _ _ _ hrc]

theorem BoundedWhileGrid_private_thresholdStep_correct (candidate base cap out : ℕ) (σ : Store)
    (hco : candidate ≠ out) (hbo : base ≠ out) (hto : cap ≠ out)
    (hb : 1 ≤ σ base) (ht : 1 ≤ σ cap) :
    (thresholdStep candidate base cap out).eval σ candidate =
      if σ cap ≤ σ base ^ σ candidate then σ candidate else σ candidate + 1 := by
  let τ := (cappedPower out base candidate cap).eval σ
  have hτc : τ candidate = σ candidate := cappedPower_frame _ _ _ _ _ _ hco
  have hτt : τ cap = σ cap := cappedPower_frame _ _ _ _ _ _ hto
  have hτo : τ out = min (σ cap) (σ base ^ σ candidate) :=
    cappedPower_correct _ _ _ _ _ hbo hco hto hb ht
  simp only [thresholdStep, eval_seq]
  change (Program.ifNZ _ _ _).eval τ candidate = _
  by_cases h : σ cap ≤ σ base ^ σ candidate
  · simp [Expr.eval, h, hτt, hτo, hτc, min_eq_left h]
  · have hlt : σ base ^ σ candidate < σ cap := Nat.lt_of_not_ge h
    simp [Program.eval, Expr.eval, h, hτt, hτo, hτc, min_eq_right hlt.le, hlt]

theorem BoundedWhileGrid_private_thresholdLoop_inv (candidate base cap out start least : ℕ) (σ : Store)
    (hco : candidate ≠ out) (hbo : base ≠ out) (hto : cap ≠ out) (htc : cap ≠ candidate)
    (hstart : 1 ≤ start) (hs : start ≤ least) (hcap : 1 ≤ σ cap) (hbase : 1 ≤ σ base)
    (htest : σ cap ≤ (if base = candidate then least else σ base) ^ least)
    (hfail : ∀ i, start ≤ i → i < least →
      (if base = candidate then i else σ base) ^ i < σ cap)
    (hinit : σ candidate = start) :
    ∀ k, let τ := loopEval (thresholdStep candidate base cap out) k σ
      τ candidate = min least (start + k) ∧ τ cap = σ cap ∧
        τ base = if base = candidate then τ candidate else σ base := by
  intro k
  induction k with
  | zero =>
    simp only [loopEval_zero, Nat.add_zero, min_eq_right hs, hinit, true_and]
    split <;> rename_i h
    · simpa [h] using hinit
    · rfl
  | succ k ih =>
    let τ := loopEval (thresholdStep candidate base cap out) k σ
    change τ candidate = min least (start + k) ∧ τ cap = σ cap ∧
      τ base = (if base = candidate then τ candidate else σ base) at ih
    rw [loopEval_succ_snoc]
    have hτc : start ≤ τ candidate := by rw [ih.1]; exact le_min hs (by omega)
    have hτb : 1 ≤ τ base := by rw [ih.2.2]; split <;> omega
    have hc := BoundedWhileGrid_private_thresholdStep_correct candidate base cap out τ hco hbo hto hτb (by simpa [ih.2.1] using hcap)
    have he : (thresholdStep candidate base cap out).eval τ candidate = min least (start + (k + 1)) := by
      by_cases h : start + k < least
      · have hh : τ candidate = start + k := by rw [ih.1, min_eq_right h.le]
        have hf := hfail (start + k) (by omega) h
        rw [ih.2.1, ih.2.2, hh, ite_eq_right (Nat.not_le_of_lt hf)] at hc
        rw [hc, min_eq_right (by omega : start + (k + 1) ≤ least)]
        omega
      · have hh : τ candidate = least := by rw [ih.1, min_eq_left (Nat.le_of_not_gt h)]
        rw [ih.2.1, ih.2.2, hh, if_pos htest] at hc
        rw [hc, min_eq_left (by omega : least ≤ start + (k + 1))]
    exact ⟨he, (BoundedWhileGrid_private_thresholdStep_frame _ _ _ _ _ _ hto htc).trans ih.2.1, by
      split
      · rename_i h
        rw [h]
      · rename_i h
        rw [BoundedWhileGrid_private_thresholdStep_frame _ _ _ _ _ _ hbo h]
        exact ih.2.2.trans (ite_eq_right h)⟩

theorem thresholdSearch_correct (candidate base cap out start least : ℕ) (σ : Store)
    (hco : candidate ≠ out) (hbo : base ≠ out) (hto : cap ≠ out) (htc : cap ≠ candidate)
    (hstart : 1 ≤ start) (hs : start ≤ least) (hlen : least ≤ start + σ cap)
    (hcap : 1 ≤ σ cap) (hbase : base ≠ candidate → 1 ≤ σ base)
    (htest : σ cap ≤ (if base = candidate then least else σ base) ^ least)
    (hfail : ∀ i, start ≤ i → i < least →
      (if base = candidate then i else σ base) ^ i < σ cap) :
    (thresholdSearch candidate base cap out start).eval σ candidate = least := by
  let τ := writeReg σ candidate start
  have ht : τ cap = σ cap := writeReg_diff _ _ _ _ htc
  have hb (i : ℕ) : (if base = candidate then i else τ base) =
      (if base = candidate then i else σ base) := by
    split
    · rfl
    · rename_i h
      rw [show τ base = σ base from writeReg_diff _ _ _ _ h]
  have hp : 1 ≤ τ base := by
    by_cases h : base = candidate
    · rw [h]; simpa [τ] using hstart
    · rw [show τ base = σ base from writeReg_diff _ _ _ _ h]; exact hbase h
  have hi := BoundedWhileGrid_private_thresholdLoop_inv candidate base cap out start least τ hco hbo hto htc hstart hs
    (by simpa only [ht] using hcap) hp
    (by simpa only [ht, hb] using htest)
    (fun i hi hj => by simpa only [ht, hb] using hfail i hi hj)
    (writeReg_same _ _ _) (σ cap)
  rw [thresholdSearch, eval_seq, eval_forN, eval_assign]
  simp only [Expr.eval]
  change (loopEval (thresholdStep candidate base cap out) (τ cap) τ) candidate = least
  rw [ht, hi.1, min_eq_left hlen]


theorem BoundedWhileGrid_private_thresholdStep_bounded (B candidate base cap out : ℕ) (σ : Store)
    (hr : out ≤ B ∧ base ≤ B ∧ candidate ≤ B ∧ cap ≤ B)
    (hco : candidate ≠ out) (hbo : base ≠ out) (hto : cap ≠ out)
    (hb : 1 ≤ σ base) (ht : 1 ≤ σ cap) (hprod : σ cap * σ base ≤ B)
    (hinc : σ candidate + 1 ≤ B) :
    ProgramBoundedIn B σ (thresholdStep candidate base cap out) := by
  let τ := (cappedPower out base candidate cap).eval σ
  have hf : τ candidate = σ candidate := cappedPower_frame _ _ _ _ _ _ hco
  refine ⟨cappedPower_bounded B out base candidate cap σ hr hbo hto hb ht hprod, ?_⟩
  have h : ExprBoundedIn B τ (.add (.reg candidate) (.const 1)) :=
    ⟨hr.2.2.1, show 1 ≤ B by omega, by simpa only [Expr.eval, hf] using hinc⟩
  exact ⟨⟨hr.1, hr.2.2.2⟩, ⟨hr.2.2.1, h⟩, trivial⟩

theorem thresholdSearch_bounded (B candidate base cap out start : ℕ) (σ : Store)
    (hr : out ≤ B ∧ base ≤ B ∧ candidate ≤ B ∧ cap ≤ B)
    (hco : candidate ≠ out) (hbo : base ≠ out) (hto : cap ≠ out) (htc : cap ≠ candidate)
    (hstart : 1 ≤ start) (ht : 1 ≤ σ cap) (hb : base ≠ candidate → 1 ≤ σ base)
    (hinc : start + σ cap ≤ B)
    (hprod : σ cap * (if base = candidate then start + σ cap else σ base) ≤ B) :
    ProgramBoundedIn B σ (thresholdSearch candidate base cap out start) := by
  let τ := writeReg σ candidate start
  have hcap : τ cap = σ cap := writeReg_diff _ _ _ _ htc
  have inv (k : ℕ) :
      let s := loopEval (thresholdStep candidate base cap out) k τ
      start ≤ s candidate ∧ s candidate ≤ start + k ∧ s cap = σ cap ∧
        s base = if base = candidate then s candidate else σ base := by
    induction k with
    | zero =>
      dsimp only
      rw [loopEval_zero]
      have htc' : τ candidate = start := writeReg_same _ _ _
      refine ⟨htc'.ge, by simpa only [htc', Nat.add_zero] using (le_rfl : start ≤ start), hcap, ?_⟩
      split
      · rename_i h
        rw [h]
      · rename_i h
        exact writeReg_diff _ _ _ _ h
    | succ k ih =>
      let s := loopEval (thresholdStep candidate base cap out) k τ
      change start ≤ s candidate ∧ s candidate ≤ start + k ∧ s cap = σ cap ∧
        s base = (if base = candidate then s candidate else σ base) at ih
      dsimp only
      rw [loopEval_succ_snoc]
      have hsbase : 1 ≤ s base := by
        rw [ih.2.2.2]
        split
        · omega
        · exact hb (by assumption)
      have step := BoundedWhileGrid_private_thresholdStep_correct candidate base cap out s hco hbo hto hsbase
        (by simpa only [ih.2.2.1] using ht)
      refine ⟨?_, ?_, (BoundedWhileGrid_private_thresholdStep_frame _ _ _ _ _ _ hto htc).trans ih.2.2.1, ?_⟩
      · rw [step]; split <;> omega
      · rw [step]; split <;> omega
      · split
        · rename_i h
          rw [h]
        · rename_i h
          rw [BoundedWhileGrid_private_thresholdStep_frame _ _ _ _ _ _ hbo h]
          exact ih.2.2.2.trans (ite_eq_right h)
  unfold thresholdSearch
  refine ⟨⟨hr.2.2.1, show start ≤ B by omega⟩, hr.2.2.2, ?_⟩
  simp only [eval_assign, Expr.eval]
  change ∀ k < τ cap, ProgramBoundedIn B (loopEval (thresholdStep candidate base cap out) k τ)
    (thresholdStep candidate base cap out)
  intro k hk
  let s := loopEval (thresholdStep candidate base cap out) k τ
  have hi : start ≤ s candidate ∧ s candidate ≤ start + k ∧ s cap = σ cap ∧
      s base = (if base = candidate then s candidate else σ base) := inv k
  obtain ⟨hbelow, habove, hscap, hsbase⟩ := hi
  have hk' : k < σ cap := by simpa only [hcap] using hk
  have hs : s base ≤ (if base = candidate then start + σ cap else σ base) := by
    rw [hsbase]
    split <;> omega
  apply BoundedWhileGrid_private_thresholdStep_bounded B candidate base cap out s hr hco hbo hto
  · rw [hsbase]
    split
    · omega
    · exact hb (by assumption)
  · simpa only [hscap] using ht
  · rw [hscap]
    exact (Nat.mul_le_mul_left _ hs).trans hprod
  · omega

def initThreshold : Program := .assign 7 (.add (.mul (.const 2) (.reg 2)) (.const 1))

def alphabetProgram : Program := thresholdSearch 5 5 7 8 3

def digitsProgram : Program := thresholdSearch 6 5 7 8 1

def gridProgram : Program := .seq initThreshold (.seq alphabetProgram digitsProgram)

theorem BoundedWhileGrid_private_alphabet_le_identifiers (n : ℕ) : alphabetSize n ≤ identifierCount n + 3 := by
  apply alphabetSize_min
  · omega
  · calc
      identifierCount n ≤ (identifierCount n + 3) ^ 1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem BoundedWhileGrid_private_initThreshold_eval (σ : Store) :
    initThreshold.eval σ = writeReg σ 7 (identifierCount (σ 2)) := by
  simp only [initThreshold, identifierCount, eval_assign, Expr.eval]

theorem BoundedWhileGrid_private_alphabetProgram_correct (σ : Store) (n : ℕ) (hcap : σ 7 = identifierCount n) :
    alphabetProgram.eval σ 5 = alphabetSize n := by
  have hs := alphabetSize_spec n
  refine thresholdSearch_correct 5 5 7 8 3 (alphabetSize n) σ
    (by decide) (by decide) (by decide) (by decide) (by decide) hs.1 ?_ ?_ ?_ ?_ ?_
  · rw [hcap]; have := BoundedWhileGrid_private_alphabet_le_identifiers n; omega
  · rw [hcap]; simp [identifierCount]
  · intro h; exact (h rfl).elim
  · simpa [hcap] using hs.2
  · intro i hi hlt
    simp only [if_pos rfl, hcap]
    exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt hlt) (alphabetSize_min n i hi h))

theorem BoundedWhileGrid_private_digitsProgram_correct (σ : Store) (n : ℕ) (hcap : σ 7 = identifierCount n)
    (hbase : σ 5 = alphabetSize n) : digitsProgram.eval σ 6 = digitCount n := by
  have hs := digitCount_spec n
  have hb := alphabetSize_spec n
  have hg (n : ℕ) : digitCount n ≤ identifierCount n := by
    apply digitCount_min n
    · simp [identifierCount]
    · have h : 1 < alphabetSize n := by have := (alphabetSize_spec n).1; omega
      exact (Nat.lt_pow_self h).le
  apply thresholdSearch_correct 6 5 7 8 1 (digitCount n) σ <;> try decide
  · exact hs.1
  · rw [hcap]; have := hg n; omega
  · rw [hcap]; simp [identifierCount]
  · intro _
    rw [hbase]; omega
  · simpa [hcap, hbase] using hs.2
  · intro i hi hlt
    simp only [show (5 : ℕ) ≠ 6 by decide, ite_false, hcap, hbase]
    exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt hlt) (digitCount_min n i hi h))

theorem gridProgram_correct (σ : Store) :
    (gridProgram.eval σ) 5 = alphabetSize (σ 2) ∧ (gridProgram.eval σ) 6 = digitCount (σ 2) := by
  let τ := initThreshold.eval σ
  let s := alphabetProgram.eval τ
  have hcap : τ 7 = identifierCount (σ 2) := by
    simp [τ, BoundedWhileGrid_private_initThreshold_eval]
  have hs : s 5 = alphabetSize (σ 2) := BoundedWhileGrid_private_alphabetProgram_correct τ _ hcap
  have hscap : s 7 = identifierCount (σ 2) :=
    (thresholdSearch_frame 5 5 7 8 3 7 τ (by decide) (by decide)).trans hcap
  have he : gridProgram.eval σ = digitsProgram.eval s := by
    simp only [gridProgram, eval_seq, s, τ]
  rw [he]
  exact ⟨(thresholdSearch_frame 6 5 7 8 1 5 s (by decide) (by decide)).trans hs,
    BoundedWhileGrid_private_digitsProgram_correct s (σ 2) hscap hs⟩


theorem gridProgram_frame (σ : Store) (r : ℕ)
    (h5 : r ≠ 5) (h6 : r ≠ 6) (h7 : r ≠ 7) (h8 : r ≠ 8) :
    (gridProgram.eval σ) r = σ r := by
  simp only [gridProgram, eval_seq, alphabetProgram, digitsProgram]
  rw [thresholdSearch_frame _ _ _ _ _ _ _ h8 h6,
    thresholdSearch_frame _ _ _ _ _ _ _ h8 h5, BoundedWhileGrid_private_initThreshold_eval, writeReg_diff _ _ _ _ h7]

theorem gridProgram_scanFree : ScanFree gridProgram :=
  ⟨trivial, thresholdSearch_scanFree _ _ _ _ _, thresholdSearch_scanFree _ _ _ _ _⟩

open ExplicitDivision.BoundedWhileInput NPComplete.SAT

def dimensionProgram : Program := .seq inputProgram gridProgram

def dimensionBound (L : ℕ) : ℕ := (2 * L + 4) ^ 2 + inputBound L

theorem BoundedWhileGrid_private_gridProgram_bounded (σ : Store) (L : ℕ) (hn : σ 2 ≤ L) :
    ProgramBoundedIn (dimensionBound L) σ gridProgram := by
  let M := 2 * L + 4
  let B := dimensionBound L
  let τ := initThreshold.eval σ
  let s := alphabetProgram.eval τ
  let k := identifierCount (σ 2)
  have hk : 1 ≤ k := by simp [k, identifierCount]
  have hkM : k + 3 ≤ M := by unfold k M identifierCount; omega
  have hM : M ≤ B := by
    have hh : M ≤ M * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ M by unfold M; omega)
    unfold B dimensionBound
    change M ≤ M ^ 2 + inputBound L
    rw [pow_two]
    omega
  have hB : 8 ≤ B := by
    have h := Nat.le_add_left (inputBound L) (M ^ 2)
    change inputBound L ≤ B at h
    unfold inputBound relocateControlGap at h
    omega
  have hcap : τ 7 = k := by simp [τ, BoundedWhileGrid_private_initThreshold_eval, k]
  have hs : s 5 = alphabetSize (σ 2) := BoundedWhileGrid_private_alphabetProgram_correct τ _ hcap
  have hscap : s 7 = k :=
    (thresholdSearch_frame 5 5 7 8 3 7 τ (by decide) (by decide)).trans hcap
  have hprod {x : ℕ} (hx : x ≤ M) : k * x ≤ B := by
    calc
      k * x ≤ M * M := Nat.mul_le_mul (by omega) hx
      _ ≤ B := by change M * M ≤ M ^ 2 + inputBound L; rw [pow_two]; omega
  have hinit : ProgramBoundedIn B σ initThreshold := by
    change 7 ≤ B ∧ (2 ≤ B ∧ 2 ≤ B ∧ 2 * σ 2 ≤ B) ∧ 1 ≤ B ∧ 2 * σ 2 + 1 ≤ B
    unfold k identifierCount at hkM
    omega
  have hα : ProgramBoundedIn B τ alphabetProgram := by
    apply thresholdSearch_bounded B 5 5 7 8 3 τ
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hcap]; exact hk
    · intro h; exact (h rfl).elim
    · rw [hcap]; omega
    · simpa [hcap, Nat.add_comm] using hprod hkM
  have hδ : ProgramBoundedIn B s digitsProgram := by
    apply thresholdSearch_bounded B 6 5 7 8 1 s
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hscap]; exact hk
    · intro _
      rw [hs]
      have h := (alphabetSize_spec (σ 2)).1
      omega
    · rw [hscap]; omega
    · simp only [hscap, hs, show (5 : ℕ) ≠ 6 by decide, ite_false]
      exact hprod ((BoundedWhileGrid_private_alphabet_le_identifiers (σ 2)).trans hkM)
  exact ⟨hinit, hα, hδ⟩

theorem dimensionProgram_correct (f : ValidThreeCNF) :
    let τ := dimensionProgram.eval (bitInputStore f.encode)
    τ 0 = f.encode.length ∧ τ 2 = f.val.numVars ∧ τ 3 = f.val.clauses.length ∧
      τ 1 = clauseStart f ∧ BitsFrom τ (clauseStart f) (clauseBits f) ∧
      τ 5 = alphabetSize f.val.numVars ∧ τ 6 = digitCount f.val.numVars ∧
      τ 7 = identifierCount f.val.numVars := by
  let σ := inputProgram.eval (bitInputStore f.encode)
  have hi : σ 0 = f.encode.length ∧ σ 2 = f.val.numVars ∧ σ 3 = f.val.clauses.length ∧
      σ 1 = clauseStart f ∧ BitsFrom σ (clauseStart f) (clauseBits f) :=
    inputProgram_correct f
  have h (r : ℕ) (h5 : r ≠ 5) (h6 : r ≠ 6) (h7 : r ≠ 7) (h8 : r ≠ 8) :
      (gridProgram.eval σ) r = σ r := gridProgram_frame σ r h5 h6 h7 h8
  have hd := gridProgram_correct σ
  have hlarge : 8 < clauseStart f := by unfold clauseStart inputBase relocateControlGap; omega
  have htarget : (gridProgram.eval σ) 7 = identifierCount f.val.numVars := by
    simp only [gridProgram, eval_seq, alphabetProgram, digitsProgram]
    rw [thresholdSearch_frame _ _ _ _ _ _ _ (by decide) (by decide),
      thresholdSearch_frame _ _ _ _ _ _ _ (by decide) (by decide),
      BoundedWhileGrid_private_initThreshold_eval, writeReg_same, hi.2.1]
  dsimp only
  rw [show dimensionProgram.eval (bitInputStore f.encode) = gridProgram.eval σ from
    eval_seq _ _ _]
  refine ⟨(h 0 (by decide) (by decide) (by decide) (by decide)).trans hi.1,
    (h 2 (by decide) (by decide) (by decide) (by decide)).trans hi.2.1,
    (h 3 (by decide) (by decide) (by decide) (by decide)).trans hi.2.2.1,
    (h 1 (by decide) (by decide) (by decide) (by decide)).trans hi.2.2.2.1, ?_,
    hd.1.trans (congrArg alphabetSize hi.2.1), hd.2.trans (congrArg digitCount hi.2.1), htarget⟩
  apply bitsFrom_of_eq_on (hb := hi.2.2.2.2)
  intro j _
  exact h _ (by omega) (by omega) (by omega) (by omega)

theorem dimensionProgram_bounded (f : ValidThreeCNF) :
    ProgramBoundedIn (dimensionBound f.encode.length) (bitInputStore f.encode) dimensionProgram := by
  have hn := encodeThreeCNF_numVars_succ_le f.val
  change f.val.numVars + 1 ≤ f.encode.length at hn
  have h : (inputProgram.eval (bitInputStore f.encode)) 2 = f.val.numVars :=
    (inputProgram_correct f).2.1
  refine ⟨programBoundedIn_mono _ ?_ (inputProgram_bounded f),
    BoundedWhileGrid_private_gridProgram_bounded _ _ (h.trans_le (by omega))⟩
  unfold dimensionBound
  omega

theorem dimensionProgram_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, dimensionProgram.cost (bitInputStore f.encode) ≤
        c * (f.encode.length + 1) ^ c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c * (f.encode.length + 1) ^ bit_c ∧
        CompiledOperandBound dimensionProgram f.encode W) := by
  let q : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ^ 2 +
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (relocateControlGap + 8))
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode dimensionProgram dimensionBound q
  · intro length
    simp [q, dimensionBound, inputBound, Nat.add_assoc]
  · refine ⟨?_, gridProgram_scanFree⟩
    simp [inputProgram, initCursor, decodeHeader, relocateProg, relocateSetup, relocateStep,
      relocateCtlAssign, decodeThreeCNFHeaderProgAt, decodeUnaryProgAt, decodeUnaryStep, ScanFree]
  · exact dimensionProgram_bounded

end ExplicitDivision.BoundedWhileGrid



