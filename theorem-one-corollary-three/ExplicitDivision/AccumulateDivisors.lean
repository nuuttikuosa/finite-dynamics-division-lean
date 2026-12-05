module

public import Mathlib
public import ExplicitDivision.AccumulateTerms

/-! Apply the signed term scan to each divisor cycle. The source lists
remain in memory outside the output histogram. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def DivisorData (s : Store) (p : ℕ) (as : List ℕ) : Prop :=
  ∀ i (hi : i < as.length), s (p+i) = as[i]

abbrev DivisorRun (r : ℕ) : Prop := TermRun r ∧ r ≠ 35 ∧ r ≠ 61

def loadDivisorCycle : Program :=
  .seq (.assign 35 (.regInd (.reg 61))) (.assign 62 (.reg 60))

def accumulateDivisor : Program :=
  .seq loadDivisorCycle (.seq accumulateTerms (incr 61))

def accumulateDivisors : Program := .forN (.reg 59) accumulateDivisor

theorem accumulateDivisor_scanFree : ScanFree accumulateDivisor :=
  ⟨⟨trivial, trivial⟩, accumulateTerms_scanFree, trivial⟩

theorem accumulateDivisors_scanFree : ScanFree accumulateDivisors := accumulateDivisor_scanFree

theorem AccumulateDivisors_private_accumulateDivisor_correct_bounded (B limit M : ℕ) (s : Store)
    (ts : List SignedCycleTerm) (a : ℕ) (hS : StoreValuesLe B s)
    (hsrc : 63 < s 60) (hdiv : 63 < s 61) (hsep : s 60+3*ts.length ≤ s 41)
    (ha' : s 61+1 ≤ s 41) (ha : 0 < a) (hp : s 41+2*limit ≤ B)
    (hread : s (s 61) = a) (hdata : TermData s (s 60) ts) (hlen : s 63 = ts.length)
    (hfit : ∀ x ∈ ts, TermFit B a limit M x)
    (H : ℕ) (hv : ∀ d e, d < limit → e ≤ 1 → s (bucket (s 41) d e) ≤ H)
    (hbound : H+ts.length*M ≤ B) :
    let t := accumulateDivisor.eval s
    (t 61 = s 61+1 ∧
      (∀ d e, d < limit → e ≤ 1 →
        t (bucket (s 41) d e) = s (bucket (s 41) d e)+termTotal ts a d e) ∧
      (∀ r, DivisorRun r → (r < s 41 ∨ s 41+2*limit ≤ r) → t r = s r)) ∧
    ProgramBoundedIn B s accumulateDivisor := by
  let t := loadDivisorCycle.eval s
  let u := accumulateTerms.eval t
  let v := writeReg u 61 (u 61+1)
  have hB : 64 ≤ B := le_trans (by omega : 64 ≤ s 41) (hS 41)
  have ht : t = writeReg (writeReg s 35 a) 62 (s 60) := by
    simp [t, loadDivisorCycle, eval_seq, eval_assign, Expr.eval, hread, writeReg_diff]
  have htf (r : ℕ) (h₁ : r ≠ 35) (h₂ : r ≠ 62) : t r = s r := by
    simp [ht, writeReg_diff, h₁, h₂]
  have ht35 : t 35 = a := by simp [ht, writeReg_diff]
  have ht62 : t 62 = s 60 := by simp [ht]
  have ht41 : t 41 = s 41 := htf _ (by decide) (by decide)
  have ht63 : t 63 = s 63 := htf _ (by decide) (by decide)
  have htB : ProgramBoundedIn B s loadDivisorCycle :=
    ⟨⟨show 35 ≤ B by omega, show 61 ≤ B by omega, hS 61⟩,
      show 62 ≤ B by omega, show 60 ≤ B by omega⟩
  have htS := program_eval_storeValuesLe s loadDivisorCycle (by omega) hS htB ⟨trivial,trivial⟩
  have htData : TermData t (t 62) ts := by
    intro i hi
    rw [ht62, htf _ (by omega) (by omega), htf _ (by omega) (by omega), htf _ (by omega) (by omega)]
    exact hdata i hi
  obtain ⟨⟨_, huHist, huFrame⟩, huB⟩ := accumulateTerms_correct_bounded B limit M ts t htS
    (by omega) (by omega) (by omega) (by omega) htData (ht63.trans hlen)
    (by rw [ht35]; exact hfit) H
    (by intro d e hd he; rw [ht41, htf _ (by unfold bucket; omega) (by unfold bucket; omega)]
        exact hv _ _ hd he) hbound
  have hu61 : u 61 = s 61 :=
    (huFrame 61 (by decide) (Or.inl (by omega))).trans (htf 61 (by decide) (by decide))
  have hvB : ProgramBoundedIn B u (incr 61) :=
    ⟨show 61 ≤ B by omega, show 61 ≤ B by omega, show 1 ≤ B by omega,
      show u 61+1 ≤ B by omega⟩
  simp only [accumulateDivisor, eval_seq, programBoundedIn_seq_iff]
  have hv : (incr 61).eval u = v := by simp [incr, eval_assign, Expr.eval, v]
  change _ ∧ ProgramBoundedIn B s loadDivisorCycle ∧ ProgramBoundedIn B t accumulateTerms ∧
    ProgramBoundedIn B u (incr 61)
  refine ⟨⟨?_, ?_, ?_⟩, htB, huB, hvB⟩
  · change (incr 61).eval u 61 = _
    rw [hv]
    simp [v, hu61]
  · intro d e hd he
    have hr : 63 < bucket (s 41) d e := by unfold bucket; omega
    change (incr 61).eval u (bucket (s 41) d e) = _
    rw [hv, show v (bucket (s 41) d e) = u (bucket (s 41) d e) from
      writeReg_diff _ _ _ _ (by omega), ← ht41]
    change accumulateTerms.eval t (bucket (t 41) d e) = _
    rw [huHist _ _ hd he, ht41, ht35, htf _ (by omega) (by omega)]
  · intro r hr hr'
    change (incr 61).eval u r = s r
    rw [hv, show v r = u r from writeReg_diff _ _ _ _ hr.2.2]
    exact (huFrame r hr.1 (by simpa only [ht41] using hr')).trans (htf r hr.2.1 hr.1.2.2.2.2.2)

def divisorTotal (as : List ℕ) (ts : List SignedCycleTerm) (d sign : ℕ) : ℕ :=
  (as.map fun a => termTotal ts a d sign).sum

theorem AccumulateDivisors_private_accumulateDivisors_loop (B limit M : ℕ) (as : List ℕ) (ts : List SignedCycleTerm)
    (s : Store) (hS : StoreValuesLe B s) (hsrc : 63 < s 60) (hdiv : 63 < s 61)
    (hsep : s 60+3*ts.length ≤ s 41) (ha' : s 61+as.length ≤ s 41)
    (hp : s 41+2*limit ≤ B) (hread : DivisorData s (s 61) as)
    (hdata : TermData s (s 60) ts) (hlen : s 63 = ts.length)
    (hfit : ∀ a ∈ as, 0 < a ∧ ∀ x ∈ ts, TermFit B a limit M x)
    (H : ℕ) (hv : ∀ d e, d < limit → e ≤ 1 → s (bucket (s 41) d e) ≤ H)
    (hbound : H+as.length*(ts.length*M) ≤ B) :
    let t := loopEval accumulateDivisor as.length s
    (t 61 = s 61+as.length ∧
      (∀ d e, d < limit → e ≤ 1 →
        t (bucket (s 41) d e) = s (bucket (s 41) d e)+divisorTotal as ts d e) ∧
      (∀ r, DivisorRun r → (r < s 41 ∨ s 41+2*limit ≤ r) → t r = s r)) ∧
    ∀ j, j < as.length → ProgramBoundedIn B (loopEval accumulateDivisor j s) accumulateDivisor := by
  induction as generalizing s H with
  | nil => simp [divisorTotal]
  | cons a as ih =>
    have hB : 64 ≤ B := le_trans (by omega : 64 ≤ s 41) (hS 41)
    have hl : s 61+as.length+1 ≤ s 41 := by simpa [Nat.add_assoc] using ha'
    have hnext : H+ts.length*M+as.length*(ts.length*M) ≤ B := by
      simp only [List.length_cons, Nat.succ_mul] at hbound
      omega
    obtain ⟨ha, haFit⟩ := hfit a (by simp)
    have haRead : s (s 61) = a := by simpa using hread 0 (by simp)
    let t := accumulateDivisor.eval s
    obtain ⟨⟨ht61, htHist, htFrame⟩, htB⟩ := AccumulateDivisors_private_accumulateDivisor_correct_bounded B limit M s ts a
      hS hsrc hdiv hsep (by omega) ha hp haRead hdata hlen haFit H hv (by omega)
    change t 61 = s 61+1 at ht61
    change ∀ d e, d < limit → e ≤ 1 →
      t (bucket (s 41) d e) = s (bucket (s 41) d e)+termTotal ts a d e at htHist
    change ∀ r, DivisorRun r → (r < s 41 ∨ s 41+2*limit ≤ r) → t r = s r at htFrame
    have ht41 : t 41 = s 41 := htFrame 41 (by decide) (Or.inl (by omega))
    have ht60 : t 60 = s 60 := htFrame 60 (by decide) (Or.inl (by omega))
    have ht63 : t 63 = s 63 := htFrame 63 (by decide) (Or.inl (by omega))
    have hf (r : ℕ) (h : 63 < r) (ho : r < s 41) : t r = s r :=
      htFrame r ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
        by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩ (Or.inl ho)
    have htData : TermData t (t 60) ts := by
      intro i hi
      rw [ht60, hf _ (by omega) (by omega), hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
      exact hdata i hi
    have htDiv : DivisorData t (t 61) as := by
      intro i hi
      rw [ht61, hf _ (by omega) (by omega), Nat.add_right_comm]
      exact hread (i+1) (by simp only [List.length_cons]; omega)
    have htS := program_eval_storeValuesLe s accumulateDivisor (by omega) hS htB accumulateDivisor_scanFree
    obtain ⟨⟨huAddr, huHist, huFrame⟩, huB⟩ := ih t htS (by omega) (by omega) (by omega)
      (by omega) (by omega) htDiv htData (ht63.trans hlen)
      (by intro e he; exact hfit _ (by simp [he]))
      (H+ts.length*M)
      (by intro d e hd he; rw [ht41, htHist _ _ hd he]
          exact Nat.add_le_add (hv _ _ hd he) (termTotal_le ts B a limit M d e haFit)) hnext
    simp only [List.length_cons, loopEval_succ]
    refine ⟨⟨by rw [huAddr, ht61]; omega, ?_, ?_⟩, ?_⟩
    · intro d e hd he
      change loopEval accumulateDivisor as.length t (bucket (s 41) d e) = _
      rw [← ht41, huHist _ _ hd he, ht41, htHist _ _ hd he]
      change s (bucket (s 41) d e)+termTotal ts a d e+divisorTotal as ts d e =
        s (bucket (s 41) d e)+(termTotal ts a d e+divisorTotal as ts d e)
      omega
    · intro r hr hr'
      change loopEval accumulateDivisor as.length t r = _
      exact (huFrame r hr (by simpa only [ht41] using hr')).trans (htFrame _ hr hr')
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using htB
      | succ j => rw [loopEval_succ]; exact huB _ (by omega)

theorem accumulateDivisors_correct_bounded (B limit M : ℕ) (as : List ℕ) (ts : List SignedCycleTerm)
    (s : Store) (hS : StoreValuesLe B s) (hsrc : 63 < s 60) (hdiv : 63 < s 61)
    (hsep : s 60+3*ts.length ≤ s 41) (ha' : s 61+as.length ≤ s 41)
    (hp : s 41+2*limit ≤ B) (hread : DivisorData s (s 61) as)
    (hdata : TermData s (s 60) ts) (hlen : s 63 = ts.length) (haLen : s 59 = as.length)
    (hfit : ∀ a ∈ as, 0 < a ∧ ∀ x ∈ ts, TermFit B a limit M x)
    (H : ℕ) (hv : ∀ d e, d < limit → e ≤ 1 → s (bucket (s 41) d e) ≤ H)
    (hbound : H+as.length*(ts.length*M) ≤ B) :
    let t := accumulateDivisors.eval s
    (t 61 = s 61+as.length ∧
      (∀ d e, d < limit → e ≤ 1 →
        t (bucket (s 41) d e) = s (bucket (s 41) d e)+divisorTotal as ts d e) ∧
      (∀ r, DivisorRun r → r < s 41 ∨ s 41+2*limit ≤ r → t r = s r)) ∧
    ProgramBoundedIn B s accumulateDivisors := by
  obtain ⟨h, hb⟩ := AccumulateDivisors_private_accumulateDivisors_loop B limit M as ts s hS hsrc hdiv hsep ha' hp hread hdata
    hlen hfit H hv hbound
  simp only [accumulateDivisors, eval_forN, Expr.eval, programBoundedIn_forN_iff, haLen]
  exact ⟨h, show 59 ≤ B by have := hS 60; omega, hb⟩

theorem accumulateDivisors_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s accumulateDivisors →
      accumulateDivisors.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ accumulateDivisors_scanFree

end ExplicitDivision.TheoremOne
