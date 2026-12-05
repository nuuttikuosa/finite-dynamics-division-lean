module

public import Mathlib
public import ExplicitDivision.AccumulatePairs
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Multiply one divisor cycle by the ordered list of signed terms. The
case of repeated periods accumulates into the same bucket. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

structure SignedCycleTerm where
  period : ℕ
  sign : ℕ
  magnitude : ℕ

def SignedCycleTerm.contribution (t : SignedCycleTerm) (a d sign : ℕ) : ℕ :=
  if Nat.lcm a t.period = d ∧ t.sign = sign then Nat.gcd a t.period*t.magnitude else 0

def TermData (s : Store) (p : ℕ) (ts : List SignedCycleTerm) : Prop :=
  ∀ i (hi : i < ts.length),
    s (p+3*i) = ts[i].period ∧ s (p+3*i+1) = ts[i].sign ∧ s (p+3*i+2) = ts[i].magnitude

abbrev TermRun (r : ℕ) : Prop :=
  PairScratch r ∧ r ≠ 36 ∧ r ≠ 42 ∧ r ≠ 43 ∧ r ≠ 44 ∧ r ≠ 62

def termRead (j : ℕ) : Expr := .regInd (.add (.reg 62) (.const j))

def loadSignedTerm : Program :=
  .seq (.assign 36 (termRead 0)) (.seq (.assign 42 (termRead 1)) (.assign 43 (termRead 2)))

def accumulateTerm : Program :=
  .seq loadSignedTerm (.seq accumulatePair (.assign 62 (.add (.reg 62) (.const 3))))

def accumulateTerms : Program := .forN (.reg 63) accumulateTerm

theorem accumulateTerm_scanFree : ScanFree accumulateTerm :=
  ⟨⟨trivial, trivial, trivial⟩, accumulatePair_scanFree, trivial⟩

theorem accumulateTerms_scanFree : ScanFree accumulateTerms := accumulateTerm_scanFree

theorem accumulateTerm_correct_bounded (B : ℕ) (s : Store) (x : SignedCycleTerm)
    (hs : StoreValuesLe B s) (hsrc : 63 < s 62) (hsep : s 62+3 ≤ s 41)
    (hval0 : s (s 62) = x.period) (hval1 : s (s 62+1) = x.sign)
    (hval2 : s (s 62+2) = x.magnitude)
    (ha : 0 < s 35) (hsum : s 35+x.period ≤ B) (hprod : s 35*x.period ≤ B)
    (nb : bucket (s 41) (Nat.lcm (s 35) x.period) x.sign ≤ B)
    (nv : s (bucket (s 41) (Nat.lcm (s 35) x.period) x.sign)+
      Nat.gcd (s 35) x.period*x.magnitude ≤ B) :
    let b := bucket (s 41) (Nat.lcm (s 35) x.period) x.sign
    let t := accumulateTerm.eval s
    (t 62 = s 62+3 ∧ t b = s b + Nat.gcd (s 35) x.period*x.magnitude ∧
      (∀ r, TermRun r → r ≠ b → t r = s r)) ∧ ProgramBoundedIn B s accumulateTerm := by
  let t := loadSignedTerm.eval s
  let u := accumulatePair.eval t
  let v := writeReg u 62 (u 62+3)
  let b := bucket (s 41) (Nat.lcm (s 35) x.period) x.sign
  have hB : 64 ≤ B := le_trans (by omega : 64 ≤ s 41) (hs 41)
  have h62 : s 62+3 ≤ B := hsep.trans (hs 41)
  have ht : t = writeReg (writeReg (writeReg s 36 x.period) 42 x.sign) 43 x.magnitude := by
    simp [t, loadSignedTerm, termRead, eval_seq, eval_assign, Expr.eval, writeReg_diff,
      show s 62+1 ≠ 36 by omega, show s 62+2 ≠ 36 by omega, show s 62+2 ≠ 42 by omega,
      hval0, hval1, hval2]
  have hf (r : ℕ) (h₁ : r ≠ 36) (h₂ : r ≠ 42) (h₃ : r ≠ 43) : t r = s r := by
    simp [ht, writeReg_diff, h₁, h₂, h₃]
  have h35 : t 35 = s 35 := hf _ (by decide) (by decide) (by decide)
  have h36 : t 36 = x.period := by simp [ht, writeReg_diff]
  have h41 : t 41 = s 41 := hf _ (by decide) (by decide) (by decide)
  have h42 : t 42 = x.sign := by simp [ht, writeReg_diff]
  have h43 : t 43 = x.magnitude := by simp [ht]
  have h62' : t 62 = s 62 := hf _ (by decide) (by decide) (by decide)
  have hb : 63 < b := by unfold b bucket; omega
  have htb : t b = s b := hf _ (by omega) (by omega) (by omega)
  have htB : ProgramBoundedIn B s loadSignedTerm := by
    have h₀ : ProgramBoundedIn B s (.assign 36 (termRead 0)) :=
      ⟨show 36 ≤ B by omega, ⟨show 62 ≤ B by omega, show 0 ≤ B by omega,
        show s 62+0 ≤ B by omega⟩, show s 62+0 ≤ B by omega⟩
    let s₁ := writeReg s 36 x.period
    let s₂ := writeReg s₁ 42 x.sign
    have h₁ : (.assign 36 (termRead 0) : Program).eval s = s₁ := by
      simp [termRead, Expr.eval, eval_assign, hval0, s₁]
    have h₂ : (.assign 42 (termRead 1) : Program).eval s₁ = s₂ := by
      simp [termRead, Expr.eval, eval_assign, s₁, s₂, writeReg_diff,
        show s 62+1 ≠ 36 by omega, hval1]
    have hRead (q : Store) (j r : ℕ) (hq : q 62 = s 62) (hj : j ≤ 2) (hr : r ≤ B) :
        ProgramBoundedIn B q (.assign r (termRead j)) :=
      ⟨hr, ⟨show 62 ≤ B by omega, show j ≤ B by omega, show q 62+j ≤ B by omega⟩,
        show q 62+j ≤ B by omega⟩
    simp only [loadSignedTerm, programBoundedIn_seq_iff, h₁, h₂]
    exact ⟨h₀,
      hRead s₁ 1 42 (by simp [s₁, writeReg_diff]) (by decide) (by omega),
      hRead s₂ 2 43 (by simp [s₂, s₁, writeReg_diff]) (by decide) (by omega)⟩
  have htS := program_eval_storeValuesLe s loadSignedTerm (by omega) hs htB
    (by exact ⟨trivial, trivial, trivial⟩)
  obtain ⟨hbUpdate, hbFrame, hbBound⟩ := accumulatePair_correct_bounded B t htS (by omega)
    (by omega) (by rw [h35, h36]; exact hsum) (by rw [h35,h36]; exact hprod)
    (by rw [h41,h35,h36,h42]; exact nb)
    (by rw [h41,h35,h36,h42,h43]; exact htb ▸ nv)
  simp only [h41, h35, h36, h42, h43, ← show bucket (s 41) _ x.sign = b from rfl]
    at hbUpdate hbFrame
  change u b = t b + Nat.gcd (s 35) x.period*x.magnitude at hbUpdate
  change ∀ r, PairScratch r → r ≠ 44 → r ≠ b → u r = t r at hbFrame
  have hu62 : u 62 = s 62 := (hbFrame _ (by decide) (by decide) (by omega)).trans h62'
  have hpost : ProgramBoundedIn B u (.assign 62 (.add (.reg 62) (.const 3))) :=
    ⟨show 62 ≤ B by omega, show 62 ≤ B by omega, show 3 ≤ B by omega,
      show u 62+3 ≤ B by omega⟩
  simp only [accumulateTerm, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  change (_ ∧ _ ∧ _) ∧ (ProgramBoundedIn B s loadSignedTerm ∧
    ProgramBoundedIn B t accumulatePair ∧ ProgramBoundedIn B u (.assign 62 (.add (.reg 62) (.const 3))))
  refine ⟨⟨?_, ?_, ?_⟩, htB, hbBound, hpost⟩
  · change v 62 = _
    simp [v, hu62]
  · change v b = _
    rw [show v b = u b from writeReg_diff _ _ _ _ (by omega), hbUpdate, htb]
  · intro r hr hr'
    obtain ⟨hrp, hr36, hr42, hr43, hr44, hr62⟩ := hr
    exact (writeReg_diff _ _ _ _ hr62).trans ((hbFrame _ hrp hr44 hr').trans (hf _ hr36 hr42 hr43))

structure TermFit (B a limit magnitudeBound : ℕ) (x : SignedCycleTerm) : Prop where
  add_le : a + x.period ≤ B
  mul_le : a * x.period ≤ B
  period_lt : Nat.lcm a x.period < limit
  sign_le : x.sign ≤ 1
  weight_le : Nat.gcd a x.period*x.magnitude ≤ magnitudeBound

def termTotal (ts : List SignedCycleTerm) (a d sign : ℕ) : ℕ :=
  (ts.map fun x => x.contribution a d sign).sum

theorem termTotal_le (ts : List SignedCycleTerm) (B a limit M d sign : ℕ)
    (hfit : ∀ x ∈ ts, TermFit B a limit M x) :
    termTotal ts a d sign ≤ ts.length*M := by
  induction ts with
  | nil => simp [termTotal]
  | cons x xs ih =>
    have h := ih (fun y hy => hfit y (by simp [hy]))
    have hx : x.contribution a d sign ≤ M := by
      unfold SignedCycleTerm.contribution
      split
      · exact (hfit _ (by simp)).weight_le
      · omega
    change x.contribution a d sign + termTotal xs a d sign ≤ (xs.length+1)*M
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem AccumulateTerms_private_accumulateTerms_loop (B limit M : ℕ) (ts : List SignedCycleTerm) (s : Store)
    (hS : StoreValuesLe B s) (hsrc : 63 < s 62) (ha : 0 < s 35)
    (hsep : s 62 + 3*ts.length ≤ s 41) (hp : s 41+2*limit ≤ B)
    (hdata : TermData s (s 62) ts)
    (hfit : ∀ x ∈ ts, TermFit B (s 35) limit M x)
    (H : ℕ) (hv : ∀ d sign, d < limit → sign ≤ 1 → s (bucket (s 41) d sign) ≤ H)
    (hbound : H+ts.length*M ≤ B) :
    let t := loopEval accumulateTerm ts.length s
    (t 62 = s 62+3*ts.length ∧
      (∀ d sign, d < limit → sign ≤ 1 →
        t (bucket (s 41) d sign) = s (bucket (s 41) d sign)+termTotal ts (s 35) d sign) ∧
      (∀ r, TermRun r → (r < s 41 ∨ s 41+2*limit ≤ r) → t r = s r)) ∧
    ∀ j, j < ts.length → ProgramBoundedIn B (loopEval accumulateTerm j s) accumulateTerm := by
  induction ts generalizing s H with
  | nil => simp [termTotal]
  | cons x xs ih =>
    have hB : 64 ≤ B := le_trans (by omega : 64 ≤ s 62) (hS 62)
    have hx := hfit x (by simp)
    have hssep : s 62 + 3*xs.length+3 ≤ s 41 := by
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc] using hsep
    have hv₂ : H+M+xs.length*M ≤ B := by
      simp only [List.length_cons, Nat.succ_mul] at hbound
      omega
    let b := bucket (s 41) (Nat.lcm (s 35) x.period) x.sign
    have hbb : s 41 ≤ b ∧ b < s 41+2*limit := by
      have h := hx.period_lt
      have h' := hx.sign_le
      unfold b bucket
      omega
    obtain ⟨h0,h1,h2⟩ := hdata 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0 h1 h2
    let t := accumulateTerm.eval s
    obtain ⟨⟨ht62, htBucket, htFrame⟩, htB⟩ := accumulateTerm_correct_bounded B s x
      hS hsrc (by omega) h0 h1 h2 ha hx.add_le hx.mul_le (by change b ≤ B; omega)
      (by
        have h₁ : s b ≤ H := hv _ _ hx.period_lt hx.sign_le
        have h₂ := hx.weight_le
        change s b + Nat.gcd (s 35) x.period*x.magnitude ≤ B
        omega)
    change t 62 = s 62+3 at ht62
    change t b = s b+Nat.gcd (s 35) x.period*x.magnitude at htBucket
    change ∀ r, TermRun r → r ≠ b → t r = s r at htFrame
    have htBound (r : ℕ) (hr : TermRun r) (ho : r < s 41 ∨ s 41+2*limit ≤ r) : t r = s r := by
      apply htFrame _ hr
      rcases ho with h|h <;> omega
    have ht35 : t 35 = s 35 := htBound _ (by decide) (Or.inl (by omega))
    have ht41 : t 41 = s 41 := htFrame 41 (by decide) (by omega)
    have htV (d sign : ℕ) (hd : d < limit) (he : sign ≤ 1) :
        t (bucket (s 41) d sign) = s (bucket (s 41) d sign)+x.contribution (s 35) d sign := by
      have hr : 63 < bucket (s 41) d sign := by unfold bucket; omega
      by_cases hj : Nat.lcm (s 35) x.period = d ∧ x.sign = sign
      · rw [SignedCycleTerm.contribution, ite_eq_left hj]
        simpa only [b, hj.1, hj.2] using htBucket
      · have hk : bucket (s 41) d sign ≠ b := by
          intro heq
          apply hj
          have hsign := hx.sign_le
          unfold b bucket at heq
          constructor <;> omega
        rw [htFrame _ ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
          by omega,by omega,by omega,by omega,by omega⟩ hk, SignedCycleTerm.contribution,
          ite_eq_right hj, Nat.add_zero]
    have htD : TermData t (t 62) xs := by
      intro i hi
      have hstep := hdata (i+1) (by simp only [List.length_cons]; omega)
      have he : s 62+3*(i+1) = t 62+3*i := by omega
      simp only [List.getElem_cons_succ, he] at hstep
      have hlo : 63 < t 62+3*i := by omega
      obtain ⟨h0,h1,h2⟩ := hstep
      refine ⟨?_, ?_, ?_⟩
      all_goals
        rw [htBound _ ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
          by omega,by omega,by omega,by omega,by omega⟩ (Or.inl (by omega))]
        assumption
    have htS := program_eval_storeValuesLe s accumulateTerm (by omega) hS htB accumulateTerm_scanFree
    obtain ⟨⟨huAddr, huHist, huFrame⟩, huB⟩ := ih t htS (by omega) (by omega)
      (by omega) (by omega) htD (by intro y hy; rw [ht35]; exact hfit _ (by simp [hy])) (H+M)
      (by
        intro d sign hd he
        rw [ht41, htV d sign hd he]
        apply Nat.add_le_add (hv d sign hd he)
        unfold SignedCycleTerm.contribution
        split
        · exact hx.weight_le
        · omega)
      hv₂
    simp only [List.length_cons, loopEval_succ]
    refine ⟨⟨by rw [huAddr, ht62, Nat.mul_succ]; omega, ?_, ?_⟩, ?_⟩
    · intro d sign hd he
      change loopEval accumulateTerm xs.length t (bucket (s 41) d sign) = _
      rw [← ht41, huHist d sign hd he, ht41, ht35, htV d sign hd he]
      change s (bucket (s 41) d sign)+x.contribution (s 35) d sign+termTotal xs (s 35) d sign =
        s (bucket (s 41) d sign)+(x.contribution (s 35) d sign+termTotal xs (s 35) d sign)
      omega
    · intro r hr hr'
      change loopEval accumulateTerm xs.length t r = _
      exact (huFrame r hr (by simpa only [ht41] using hr')).trans (htBound r hr hr')
    · intro j hj
      cases j with
      | zero => simpa only [loopEval_zero] using htB
      | succ j => rw [loopEval_succ]; exact huB _ (by omega)

theorem accumulateTerms_correct_bounded (B limit M : ℕ) (ts : List SignedCycleTerm) (s : Store)
    (hS : StoreValuesLe B s) (hsrc : 63 < s 62) (ha : 0 < s 35)
    (hsep : s 62 + 3*ts.length ≤ s 41) (hp : s 41+2*limit ≤ B)
    (hdata : TermData s (s 62) ts) (hlen : s 63 = ts.length)
    (hfit : ∀ x ∈ ts, TermFit B (s 35) limit M x)
    (H : ℕ) (hv : ∀ d sign, d < limit → sign ≤ 1 → s (bucket (s 41) d sign) ≤ H)
    (hbound : H+ts.length*M ≤ B) :
    let t := accumulateTerms.eval s
    (t 62 = s 62+3*ts.length ∧
      (∀ d sign, d < limit → sign ≤ 1 →
        t (bucket (s 41) d sign) = s (bucket (s 41) d sign)+termTotal ts (s 35) d sign) ∧
      (∀ r, TermRun r → r < s 41 ∨ s 41+2*limit ≤ r → t r = s r)) ∧
    ProgramBoundedIn B s accumulateTerms := by
  obtain ⟨h, hb⟩ := AccumulateTerms_private_accumulateTerms_loop B limit M ts s hS hsrc ha hsep hp hdata hfit H hv hbound
  simp only [accumulateTerms, eval_forN, Expr.eval, programBoundedIn_forN_iff, hlen]
  exact ⟨h, show 63 ≤ B by have := hS 62; omega, hb⟩

theorem accumulateTerms_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s accumulateTerms →
      accumulateTerms.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ accumulateTerms_scanFree

end ExplicitDivision.TheoremOne
