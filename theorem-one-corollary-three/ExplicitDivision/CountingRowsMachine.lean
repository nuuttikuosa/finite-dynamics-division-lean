module

public import Mathlib
public import ExplicitDivision.CountingFieldMachine

/-! Decode the fixed-width witness into a table of bounded counters. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

def multiplicityBase (s : Store) : ℕ := s 22 + s 7*s 7

def multiplicityAddr : Expr :=
  .add (.add (.reg 22) (.mul (.reg 7) (.reg 7))) (.reg 11)

def readRow : Program := .seq loadField (.assignInd multiplicityAddr (.reg 13))

def readHistogram : Program := forCnt 11 7 readRow

theorem readHistogram_scanFree : ScanFree readHistogram :=
  ScanFree_forCnt ⟨loadField_scanFree,trivial⟩

theorem fieldPrefix_congr {s t : Store} {N i : ℕ}
    (hb : t 5 = s 5)
    (h : ∀ j < N, t (s 5+N*i+(N-1-j)) = s (s 5+N*i+(N-1-j))) :
    ∀ k ≤ N, fieldPrefix t N i k = fieldPrefix s N i k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [fieldPrefix,fieldBit,hb,h k (by omega),ih (by omega)]

theorem fieldIndex_lt {N i j : ℕ} (hi : i < N) (hj : j < N) :
    N*i+j < N*N := by
  have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at hh
  omega

theorem readHistogram_correct_bounded (s : Store) (B N : ℕ)
    (hN : s 7 = N) (hbase : 23 < s 5) (hsep : s 5 < s 22)
    (hcap : multiplicityBase s + N ≤ B)
    (hnum : 2*(N+1)+1 ≤ B) (hV : StoreValuesLe B s) :
    let t := readHistogram.eval s
    (∀ i < N, t (multiplicityBase s+i) = min (N+1) (fieldPrefix s N i N)) ∧
    (∀ r, r ≠ 11 → r ≠ 12 → r ≠ 13 →
      (r < multiplicityBase s ∨ multiplicityBase s+N ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s readHistogram := by
  let base := multiplicityBase s
  have hbaseEq : base = s 22+N*N := by simp [base,multiplicityBase,hN]
  let safe (r : ℕ) := r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ (r < base ∨ base+N ≤ r)
  let Q : Store → Prop := fun t => ∀ r, safe r → t r = s r
  let P : ℕ → Store → Prop := fun i t =>
    ∀ k < i, t (base+k) = min (N+1) (fieldPrefix s N k N)
  have hlo : 23 < base := by omega
  have hB : 23 ≤ B := by omega
  have hsafe (r : ℕ) (h : r < 11 ∨ 13 < r) (hr : r < base) : safe r := by
    refine ⟨by omega,by omega,by omega,Or.inl hr⟩
  have one (i : ℕ) (hi : i < N) (t : Store) (hi' : t 11 = i) (hq : Q t)
      (hp : P i t) (hVt : StoreValuesLe B t) :
      let u := readRow.eval t
      Q u ∧ u 11 = i ∧ P (i+1) u ∧ ProgramBoundedIn B t readRow := by
    have ht5 : t 5 = s 5 := hq 5 (hsafe _ (by decide) (by omega))
    have ht7 : t 7 = N := (hq 7 (hsafe _ (by decide) (by omega))).trans hN
    have ht22 : t 22 = s 22 := hq 22 (hsafe _ (by decide) (by omega))
    have hiN : N*i+N ≤ N*N := by
      have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hi)
      rwa [Nat.mul_succ] at hh
    have hf := loadField_correct_bounded t B N i ht7 hi'
      (by rw [ht5]; omega) (by rw [ht5]; omega) (by omega) hnum hVt
    let u := loadField.eval t
    have hu7 : u 7 = N := (hf.2.1 7 (by decide) (by decide)).trans ht7
    have hu11 : u 11 = i := (hf.2.1 11 (by decide) (by decide)).trans hi'
    have hu22 : u 22 = s 22 := (hf.2.1 22 (by decide) (by decide)).trans ht22
    have hu13 : u 13 = min (N+1) (fieldPrefix s N i N) := by
      change loadField.eval t 13 = _
      rw [hf.1]
      congr 1
      refine fieldPrefix_congr ht5 (i := i) ?_ N le_rfl
      intro j hj
      apply hq
      apply hsafe _ (Or.inr (by omega))
      have hh := fieldIndex_lt hi (show N-1-j < N by omega)
      omega
    have haddr : multiplicityAddr.eval u = base+i := by
      simp [multiplicityAddr,Expr.eval,hu7,hu11,hu22,hbaseEq]
    have hout : readRow.eval t = writeReg u (base+i) (u 13) := by
      simp only [readRow,eval_seq,eval_assignInd,haddr,Expr.eval,u]
    refine ⟨?_,?_,?_,⟨hf.2.2,?_⟩⟩
    · intro r hr
      have hne : r ≠ base+i := by rcases hr with ⟨_,_,_,hr⟩; omega
      rw [hout,writeReg_diff _ _ _ _ hne]
      exact (hf.2.1 r hr.2.1 hr.2.2.1).trans (hq _ hr)
    · rw [hout,writeReg_diff _ _ _ _ (by omega : 11 ≠ base+i),hu11]
    · intro k hk
      rw [hout]
      by_cases he : k = i
      · subst k
        rw [writeReg_same,hu13]
      · rw [writeReg_diff _ _ _ _ (by omega : base+k ≠ base+i)]
        exact (hf.2.1 (base+k) (by omega) (by omega)).trans (hp k (by omega))
    · change ProgramBoundedIn B u (.assignInd multiplicityAddr (.reg 13))
      have hA : ExprBoundedIn B u multiplicityAddr := by
        unfold multiplicityAddr
        simp only [ExprBoundedIn,Expr.eval,hu7,hu11,hu22]
        exact ⟨⟨by omega,⟨by omega,by omega,by omega⟩,by omega⟩,by omega,by omega⟩
      exact ⟨hA,show 13 ≤ B by omega,by rw [haddr]; omega⟩
  have cs : CntStep 11 7 readRow N B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,⟨loadField_scanFree,trivial⟩,
      ?_,?_,?_,?_,?_⟩
    · intro t v ht r hr
      rw [writeReg_diff _ _ _ _ hr.1,ht r hr]
    · intro i t v ht k hk
      rw [writeReg_diff _ _ _ _ (by omega)]
      exact ht k hk
    · intro t ht
      exact (ht 7 (hsafe _ (by decide) (by omega))).trans hN
    · intro i hi t hti ht hp hVt
      obtain ⟨h1,h2,h3,_⟩ := one i hi t hti ht hp hVt
      exact ⟨h1,h2,h3⟩
    · intro i hi t hti ht hp hVt
      exact (one i hi t hti ht hp hVt).2.2.2
  have hq : Q s := fun _ _ => rfl
  have hp : P 0 s := fun _ h => (Nat.not_lt_zero _ h).elim
  have hrun := forCnt_eval cs s hq hp hV
  exact ⟨hrun.2.1,fun r h11 h12 h13 hr => hrun.1 r ⟨h11,h12,h13,hr⟩,
    forCnt_bounded cs s hq hp hV⟩

end ExplicitDivision.Counting


