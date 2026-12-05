module

public import Mathlib
public import ExplicitDivision.FinishHistogram

/-! Zero the complete, dynamically allocated histogram before accumulation,
so a recycled arena can be used without assumptions on its contents. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def zeroBucketPair : Program :=
  .seq (.assignInd (histCell 41 0) (.const 0)) (.assignInd (histCell 41 1) (.const 0))

def clearHistogram : Program := forCnt 56 54 zeroBucketPair

theorem clearHistogram_scanFree : ScanFree clearHistogram := ScanFree_forCnt ⟨trivial,trivial⟩

theorem clearHistogram_correct_bounded (B : ℕ) (s : Store)
    (hs : StoreValuesLe B s) (hbase : 63 < s 41) (hbound : s 41+2*s 54 ≤ B) :
    let t := clearHistogram.eval s
    (∀ d e, d < s 54 → e ≤ 1 → t (bucket (s 41) d e) = 0) ∧
      (∀ r, r ≠ 56 → r < s 41 ∨ s 41+2*s 54 ≤ r → t r = s r) ∧
        ProgramBoundedIn B s clearHistogram := by
  let base := s 41
  let n := s 54
  let Q (t : Store) : Prop := ∀ r, r ≠ 56 → r < base ∨ base+2*n ≤ r → t r = s r
  let P (k : ℕ) (t : Store) : Prop := ∀ d e, d < k → e ≤ 1 → t (bucket base d e) = 0
  have hB : 64 ≤ B := by omega
  have h41 {t : Store} (ht : Q t) : t 41 = base := ht 41 (by decide) (Or.inl (by omega))
  have h54 {t : Store} (ht : Q t) : t 54 = n := ht 54 (by decide) (Or.inl (by omega))
  have hfun (t : Store) (ht : Q t) (k : ℕ) (hi : t 56 = k) :
      zeroBucketPair.eval t = writeReg (writeReg t (bucket base k 0) 0) (bucket base k 1) 0 := by
    have ha : 63 < bucket base k 0 := by unfold bucket; omega
    simp only [zeroBucketPair, eval_seq, eval_assignInd, histCell, Expr.eval]
    rw [h41 ht, hi]
    change writeReg (writeReg t (bucket base k 0) 0)
      (bucket ((writeReg t (bucket base k 0) 0) 41) ((writeReg t (bucket base k 0) 0) 56) 1) 0 = _
    rw [writeReg_diff _ _ _ _ (by omega : 41 ≠ bucket base k 0),
      writeReg_diff _ _ _ _ (by omega : 56 ≠ bucket base k 0), h41 ht, hi]
  have hstep : CntStep 56 54 zeroBucketPair n B Q P := by
    refine ⟨by decide, by omega, by omega, by omega, ⟨trivial,trivial⟩, ?_, ?_,
      fun _ h => h54 h, ?_, ?_⟩
    · intro t v ht r hr hloc
      rw [writeReg_diff _ _ _ _ hr, ht _ hr hloc]
    · intro k t v ht d e hd he
      rw [writeReg_diff _ _ _ _ (by unfold bucket; omega : bucket base d e ≠ 56)]
      exact ht _ _ hd he
    · intro k hk t hi ht hp _
      rw [hfun t ht k hi]
      have hloc (e : ℕ) (he : e ≤ 1) : base ≤ bucket base k e ∧ bucket base k e < base+2*n := by
        unfold bucket
        omega
      have hn (r : ℕ) (he : r < base ∨ base+2*n ≤ r) (e : ℕ) (he' : e ≤ 1) :
          r ≠ bucket base k e := by have := hloc e he'; rcases he with h|h <;> omega
      have hpres (r : ℕ) (he : r < base ∨ base+2*n ≤ r) :
          writeReg (writeReg t (bucket base k 0) 0) (bucket base k 1) 0 r = t r := by
        rw [writeReg_diff _ _ _ _ (hn _ he 1 (by decide)), writeReg_diff _ _ _ _ (hn _ he 0 (by decide))]
      refine ⟨fun r hr he => (hpres r he).trans (ht _ hr he),
        (hpres 56 (Or.inl (by omega))).trans hi, ?_⟩
      intro d e hd he
      by_cases h : d = k
      · subst d
        have he' : e = 0 ∨ e = 1 := by omega
        rcases he' with he'|he'
        · subst e
          rw [writeReg_diff _ _ _ _ (by unfold bucket; omega : bucket base k 0 ≠ bucket base k 1),
            writeReg_same]
        · subst e
          rw [writeReg_same]
      · have hd' : d < k := by omega
        rw [writeReg_diff _ _ _ _ (by unfold bucket; omega : bucket base d e ≠ bucket base k 1),
          writeReg_diff _ _ _ _ (by unfold bucket; omega : bucket base d e ≠ bucket base k 0)]
        exact hp _ _ hd' he
    · intro k hk t hi ht _ _
      let a := bucket base k 0
      let u := writeReg t a 0
      have ha : 63 < a := by unfold a bucket; omega
      have hu41 : u 41 = base := (writeReg_diff _ _ _ _ (by omega)).trans (h41 ht)
      have hu56 : u 56 = k := (writeReg_diff _ _ _ _ (by omega)).trans hi
      have hu : (Program.assignInd (histCell 41 0) (.const 0)).eval t = u := by
        simp only [eval_assignInd, Expr.eval, histCell, h41 ht, hi]
        rfl
      have hBnd (p : Store) (h41' : p 41 = base) (h56' : p 56 = k) (e : ℕ) (he : e ≤ 1) :
          ProgramBoundedIn B p (.assignInd (histCell 41 e) (.const 0)) := by
        have hc : p 41+2*p 56+e ≤ B := by omega
        exact ⟨⟨⟨show 41 ≤ B by omega, ⟨show 2 ≤ B by omega, show 56 ≤ B by omega,
          show 2*p 56 ≤ B by omega⟩, show p 41+2*p 56 ≤ B by omega⟩,
          show e ≤ B by omega, hc⟩, Nat.zero_le _, hc⟩
      simp only [zeroBucketPair, programBoundedIn_seq_iff, hu]
      exact ⟨hBnd t (h41 ht) hi 0 (by decide), hBnd u hu41 hu56 1 (by decide)⟩
  have ht := forCnt_eval hstep s (fun _ _ _ => rfl) (by intro d e h; omega) hs
  exact ⟨ht.2.1, ht.1, forCnt_bounded hstep s (fun _ _ _ => rfl) (by intro d e h; omega) hs⟩

end ExplicitDivision.TheoremOne
