module

public import Mathlib
public import ExplicitDivision.CopyPredecessor
public import NPComplete.RAMToTM.Generic.Api.CountedLoop
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Search the ordered list of duplicated slots. Each has three words
containing its plane number and the two digits. A sentinel equal to the
slot count represents the root, where no predecessor is needed. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev CopySlot := ℕ × ℕ × ℕ

abbrev slotEligible (plane : ℕ) (x : CopySlot) : Prop :=
  x.1 ≠ plane ∧ 0 < x.2.1+x.2.2

def SlotData (s : Store) (p : ℕ) (xs : List CopySlot) : Prop :=
  ∀ i (hi : i < xs.length),
    (s (p+3*i), s (p+3*i+1), s (p+3*i+2)) = xs[i]

def slotAddr (j : ℕ) : Expr :=
  .add (.add (.reg 53) (.mul (.const 3) (.reg 56))) (.const j)

def slotRead (j : ℕ) : Expr := .regInd (slotAddr j)

def slotTest : Program :=
  .ifNZ (.eq (.reg 57) (.reg 54))
    (.ifNZ (.eq (slotRead 0) (.reg 55)) .skip
      (.ifNZ (.lt (.const 0) (.add (slotRead 1) (slotRead 2))) (.assign 57 (.reg 56)) .skip))
    .skip

def firstCopySlot : Program := .seq (.assign 57 (.reg 54)) (forCnt 56 54 slotTest)

theorem FirstCopySlot_private_slotTest_scanFree : ScanFree slotTest :=
  ⟨⟨trivial, trivial, trivial⟩, trivial⟩

theorem firstCopySlot_scanFree : ScanFree firstCopySlot :=
  ⟨trivial, ScanFree_forCnt FirstCopySlot_private_slotTest_scanFree⟩

def FirstCopySlot_private_FirstSlot (xs : List CopySlot) (plane i k : ℕ) : Prop :=
  (i = xs.length ∧ ∀ j (hj : j < xs.length), j < k → ¬slotEligible plane xs[j]) ∨
    ∃ hj : i < xs.length, i < k ∧ slotEligible plane xs[i] ∧
      ∀ j (hj' : j < xs.length), j < i → ¬slotEligible plane xs[j]

theorem FirstCopySlot_private_firstSlot_invariant (xs : List CopySlot) (plane i k : ℕ) (hk : k < xs.length)
    (h : FirstCopySlot_private_FirstSlot xs plane i k) :
    FirstCopySlot_private_FirstSlot xs plane (if i=xs.length ∧ slotEligible plane xs[k] then k else i) (k+1) := by
  rcases h with ⟨hi, h⟩ | ⟨hi, hik, hgood, h⟩
  · by_cases hg : slotEligible plane xs[k]
    · rw [ite_eq_left ⟨hi,hg⟩]
      exact Or.inr ⟨hk, by omega, hg, h⟩
    · rw [ite_eq_right (by simp [hg])]
      refine Or.inl ⟨hi, ?_⟩
      intro j hj hjk
      by_cases hj' : j = k
      · subst j; exact hg
      · exact h j hj (by omega)
  · rw [ite_eq_right (by omega)]
    exact Or.inr ⟨hi, by omega, hgood, h⟩

theorem firstCopySlot_correct_bounded (B S : ℕ) (s : Store) (xs : List CopySlot)
    (hS : StoreValuesLe B s) (hbase : 63 < s 53) (hlen : s 54 = xs.length)
    (hcap : s 53+3*xs.length ≤ B) (hdata : SlotData s (s 53) xs)
    (hx : ∀ x ∈ xs, x.2.1+x.2.2 ≤ S) (hSB : S ≤ B) :
    let t := firstCopySlot.eval s
    ((t 57 = xs.length ∧ ∀ j (hj : j < xs.length), ¬slotEligible (s 55) xs[j]) ∨
      ∃ hj : t 57 < xs.length, slotEligible (s 55) xs[t 57] ∧
        ∀ j (hj' : j < xs.length), j < t 57 → ¬slotEligible (s 55) xs[j]) ∧
    (∀ r, r ≠ 56 → r ≠ 57 → t r = s r) ∧ ProgramBoundedIn B s firstCopySlot := by
  let base := s 53
  let plane := s 55
  let k := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 56 → r ≠ 57 → t r = s r
  let P (j : ℕ) (t : Store) : Prop := FirstCopySlot_private_FirstSlot xs plane (t 57) j
  have hB : 64 ≤ B := by omega
  have hk : k < B := by omega
  have ht53 {t : Store} (ht : Q t) : t 53 = base := ht _ (by decide) (by decide)
  have ht54 {t : Store} (ht : Q t) : t 54 = k := (ht _ (by decide) (by decide)).trans hlen
  have ht55 {t : Store} (ht : Q t) : t 55 = plane := ht _ (by decide) (by decide)
  have hRead {t : Store} {i : ℕ} (hi : i < xs.length) (ht : Q t) (h56 : t 56 = i) :
      ((slotRead 0).eval t,(slotRead 1).eval t,(slotRead 2).eval t) = xs[i] := by
    have he (j : ℕ) : (slotRead j).eval t = s (base+3*i+j) := by
      simp only [slotRead, slotAddr, Expr.eval, ht53 ht, h56]
      exact ht _ (by omega) (by omega)
    simpa only [he, Nat.add_zero] using hdata i hi
  have hstep : CntStep 56 54 slotTest k B Q P := by
    refine ⟨by decide, by omega, hk, by omega, FirstCopySlot_private_slotTest_scanFree, ?_, ?_, fun _ => ht54, ?_, ?_⟩
    · intro t n h r hr he
      rw [writeReg_diff _ _ _ _ hr, h _ hr he]
    · intro j t n h
      change FirstCopySlot_private_FirstSlot xs plane ((writeReg t 56 n) 57) j
      rw [writeReg_diff _ _ _ _ (by decide : (57 : ℕ) ≠ 56)]
      exact h
    · intro j hj t ht56 hq hp _
      have h := hRead hj hq ht56
      have h₀ : (slotRead 0).eval t = xs[j].1 := congrArg Prod.fst h
      have h₁ : (slotRead 1).eval t = xs[j].2.1 := congrArg (Prod.fst ∘ Prod.snd) h
      have h₂ : (slotRead 2).eval t = xs[j].2.2 := congrArg (Prod.snd ∘ Prod.snd) h
      have he : slotTest.eval t =
          if t 57 = k ∧ slotEligible plane xs[j] then writeReg t 57 j else t := by
        by_cases h57 : t 57 = k <;> by_cases he : xs[j].1 = plane <;>
          by_cases hgt : 0 < xs[j].2.1+xs[j].2.2 <;>
          simp [slotTest, Expr.eval, eval_assign, h₀, h₁, h₂, ht54 hq, ht55 hq,
            ht56, h57, he, hgt, slotEligible]
      have hF (r : ℕ) (hr : r ≠ 57) : slotTest.eval t r = t r := by
        rw [he]
        split
        · exact writeReg_diff _ _ _ _ hr
        · rfl
      refine ⟨fun r hr h' => (hF r h').trans (hq _ hr h'),
        (hF _ (by decide)).trans ht56, ?_⟩
      have h57 : slotTest.eval t 57 =
          if t 57 = k ∧ slotEligible plane xs[j] then j else t 57 := by
        rw [he]
        split
        · exact writeReg_same _ _ _
        · rfl
      change FirstCopySlot_private_FirstSlot xs plane (slotTest.eval t 57) (j+1)
      rw [h57]
      exact FirstCopySlot_private_firstSlot_invariant xs plane (t 57) j hj hp
    · intro j hj t ht56 hq _ _
      have h := hRead hj hq ht56
      have h₁ : (slotRead 1).eval t = xs[j].2.1 := congrArg (Prod.fst ∘ Prod.snd) h
      have h₂ : (slotRead 2).eval t = xs[j].2.2 := congrArg (Prod.snd ∘ Prod.snd) h
      have hw : (slotRead 1).eval t+(slotRead 2).eval t ≤ B := by
        rw [h₁,h₂]
        exact (hx _ (List.getElem_mem hj)).trans hSB
      have hb (i : ℕ) (hi : i ≤ 2) : ExprBoundedIn B t (slotRead i) := by
        have hAddr : t 53+3*t 56+i ≤ B := by
          rw [ht53 hq, ht56]
          change base+3*j+i ≤ B
          change base+3*xs.length ≤ B at hcap
          omega
        exact ⟨⟨⟨show 53 ≤ B by omega, ⟨show 3 ≤ B by omega, show 56 ≤ B by omega,
          show 3*t 56 ≤ B by omega⟩, show t 53+3*t 56 ≤ B by omega⟩,
          show i ≤ B by omega, hAddr⟩, hAddr⟩
      exact ⟨⟨show 57 ≤ B by omega, show 54 ≤ B by omega⟩,
        ⟨⟨hb 0 (by decide), show 55 ≤ B by omega⟩, trivial,
          ⟨⟨show 0 ≤ B by omega, ⟨hb 1 (by decide), hb 2 (by decide), hw⟩⟩,
            ⟨show 57 ≤ B by omega, show 56 ≤ B by omega⟩, trivial⟩⟩,
        trivial⟩
  let t := writeReg s 57 k
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (by omega)
  have htQ : Q t := fun _ _ he => writeReg_diff _ _ _ _ he
  have htP : P 0 t := Or.inl ⟨writeReg_same _ _ _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hv := forCnt_eval hstep t htQ htP htS
  have hV := forCnt_bounded hstep t htQ htP htS
  simp only [firstCopySlot, eval_seq, eval_assign, Expr.eval, hlen, programBoundedIn_seq_iff]
  refine ⟨?_, hv.1, ⟨show 57 ≤ B by omega, show 54 ≤ B by omega⟩, hV⟩
  rcases hv.2.1 with h|h
  · exact Or.inl ⟨h.1, fun j hj => h.2 j hj hj⟩
  · exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2⟩

end ExplicitDivision.TheoremOne
