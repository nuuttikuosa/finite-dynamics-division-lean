module

public import Mathlib
public import ExplicitDivision.ExpandDescriptors
public import ExplicitDivision.CycleRowsSpec

/-! Successor table words, including the size header expected by OutputABI. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

def beginTableWords : Program :=
  .seq (.assign 52 (.reg 47))
    (.seq (.assign 47 (.add (.reg 47) (.const 1))) (.assign 48 (.const 0)))

def writeTableWords : Program :=
  .seq beginTableWords (.seq writeDescriptors (.assignInd (.reg 52) (.reg 48)))

def wordsOfDescriptors (cs : List (ℕ × ℕ)) : List ℕ :=
  (expandedLengths cs).sum :: (writeCycles (expandedLengths cs)).rows

abbrev TableWordsRun (r : ℕ) : Prop := DescriptorRun r ∧ r ≠ 52

theorem writeTableWords_scanFree : ScanFree writeTableWords :=
  ⟨⟨trivial, trivial, trivial⟩, writeDescriptors_scanFree, trivial⟩

theorem writeTableWords_correct_bounded (B : ℕ) (s : Store) (cs : List (ℕ × ℕ))
    (hstore : StoreValuesLe B s) (hbase : 63 < s 45)
    (hp : s 45+2*cs.length ≤ s 47) (hc : s 46 = cs.length)
    (hdata : DescriptorData s (s 45) cs) (hd : s 47+1+(expandedLengths cs).sum ≤ B) :
    let t := writeTableWords.eval s
    (t 47 = s 47+(wordsOfDescriptors cs).length ∧
      (∀ i (hi : i < (wordsOfDescriptors cs).length), t (s 47+i) = (wordsOfDescriptors cs)[i]) ∧
      (∀ r, TableWordsRun r → r < s 47 ∨ s 47+(wordsOfDescriptors cs).length ≤ r →
        t r = s r)) ∧ ProgramBoundedIn B s writeTableWords := by
  let t := beginTableWords.eval s
  let u := writeDescriptors.eval t
  let w := writeReg u (u 52) (u 48)
  let ds := expandedLengths cs
  have hB : 64 ≤ B := by omega
  have hp47 : 63 < s 47 := by omega
  have hT : t = writeReg (writeReg (writeReg s 52 (s 47)) 47 (s 47+1)) 48 0 := by
    simp [t, beginTableWords, eval_seq, eval_assign, Expr.eval, writeReg_diff]
  have htF (r : ℕ) (ha : r ≠ 47) (hb : r ≠ 48) (hc : r ≠ 52) : t r = s r := by
    simp [hT, writeReg_diff, ha, hb, hc]
  have ht47 : t 47 = s 47+1 := by simp [hT, writeReg_diff]
  have ht48 : t 48 = 0 := by simp [hT]
  have ht52 : t 52 = s 47 := by simp [hT, writeReg_diff]
  have ht45 : t 45 = s 45 := htF 45 (by decide) (by decide) (by decide)
  have ht46 : t 46 = s 46 := htF 46 (by decide) (by decide) (by decide)
  have hTb : ProgramBoundedIn B s beginTableWords := by
    simp only [beginTableWords, programBoundedIn_seq_iff, eval_assign, Expr.eval]
    exact ⟨⟨show 52 ≤ B by omega, show 47 ≤ B by omega⟩,
      ⟨show 47 ≤ B by omega, show 47 ≤ B by omega, show 1 ≤ B by omega,
        show writeReg s 52 (s 47) 47+1 ≤ B by simp [writeReg_diff]; omega⟩,
      ⟨show 48 ≤ B by omega, show 0 ≤ B by omega⟩⟩
  have hTs := program_eval_storeValuesLe s beginTableWords (by omega) hstore hTb
    (by exact ⟨trivial, trivial, trivial⟩)
  have hTd : DescriptorData t (t 45) cs := by
    intro i hi
    rw [ht45, htF _ (by omega) (by omega) (by omega)]
    exact hdata i hi
  obtain ⟨⟨_, hu⟩, hUb⟩ := writeDescriptors_correct_bounded B t cs hTs
    (by omega) (by omega) (ht46.trans hc) hTd (by omega) (by omega)
  change RowsAppended DescriptorRun t u (rowsFrom (t 48) ds) at hu
  have hu52 : u 52 = s 47 :=
    (hu.frame 52 (by decide) (Or.inl (by omega))).trans ht52
  have hu48 : u 48 = ds.sum := by rw [hu.state, ht48, rowsFrom_length, Nat.zero_add]
  have hu47 : u 47 = s 47+1+ds.sum := by rw [hu.address, ht47, rowsFrom_length]
  have hw : w = writeReg u (s 47) ds.sum := by rw [show w = writeReg u (u 52) (u 48) from rfl, hu52, hu48]
  have hn : (wordsOfDescriptors cs).length = ds.sum+1 := by
    simp [wordsOfDescriptors, writeCycles_length, ds]
  have hRows : rowsFrom (t 48) ds = (writeCycles ds).rows := by
    simp [ht48, rowsFrom_eq_writeCycles]
  have hUb' : ProgramBoundedIn B u (.assignInd (.reg 52) (.reg 48)) :=
    ⟨show 52 ≤ B by omega, show 48 ≤ B by omega, show u 52 ≤ B by omega⟩
  simp only [writeTableWords, eval_seq, eval_assignInd, Expr.eval]
  change (_ ∧ _ ∧ _) ∧ ProgramBoundedIn B s writeTableWords
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hTb, hUb, hUb'⟩⟩
  · change w 47 = _
    rw [show w 47 = u 47 by rw [hw, writeReg_diff _ _ _ _ (by omega : 47 ≠ s 47)],
      hu47, hn]
    omega
  · intro i hi
    change w (s 47+i) = (wordsOfDescriptors cs)[i]
    cases i with
    | zero => simp [hw, wordsOfDescriptors, ds]
    | succ i =>
      have hrow : i < (rowsFrom (t 48) ds).length := by rw [rowsFrom_length]; omega
      have he : s 47+(i+1) = t 47+i := by omega
      rw [hw, writeReg_diff _ _ _ _ (by omega : s 47+(i+1) ≠ s 47), he, hu.read i hrow]
      simp only [wordsOfDescriptors, List.getElem_cons_succ]
      simp only [hRows, ds]
  · intro r hr hr'
    have hne : r ≠ s 47 := by rcases hr' with h|h <;> omega
    change w r = s r
    rw [hw, writeReg_diff _ _ _ _ hne]
    have hout : r < t 47 ∨ t 47+(rowsFrom (t 48) ds).length ≤ r := by
      rw [rowsFrom_length]
      rcases hr' with h|h <;> omega
    exact (hu.frame r hr.1 hout).trans (htF r hr.1.1.1 hr.1.1.2.1 hr.2)

theorem writeTableWords_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s writeTableWords →
      writeTableWords.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ writeTableWords_scanFree

end ExplicitDivision.TheoremOne
