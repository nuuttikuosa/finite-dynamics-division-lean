module

public import Mathlib
public import ExplicitDivision.ExpandTableWords

/-! Expand both cycle sums in order and prepare the input of OutputABI. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section33

def writePairMiddle : Program := .seq (.assign 45 (.reg 53)) (.assign 46 (.reg 54))

def writeTablePairWords : Program :=
  .seq (.assign 30 (.reg 47))
    (.seq writeTableWords (.seq writePairMiddle
      (.seq writeTableWords (.assign 31 (.sub (.reg 47) (.reg 30))))))

theorem writeTablePairWords_scanFree : ScanFree writeTablePairWords :=
  ⟨trivial, writeTableWords_scanFree, ⟨trivial, trivial⟩, writeTableWords_scanFree, trivial⟩

theorem writeTablePairWords_correct_bounded (B : ℕ) (s : Store)
    (as bs : List (ℕ × ℕ)) (hs : StoreValuesLe B s)
    (ha : 63 < s 45) (hb : 63 < s 53)
    (ha' : s 45+2*as.length ≤ s 47) (hb' : s 53+2*bs.length ≤ s 47)
    (hca : s 46 = as.length) (hcb : s 54 = bs.length)
    (hda : DescriptorData s (s 45) as) (hdb : DescriptorData s (s 53) bs)
    (hcap : s 47+((wordsOfDescriptors as) ++ (wordsOfDescriptors bs)).length ≤ B) :
    let t := writeTablePairWords.eval s
    let xs := wordsOfDescriptors as ++ wordsOfDescriptors bs
    (t 30 = s 47 ∧ t 31 = xs.length ∧
      (∀ i (hi : i < xs.length), t (t 30+i) = xs[i]) ∧
      (∀ r ∈ [26, 27, 34], t r = s r)) ∧
        ProgramBoundedIn B s writeTablePairWords := by
  let t := writeReg s 30 (s 47)
  let u := writeTableWords.eval t
  let v := writePairMiddle.eval u
  let w := writeTableWords.eval v
  let z := writeReg w 31 (w 47-w 30)
  let xs := wordsOfDescriptors as
  let ys := wordsOfDescriptors bs
  have hB : 64 ≤ B := by omega
  have ht (r : ℕ) (h : r ≠ 30) : t r = s r := writeReg_diff _ _ _ _ h
  have ht47 : t 47 = s 47 := ht _ (by decide)
  have ht30 : t 30 = s 47 := writeReg_same _ _ _
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hs _ (hs 47)
  have htBounds : ProgramBoundedIn B s (.assign 30 (.reg 47)) :=
    ⟨show 30 ≤ B by omega, show 47 ≤ B by omega⟩
  have hx : xs.length = 1+(expandedLengths as).sum := by
    simp [xs, wordsOfDescriptors, writeCycles_length, Nat.add_comm]
  have hy : ys.length = 1+(expandedLengths bs).sum := by
    simp [ys, wordsOfDescriptors, writeCycles_length, Nat.add_comm]
  change s 47+(xs++ys).length ≤ B at hcap
  simp only [List.length_append] at hcap
  obtain ⟨⟨huAddr, huRead, huFrame⟩, huBounds⟩ :=
    writeTableWords_correct_bounded B t as htS
      (by rw [ht _ (by decide)]; exact ha)
      (by rw [ht _ (by decide), ht47]; exact ha')
      (by rw [ht _ (by decide)]; exact hca)
      (by intro i hi; rw [ht 45 (by decide), ht _ (by omega)]; exact hda i hi)
      (by rw [ht47]; omega)
  change u 47 = t 47 + xs.length at huAddr
  have hu47 : u 47 = s 47+xs.length := by simpa only [ht47] using huAddr
  have hu30 : u 30 = s 47 := (huFrame 30 (by decide) (Or.inl (by omega))).trans ht30
  have hu53 : u 53 = s 53 := (huFrame 53 (by decide) (Or.inl (by omega))).trans (ht _ (by decide))
  have hu54 : u 54 = s 54 := (huFrame 54 (by decide) (Or.inl (by omega))).trans (ht _ (by decide))
  have huS := program_eval_storeValuesLe t writeTableWords (by omega) htS huBounds writeTableWords_scanFree
  have hV : v = writeReg (writeReg u 45 (u 53)) 46 (u 54) := by
    simp [v, writePairMiddle, eval_seq, eval_assign, Expr.eval, writeReg_diff]
  have hv (r : ℕ) (h45 : r ≠ 45) (h46 : r ≠ 46) : v r = u r := by
    simp [hV, writeReg_diff, h45, h46]
  have hv45 : v 45 = s 53 := by simp [hV, writeReg_diff, hu53]
  have hv46 : v 46 = s 54 := by simp [hV, hu54]
  have hv47 : v 47 = s 47+xs.length := (hv _ (by decide) (by decide)).trans hu47
  have hvBounds : ProgramBoundedIn B u writePairMiddle :=
    ⟨⟨show 45 ≤ B by omega, show 53 ≤ B by omega⟩,
      show 46 ≤ B by omega, show 54 ≤ B by omega⟩
  have hvS := program_eval_storeValuesLe u writePairMiddle (by omega) huS hvBounds ⟨trivial,trivial⟩
  have hvData : DescriptorData v (v 45) bs := by
    intro i hi
    have haddr : s 53+i < t 47 := by rw [descriptorWords_length] at hi; omega
    rw [hv45, hv _ (by omega) (by omega)]
    change writeTableWords.eval t (s 53+i) = _
    rw [huFrame _ ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
      (Or.inl haddr), ht _ (by omega)]
    exact hdb i hi
  obtain ⟨⟨hwAddr, hwRead, hwFrame⟩, hwBounds⟩ :=
    writeTableWords_correct_bounded B v bs hvS
      (by omega) (by omega) (hv46.trans hcb) hvData (by omega)
  change w 47 = v 47 + ys.length at hwAddr
  have hw47 : w 47 = s 47+xs.length+ys.length := by rwa [hv47] at hwAddr
  have hw30 : w 30 = s 47 :=
    (hwFrame 30 (by decide) (Or.inl (by omega))).trans
      ((hv 30 (by decide) (by decide)).trans hu30)
  have hzBound : ProgramBoundedIn B w (.assign 31 (.sub (.reg 47) (.reg 30))) :=
    ⟨show 31 ≤ B by omega, show 47 ≤ B by omega, show 30 ≤ B by omega, show w 47 ≤ B by omega⟩
  simp only [writeTablePairWords, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  change (z 30 = s 47 ∧ z 31 = (xs++ys).length ∧ _ ∧ _) ∧
    (ProgramBoundedIn B s (.assign 30 (.reg 47)) ∧ ProgramBoundedIn B t writeTableWords ∧
      ProgramBoundedIn B u writePairMiddle ∧ ProgramBoundedIn B v writeTableWords ∧
      ProgramBoundedIn B w (.assign 31 (.sub (.reg 47) (.reg 30))))
  have hz30 : z 30 = s 47 := (writeReg_diff _ _ _ _ (by decide)).trans hw30
  refine ⟨⟨hz30, ?_, ?_, ?_⟩, htBounds, huBounds, hvBounds, hwBounds, hzBound⟩
  · simp [z, hw47, hw30]; omega
  · intro i hi
    change i < (xs++ys).length at hi
    change z (z 30+i) = (xs++ys)[i]
    rw [hz30, show z (s 47+i) = w (s 47+i) from writeReg_diff _ _ _ _ (by omega)]
    by_cases h : i < xs.length
    · rw [List.getElem_append_left h]
      change writeTableWords.eval v (s 47+i) = _
      rw [hwFrame _ ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
        (Or.inl (by omega)), hv _ (by omega) (by omega), ← ht47]
      exact huRead _ h
    · rw [List.getElem_append_right (by omega)]
      have hi' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
      have h' := hwRead (i-xs.length) hi'
      simp only [show v 47+(i-xs.length) = s 47+i by omega] at h'
      exact h'
  · intro r hr
    change z r = s r
    have h : TableWordsRun r := by simp at hr; rcases hr with h|h|h <;> subst r <;> decide
    have hlt : r < s 47 := by simp at hr; omega
    have hn (a : ℕ) (ha : a ∉ ([26, 27, 34] : List ℕ)) : r ≠ a := fun e => ha (e ▸ hr)
    change writeReg w 31 (w 47-w 30) r = s r
    rw [writeReg_diff _ _ _ _ (hn _ (by decide))]
    change writeTableWords.eval v r = s r
    rw [hwFrame _ h (Or.inl (by omega)), hv _ (hn _ (by decide)) (hn _ (by decide))]
    change writeTableWords.eval t r = s r
    rw [huFrame _ h (Or.inl (by omega)), ht _ (hn _ (by decide))]

def expandAndPublish : Program := .seq writeTablePairWords finishReductionOutput

theorem expandAndPublish_scanFree : ScanFree expandAndPublish :=
  ⟨writeTablePairWords_scanFree, finishReductionOutput_scanFree⟩

theorem expandAndPublish_correct_bounded (B : ℕ) (s : Store)
    (as bs : List (ℕ × ℕ)) (p : Instance)
    (hs : StoreValuesLe B s)
    (ha : 63 < s 45) (hb : 63 < s 53)
    (ha' : s 45+2*as.length ≤ s 47) (hb' : s 53+2*bs.length ≤ s 47)
    (hca : s 46 = as.length) (hcb : s 54 = bs.length)
    (hda : DescriptorData s (s 45) as) (hdb : DescriptorData s (s 53) bs)
    (hA : p.A = writeCycles (expandedLengths as))
    (hB : p.B = writeCycles (expandedLengths bs))
    (hsep : s 47+(tableWords p).length ≤ s 26)
    (hwidth : ∀ n ∈ tableWords p, n.size ≤ s 34)
    (hscratch : s 26+s 34 ≤ s 27)
    (hpublish : outputBase+p.encode.length ≤ s 27)
    (hcap : s 27+p.encode.length+1 ≤ B) :
    let t := expandAndPublish.eval s
    t 0 = outputBase ∧ t 1 = p.encode.length ∧ BitsFrom t outputBase p.encode ∧
      ProgramBoundedIn B s expandAndPublish := by
  have hw : wordsOfDescriptors as ++ wordsOfDescriptors bs = tableWords p := by
    unfold tableWords wordsOfDescriptors
    rw [hA, hB]
    simp [SuccessorTable.size, writeCycles_length]
  obtain ⟨⟨ht30, ht31, hread, hframe⟩, htb⟩ :=
    writeTablePairWords_correct_bounded B s as bs hs ha hb ha' hb' hca hcb hda hdb
      (by rw [hw]; omega)
  let t := writeTablePairWords.eval s
  change t 30 = s 47 at ht30
  change t 31 = (wordsOfDescriptors as ++ wordsOfDescriptors bs).length at ht31
  rw [hw] at ht31
  have htS : StoreValuesLe B t :=
    program_eval_storeValuesLe s writeTablePairWords (by omega) hs htb writeTablePairWords_scanFree
  have hf (r : ℕ) (h : r ∈ ([26, 27, 34] : List ℕ)) : t r = s r := hframe r h
  have hfinish := finishReductionOutput_correct_bounded B t p htS (by omega)
    (by rw [ht30, hf 26 (by decide)]; exact hsep) ht31
    (by intro n hn; rw [hf 34 (by decide)]; exact hwidth n hn)
    (by rw [hf 26 (by decide), hf 34 (by decide), hf 27 (by decide)]; exact hscratch)
    (by rw [hf 27 (by decide)]; exact hpublish) (by rw [hf 27 (by decide)]; exact hcap)
    (by simpa only [hw] using hread)
  simp only [expandAndPublish, eval_seq, programBoundedIn_seq_iff]
  exact ⟨hfinish.1, hfinish.2.1, hfinish.2.2.1, htb, hfinish.2.2.2⟩

theorem expandAndPublish_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s expandAndPublish →
      expandAndPublish.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ expandAndPublish_scanFree

end ExplicitDivision.TheoremOne
