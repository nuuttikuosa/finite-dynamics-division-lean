module

public import Mathlib
public import ExplicitDivision.HistogramSpec
public import ExplicitDivision.ExpandDescriptors

/-! Export histogram totals as a length and multiplicity list. Histogram
starts in register 41. Target descriptors start at register 53 and their
count is in register 54, as required by the table-pair writer. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section33

def histCell (base : ℕ) (e : ℕ) : Expr :=
  .add (.add (.reg base) (.mul (.const 2) (.reg 56))) (.const e)

def histogramDiff : Expr :=
  .sub (.regInd (histCell 41 0)) (.regInd (histCell 41 1))

def writeMultiplicity : Program :=
  .seq (.assignInd (histCell 53 0) (.reg 56)) (.assignInd (histCell 53 1) histogramDiff)

def finishHistogram : Program := forCnt 56 54 writeMultiplicity

theorem finishHistogram_scanFree : ScanFree finishHistogram := ScanFree_forCnt ⟨trivial,trivial⟩

def histogramDescriptors (counts : ℕ → ℕ) (limit : ℕ) : List (ℕ × ℕ) :=
  (List.range limit).map fun d => (d, counts d)

theorem expandedLengths_histogramDescriptors (counts : ℕ → ℕ) (limit : ℕ) :
    expandedLengths (histogramDescriptors counts limit) = collectCycles counts limit := by
  simp [expandedLengths, histogramDescriptors, collectCycles, List.flatMap_map]

theorem FinishHistogram_private_descriptorWordPair (xs : List (ℕ × ℕ)) (d : ℕ) (hd : d < xs.length) :
    (descriptorWords xs)[2*d]'(by rw [descriptorWords_length]; omega) = xs[d].1 ∧
      (descriptorWords xs)[2*d+1]'(by rw [descriptorWords_length]; omega) = xs[d].2 := by
  induction xs generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero => simp [descriptorWords]
    | succ d =>
      have h := ih d (by simp only [List.length_cons] at hd; omega)
      simp only [descriptorWords, List.flatMap_cons, List.getElem_cons_succ] at *
      constructor
      · rw [List.getElem_append_right (by simp)]
        simpa [Nat.mul_succ] using h.1
      · rw [List.getElem_append_right (by simp; omega)]
        simpa [Nat.mul_succ] using h.2

theorem FinishHistogram_private_histCell_bounded (B : ℕ) (s : Store) (r e : ℕ) (h : r ≤ B)
    (hB : 56 ≤ B) (ha : bucket (s r) (s 56) e ≤ B) : ExprBoundedIn B s (histCell r e) := by
  unfold bucket at ha
  exact ⟨⟨h, ⟨show 2 ≤ B by omega, hB, show 2*s 56 ≤ B by omega⟩,
    show s r+2*s 56 ≤ B by omega⟩, show e ≤ B by omega, ha⟩

theorem finishHistogram_correct_bounded (B : ℕ) (s : Store) (limit : ℕ) (counts : ℕ → ℕ)
    (hs : StoreValuesLe B s) (hbase : 63 < s 41) (hsep : s 41+2*limit ≤ s 53)
    (hbound : s 53+2*limit ≤ B) (hc : s 54 = limit)
    (hcounts : ∀ d, d < limit →
      counts d = s (bucket (s 41) d 0) - s (bucket (s 41) d 1)) :
    let t := finishHistogram.eval s
    (t 53 = s 53 ∧ t 54 = limit ∧
      DescriptorData t (s 53) (histogramDescriptors counts limit) ∧
      (∀ r, r ≠ 56 → r < s 53 ∨ s 53+2*limit ≤ r → t r = s r)) ∧
    ProgramBoundedIn B s finishHistogram := by
  let base := s 53
  let src := s 41
  let Q (t : Store) : Prop :=
    ∀ r, r ≠ 56 → r < base ∨ base+2*limit ≤ r → t r = s r
  let P (k : ℕ) (t : Store) : Prop :=
    ∀ d, d < k → t (bucket base d 0) = d ∧ t (bucket base d 1) = counts d
  have hB : 64 ≤ B := by omega
  have hq53 {t : Store} (h : Q t) : t 53 = base := h 53 (by decide) (Or.inl (by omega))
  have hq54 {t : Store} (h : Q t) : t 54 = limit :=
    (h 54 (by decide) (Or.inl (by omega))).trans hc
  have hq41 {t : Store} (h : Q t) : t 41 = src := h 41 (by decide) (Or.inl (by omega))
  have hstep : CntStep 56 54 writeMultiplicity limit B Q P := by
    refine ⟨by decide, by omega, by omega, by omega, ⟨trivial,trivial⟩, ?_, ?_,
      fun _ h => hq54 h, ?_, ?_⟩
    · intro t n h r hr h'
      rw [writeReg_diff _ _ _ _ hr, h r hr h']
    · intro k t n h d hd
      have h₀ : bucket base d 0 ≠ 56 := by unfold bucket; omega
      have h₁ : bucket base d 1 ≠ 56 := by unfold bucket; omega
      rw [writeReg_diff _ _ _ _ h₀, writeReg_diff _ _ _ _ h₁]
      exact h d hd
    · intro d hd t ht56 hq hp _
      let a := bucket base d 0
      let b := bucket base d 1
      let c := bucket src d 0
      let e := bucket src d 1
      have h₀ : 63 < a ∧ a < base+2*limit := by unfold a bucket; omega
      have h₁ : 63 < b ∧ b < base+2*limit := by unfold b bucket; omega
      have h₂ : c < base ∧ 63 < c := by unfold c bucket; omega
      have h₃ : e < base ∧ 63 < e := by unfold e bucket; omega
      have ha : base ≤ a := by unfold a bucket; omega
      have hb : base ≤ b := by unfold b bucket; omega
      have he : a ≠ b := by unfold a b bucket; omega
      let u := writeReg t a d
      have hv : writeMultiplicity.eval t = writeReg u b (counts d) := by
        have hu (r : ℕ) (hr : r ≠ a) : u r = t r := writeReg_diff _ _ _ _ hr
        have hx := hcounts d hd
        change counts d = s c-s e at hx
        have hu41 : u 41 = src := (hu _ (by omega)).trans (hq41 hq)
        have hu53 : u 53 = base := (hu _ (by omega)).trans (hq53 hq)
        have hu56 : u 56 = d := (hu _ (by omega)).trans ht56
        have huc : u c = s c := (hu _ (by omega)).trans (hq _ (by omega) (Or.inl (by omega)))
        have hue : u e = s e := (hu _ (by omega)).trans (hq _ (by omega) (Or.inl (by omega)))
        simp only [writeMultiplicity, eval_seq, eval_assignInd, histCell, histogramDiff, Expr.eval,
          hq53 hq, ht56]
        change writeReg u (bucket (u 53) (u 56) 1)
          (u (bucket (u 41) (u 56) 0)-u (bucket (u 41) (u 56) 1)) = _
        rw [hu41, hu53, hu56]
        change writeReg u b (u c-u e) = _
        rw [huc, hue, hx]
      rw [hv]
      refine ⟨?_, ?_, ?_⟩
      · intro r hr hr'
        have hn (z : ℕ) (hz : base ≤ z) (hz' : z < base+2*limit) : r ≠ z := by
          rcases hr' with h|h <;> omega
        rw [writeReg_diff _ _ _ _ (hn _ hb h₁.2), show u r = t r from
          writeReg_diff _ _ _ _ (hn _ ha h₀.2), hq _ hr hr']
      · rw [writeReg_diff _ _ _ _ (by omega : 56 ≠ b),
          show u 56 = t 56 from writeReg_diff _ _ _ _ (by omega)]
        exact ht56
      · intro j hj
        by_cases he' : j = d
        · subst j
          change writeReg u b (counts d) a = d ∧ writeReg u b (counts d) b = counts d
          rw [writeReg_diff _ _ _ _ he, writeReg_same]
          exact ⟨writeReg_same _ _ _, rfl⟩
        · have hj' : j < d := by omega
          have hdiff (f : ℕ) (hf : f ≤ 1) (g : ℕ) (hg : g ≤ 1) :
              bucket base j f ≠ bucket base d g := by unfold bucket; omega
          rw [writeReg_diff _ _ _ _ (hdiff 0 (by decide) 1 (by decide)),
            writeReg_diff _ _ _ _ (hdiff 1 (by decide) 1 (by decide))]
          exact ⟨(writeReg_diff _ _ _ _ (hdiff 0 (by decide) 0 (by decide))).trans (hp _ hj').1,
            (writeReg_diff _ _ _ _ (hdiff 1 (by decide) 0 (by decide))).trans (hp _ hj').2⟩
    · intro d hd t ht56 hq _ ht
      let a := bucket base d 0
      let u := writeReg t a d
      have ha : 63 < a := by unfold a bucket; omega
      have he : (Program.assignInd (histCell 53 0) (.reg 56)).eval t = u := by
        simp only [eval_assignInd, histCell, Expr.eval, hq53 hq, ht56]
        rfl
      have hu (r : ℕ) (hr : r < 64) : u r = t r := writeReg_diff _ _ _ _ (by omega)
      have hu41 : u 41 = src := (hu _ (by decide)).trans (hq41 hq)
      have hu53 : u 53 = base := (hu _ (by decide)).trans (hq53 hq)
      have hu56 : u 56 = d := (hu _ (by decide)).trans ht56
      have hb₀ : bucket (u 41) (u 56) 0 ≤ B := by rw [hu41, hu56]; unfold bucket; omega
      have hb₁ : bucket (u 41) (u 56) 1 ≤ B := by rw [hu41, hu56]; unfold bucket; omega
      have hb₂ : bucket (u 53) (u 56) 1 ≤ B := by rw [hu53, hu56]; unfold bucket; omega
      have hb₃ : bucket (t 53) (t 56) 0 ≤ B := by rw [hq53 hq, ht56]; unfold bucket; omega
      have huStore := storeValuesLe_writeReg ht a (by omega : d ≤ B)
      have hread : u ((histCell 41 0).eval u) ≤ B := huStore _
      have hDiff : ExprBoundedIn B u histogramDiff :=
        ⟨⟨FinishHistogram_private_histCell_bounded B u 41 0 (by omega) (by omega) hb₀, hb₀⟩,
          ⟨FinishHistogram_private_histCell_bounded B u 41 1 (by omega) (by omega) hb₁, hb₁⟩, hread⟩
      simp only [writeMultiplicity, programBoundedIn_seq_iff, he]
      exact ⟨⟨FinishHistogram_private_histCell_bounded B t 53 0 (by omega) (by omega) hb₃,
          show 56 ≤ B by omega, hb₃⟩,
        ⟨FinishHistogram_private_histCell_bounded B u 53 1 (by omega) (by omega) hb₂, hDiff, hb₂⟩⟩
  have hQ : Q s := fun _ _ _ => rfl
  have hP : P 0 s := fun _ h => False.elim (Nat.not_lt_zero _ h)
  have h := forCnt_eval hstep s hQ hP hs
  have hbd := forCnt_bounded hstep s hQ hP hs
  let t := finishHistogram.eval s
  have htQ : Q t := h.1
  have htP : P limit t := h.2.1
  exact ⟨⟨hq53 htQ, hq54 htQ, by
    intro i hi
    have hlen : (histogramDescriptors counts limit).length = limit := by simp [histogramDescriptors]
    have hi' : i < 2*limit := by simpa only [descriptorWords_length, hlen] using hi
    let d := i/2
    have hd : d < limit := by omega
    obtain ⟨h₀,h₁⟩ := htP d hd
    have he : i=2*d ∨ i=2*d+1 := by omega
    have hList (d : ℕ) (hd : d < limit) :
        (histogramDescriptors counts limit)[d]'(by rwa [hlen]) = (d, counts d) := by
      simp [histogramDescriptors]
    have hp := FinishHistogram_private_descriptorWordPair (histogramDescriptors counts limit) d (by rwa [hlen])
    rw [hList d hd] at hp
    rcases he with he | he
    · simpa only [he, hp.1, bucket, Nat.add_zero] using h₀
    · simpa only [he, hp.2, bucket, Nat.add_assoc] using h₁, htQ⟩, hbd⟩

end ExplicitDivision.TheoremOne
