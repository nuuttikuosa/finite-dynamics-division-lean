module

public import Mathlib
public import ExplicitDivision.CountingCertificate

/-! Executable mark checks on the given successor tables. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 FinitePermutation TheoremOne

def readHistogramFields (N : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k+1, w => encodeDigits 2 ((w.take N).map fun b => if b then 1 else 0)
      :: readHistogramFields N k (w.drop N)

@[simp] theorem readHistogramFields_length (N k : ℕ) (w : List Bool) :
    (readHistogramFields N k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [readHistogramFields,ih]

theorem readHistogramFields_correct (N : ℕ) (xs : List ℕ) (hx : ∀ x ∈ xs, x < 2^N) :
    readHistogramFields N xs.length (xs.map (histogramField N)).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_cons,readHistogramFields]
    have hn := histogramField_length N x
    have htake : (histogramField N x ++ (xs.map (histogramField N)).flatten).take N =
        histogramField N x := by
      simpa only [hn] using (List.take_left (l₁ := histogramField N x) (l₂ := (xs.map (histogramField N)).flatten))
    have hdrop : (histogramField N x ++ (xs.map (histogramField N)).flatten).drop N =
        (xs.map (histogramField N)).flatten := by
      simpa only [hn] using (List.drop_left (l₁ := histogramField N x) (l₂ := (xs.map (histogramField N)).flatten))
    rw [htake,hdrop,histogramField_roundtrip (hx _ (by simp))]
    rw [ih (fun y hy => hx y (by simp [hy]))]

def decodeHistogram (N : ℕ) (w : List Bool) : Option (Histogram N) :=
  let v := readHistogramFields N N w
  let value := fun i : Fin N => v[i.val]'(by rw [show v.length = N from readHistogramFields_length N N w]; exact i.isLt)
  if h : ∀ i, value i ≤ N then some (fun i => ⟨value i,Nat.lt_succ_of_le (h i)⟩) else none

theorem decodeHistogram_roundtrip {N : ℕ} (a : Histogram N) :
    decodeHistogram N (histogramCode a) = some a := by
  let xs := List.ofFn (fun i : Fin N => (a i).val)
  have he : xs.map (histogramField N) = List.ofFn (fun i : Fin N => histogramField N (a i).val) := by
    simp [xs,List.map_ofFn,Function.comp_def]
  have hp (k : ℕ) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hx : ∀ x ∈ xs, x < 2^N := by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.le_of_lt_succ (a i).isLt).trans_lt (hp N)
  have h := readHistogramFields_correct N xs hx
  have hn : xs.length = N := List.length_ofFn
  rw [hn,he] at h
  have hi (i : Fin N) : (readHistogramFields N N (histogramCode a))[i.val]'(by simpa using i.isLt) =
      (a i).val := by
    simp only [histogramCode,h,xs,List.getElem_ofFn]
  unfold decodeHistogram
  rw [dif_pos (by intro i; exact le_of_eq_of_le (hi i) (Nat.le_of_lt_succ (a i).isLt))]
  congr
  funext i
  exact Fin.ext (hi i)

/-- The iterate can be evaluated by following a table pointer `m` times. -/
def followTable (T : SuccessorTable) : ℕ → T.State → T.State
  | 0, i => i
  | m+1, i => T.next (followTable T m i)

def tableMarks (T : SuccessorTable) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : T.State => followTable T m i = i).card

theorem followTable_eq (T : SuccessorTable) (hT : IsPermutation T) (m : ℕ) (i : T.State) :
    followTable T m i = ((asPermutation T hT).next ^ m) i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [followTable,pow_succ',Equiv.Perm.mul_apply,← ih]
    rfl

theorem tableMarks_eq (T : SuccessorTable) (hT : IsPermutation T) (m : ℕ) :
    tableMarks T m = marks (asPermutation T hT).cycles m := by
  rw [marks_cycles,fixedCount,tableMarks]
  let S : Finset T.State := Finset.univ.filter fun i => followTable T m i = i
  let P : Set T.State := {i | ((asPermutation T hT).next ^ m) i = i}
  have hS (i : T.State) : i ∈ S ↔ i ∈ P := by
    simp [S,P,followTable_eq T hT]
  letI : Fintype P := Fintype.ofFinset S hS
  change S.card = Nat.card P
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_ofFinset S hS).symm

def histogramMarks {N : ℕ} (a : Histogram N) (m : ℕ) : ℕ :=
  ∑ i : Fin N, if (i.val+1) ∣ m then (i.val+1)*(a i).val else 0

theorem histogramMarks_eq {N : ℕ} (a : Histogram N) (m : ℕ) :
    histogramMarks a m = marks (histogramCycles a) m := by
  simp [histogramMarks,histogramCycles,marks_fromCycles]

theorem marks_determine_bounded {X Y : CycleSum ℕ} {N : ℕ}
    (hX : stateCount X ≤ N) (hY : stateCount Y ≤ N) (h0X : X 0 = 0) (h0Y : Y 0 = 0)
    (h : ∀ m ≤ N, marks X m = marks Y m) : X = Y := by
  have hd (W : CycleSum ℕ) (hW : stateCount W ≤ N) :
      ∀ d ∈ W.support, d ≤ N := by
    intro d hd
    have hdpos : 0 < W d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd)
    exact (Nat.le_mul_of_pos_right d hdpos).trans ((cycle_coefficient_size_bound W d).trans hW)
  have hpos (m : ℕ) (hm : 0 < m) (W : CycleSum ℕ) (hW : stateCount W ≤ N) :
      marks W m = ∑ d ∈ (Finset.range (N+1)).filter (· ∣ m), d*W d := by
    unfold marks Finsupp.sum
    rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro d hd'
      obtain ⟨hd',he⟩ := Finset.mem_filter.mp hd'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd _ hW _ hd')),he⟩
    · intro d hd' hn
      have hz : W d = 0 := by
        by_contra ht
        exact hn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ht,(Finset.mem_filter.mp hd').2⟩)
      simp [hz]
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      rw [h0X,h0Y]
    by_cases hm : m ≤ N
    · have hp : 0 < m := Nat.pos_of_ne_zero hz
      let S := (Finset.range (N+1)).filter (· ∣ m)
      have hs : m ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),dvd_rfl⟩
      have he := h m hm
      rw [hpos m hp X hX,hpos m hp Y hY] at he
      change ∑ d ∈ S, d*X d = ∑ d ∈ S, d*Y d at he
      rw [← Finset.add_sum_erase _ _ hs,← Finset.add_sum_erase _ _ hs] at he
      have ht : ∑ d ∈ S.erase m, d*X d = ∑ d ∈ S.erase m, d*Y d := by
        refine Finset.sum_congr rfl fun d hd' => ?_
        obtain ⟨hne,hd'⟩ := Finset.mem_erase.mp hd'
        rw [ih d (lt_of_le_of_ne (Nat.le_of_dvd hp (Finset.mem_filter.mp hd').2) hne)]
      rw [ht] at he
      exact Nat.eq_of_mul_eq_mul_left hp (add_right_cancel he)
    · have hh (W : CycleSum ℕ) (hW : stateCount W ≤ N) : W m = 0 := by
        by_contra hn
        exact hm (hd _ hW _ (Finsupp.mem_support_iff.mpr hn))
      rw [hh X hX,hh Y hY]

def histogramCheck (p : PermutationInstance) (a : Histogram p.val.B.size) : Bool :=
  (List.range (p.val.B.size+1)).all fun m =>
    decide (tableMarks p.val.A m * histogramMarks a m = tableMarks p.val.B m)

theorem histogramCheck_correct (p : PermutationInstance) (a : Histogram p.val.B.size) :
    histogramCheck p a = true ↔ multiplyCycles p.divisor.cycles (histogramCycles a) = p.target.cycles := by
  have hcard : stateCount p.target.cycles = p.val.B.size := by
    rw [stateCount_cycles]
    change Nat.card (Fin p.val.B.size) = p.val.B.size
    simp
  have hpoint (m : ℕ) : tableMarks p.val.A m * histogramMarks a m = tableMarks p.val.B m ↔
      marks (multiplyCycles p.divisor.cycles (histogramCycles a)) m = marks p.target.cycles m := by
    rw [tableMarks_eq _ p.property.1,tableMarks_eq _ p.property.2,histogramMarks_eq,marks_multiply]
    rfl
  simp only [histogramCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    have h' (m : ℕ) (hm : m ≤ p.val.B.size) := (hpoint m).mp (h m (Nat.lt_succ_of_le hm))
    have hsize := h' 0 (Nat.zero_le _)
    rw [marks_zero,marks_zero,hcard] at hsize
    apply marks_determine_bounded hsize.le hcard.le
    · exact multiplyCycles_zero_coeff p.divisor.cycles_zero_coeff (histogramCycles_zero _ (Or.inl rfl))
    · exact p.target.cycles_zero_coeff
    · exact h'
  · intro h m _
    apply (hpoint m).mpr
    rw [h]

def verifyCanonical (p : PermutationInstance) (w : List Bool) : Bool :=
  match decodeHistogram p.val.B.size w with
  | none => false
  | some a => decide (histogramCode a = w) && histogramCheck p a

theorem verifyCanonical_correct (p : PermutationInstance) (w : List Bool) :
    verifyCanonical p w = true ↔ ∃ a : ValidHistogram p, histogramCode a.val = w := by
  constructor
  · intro h
    unfold verifyCanonical at h
    split at h
    · contradiction
    · rename_i a ha
      simp only [Bool.and_eq_true,decide_eq_true_eq,histogramCheck_correct] at h
      exact ⟨⟨a,h.2⟩,h.1⟩
  · rintro ⟨a,rfl⟩
    simp only [verifyCanonical,decodeHistogram_roundtrip,decide_true,Bool.true_and]
    exact (histogramCheck_correct p a.val).mpr a.property

theorem verifier_count_eq (p : PermutationInstance) :
    countPermutationQuotients p =
      Nat.card (AcceptedCertificate PermutationInstance.encode (Polynomial.X ^ 2) verifyCanonical p) := by
  rw [canonicalCertificate_count]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  constructor
  · intro h
    exact ⟨by simpa using (canonicalCertificate_length p ⟨w,h⟩).2,
      (verifyCanonical_correct p w).mpr h⟩
  · intro h
    exact (verifyCanonical_correct p w).mp h.2

end ExplicitDivision.Counting




