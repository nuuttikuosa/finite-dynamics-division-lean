module

public import Mathlib
public import ExplicitDivision.Section33Explicit
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace ExplicitDivision.Section33

open FinitePermutation Section3

/-- Prefix the binary digits with a unary encoding of their width. -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n.size false ++ true :: n.bits

@[simp] theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2 * n.size + 1 := by
  simp [encodeNat, Nat.size_eq_bits_len]
  omega

def SuccessorTable.encode (T : SuccessorTable) : List Bool :=
  encodeNat T.size ++ T.rows.flatMap encodeNat

theorem Section33Encoding_private_list_length_bound (xs : List ℕ) (b : ℕ) (h : ∀ i ∈ xs, i ≤ b) :
    (xs.flatMap encodeNat).length ≤ xs.length * (2 * b.size + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := Nat.size_le_size (h x (by simp))
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons, List.length_append, encodeNat_length, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Binary payload and framing cost for a fully explicit table. -/
theorem SuccessorTable.encode_length_le (T : SuccessorTable) :
    T.encode.length ≤ (T.size + 1) * (2 * T.size.size + 1) := by
  have hb (j : ℕ) (hj : j ∈ T.rows) : j ≤ T.size := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact (T.inRange ⟨i, hi⟩).le
  have he := Section33Encoding_private_list_length_bound T.rows T.size hb
  simp only [SuccessorTable.encode, List.length_append, encodeNat_length]
  rw [Nat.add_mul, Nat.one_mul]
  change 2 * T.size.size + 1 + _ ≤ T.size * (2 * T.size.size + 1) + (2 * T.size.size + 1)
  exact (Nat.add_le_add_left he _).trans (le_of_eq (Nat.add_comm _ _))

theorem Section33Encoding_private_stateCount_single (d k : ℕ) : stateCount (Finsupp.single d k) = d * k := by
  rw [stateCount, Finsupp.sum_single_index (by simp)]
  simp

theorem Section33Encoding_private_stateCount_add (A B : CycleSum ℕ) :
    stateCount (A + B) = stateCount A + stateCount B := by
  unfold stateCount
  exact Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add])

theorem Section33Encoding_private_small_cases_stateCount (n : ℕ) :
    stateCount emptyClauseA.cycles ≤ scale n ^ 212 ∧
    stateCount emptyClauseB.cycles ≤ scale n ^ 212 ∧
    stateCount emptyConjunctionA.cycles ≤ scale n ^ 212 ∧
    stateCount emptyConjunctionB.cycles ≤ scale n ^ 212 := by
  have he : 20 ≤ scale n ^ 212 := by
    have hh := Nat.pow_le_pow_left (scale_ge_two n) (5 : ℕ)
    have h := Nat.pow_le_pow_right (n := scale n)
      (by have := scale_ge_two n; omega) (by decide : 5 ≤ 212)
    exact (by decide : 20 ≤ 2 ^ 5).trans (hh.trans h)
  simp only [emptyClauseA, emptyClauseB, emptyConjunctionA, emptyConjunctionB]
  rw [cycles_ofCycles _ (by simp [cycle]), cycles_ofCycles _ (by simp [cycle]),
    cycles_ofCycles _ (by simp [cycle])]
  simp only [cycle, Section33Encoding_private_stateCount_add, Section33Encoding_private_stateCount_single]
  omega

theorem specifiedTables_size_le {n : ℕ} (F : Formula n) :
    (specifiedTables F).1.size ≤ scale n ^ 212 ∧ (specifiedTables F).2.size ≤ scale n ^ 212 := by
  classical
  simp only [specifiedTables, tableOfPermutation_size]
  by_cases he : [] ∈ F
  · simpa only [reduce, he, dite_true, emptyClause] using
      ⟨(Section33Encoding_private_small_cases_stateCount n).1, (Section33Encoding_private_small_cases_stateCount n).2.1⟩
  by_cases hn : addUnused F = []
  · simpa only [reduce, he, hn, dite_true, dite_false, emptyConjunction] using
      (Section33Encoding_private_small_cases_stateCount n).2.2
  simp only [reduce, he, hn, dite_false, fromTriples, PrimeGrid.divisorPerm_cycles]
  rw [PrimeGrid.Intervals.targetPerm_cycles _ ⟨_, standard_half_feasible _⟩]
  have hpow : scale n ^ 15 ≤ scale n ^ 212 :=
    Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide)
  exact ⟨(divisor_state_count_le n).trans hpow, target_state_count_le n _⟩

theorem Section33Encoding_private_size_le_value (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega

/-- A polynomial bit bound, with one encoded successor per state. -/
theorem specifiedTables_bits_le {n : ℕ} (F : Formula n) :
    ((specifiedTables F).1.encode ++ (specifiedTables F).2.encode).length ≤
      2 * (scale n ^ 212 + 1) * (2 * scale n ^ 212 + 1) := by
  obtain ⟨ha, hb⟩ := specifiedTables_size_le F
  have h (T : SuccessorTable) (ht : T.size ≤ scale n ^ 212) :
      T.encode.length ≤ (scale n ^ 212 + 1) * (2 * scale n ^ 212 + 1) :=
    T.encode_length_le.trans (Nat.mul_le_mul (Nat.add_le_add_right ht 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((Section33Encoding_private_size_le_value T.size).trans ht)) 1))
  rw [List.length_append]
  calc
    _ ≤ _ := Nat.add_le_add (h _ ha) (h _ hb)
    _ = _ := by ring

end ExplicitDivision.Section33
