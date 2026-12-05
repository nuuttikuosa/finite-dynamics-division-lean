module

public import Mathlib
public import ExplicitDivision.NPCompleteFormula
public import ExplicitDivision.BoundedWhileInput
public import ExplicitDivision.Section33Encoding
public import ExplicitDivision.Section33Certificate

/-! The bit-encoded division problem for nonempty tables, and the bounds
needed to connect the executable compiler and verifier to that problem. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler FinitePermutation
open NPComplete.SAT NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

structure Instance where
  A : SuccessorTable
  B : SuccessorTable
  A_pos : 0 < A.size
  B_pos : 0 < B.size

def Instance.encode (p : Instance) : Bits := p.A.encode ++ p.B.encode

def Instance.language (p : Instance) : Prop := p.A.Divides p.B

def Instance.accepts (p : Instance) (w : Bits) : Prop := p.A.verifyBits p.B w = true

theorem TheoremOneEncoding_private_rows_le_flatMap (xs : List ℕ) :
    xs.length ≤ (xs.flatMap Section33.encodeNat).length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    simp only [List.flatMap_cons, List.length_append, Section33.encodeNat_length, List.length_cons]
    omega

theorem table_size_le_bits (T : SuccessorTable) : T.size ≤ T.encode.length := by
  have h := TheoremOneEncoding_private_rows_le_flatMap T.rows
  simp only [SuccessorTable.encode, List.length_append, Section33.encodeNat_length]
  change T.rows.length ≤ _
  omega

theorem certificate_exists_iff (p : Instance) :
    p.language ↔ ∃ w : Bits, w.length ≤ 2 * p.encode.length ^ 2 ∧ p.accepts w := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (SuccessorTable.divides_iff_bits _ _ p.A_pos).mp h
    refine ⟨w, hw.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ?_ 2)), hv⟩
    exact (table_size_le_bits p.B).trans (by simp [Instance.encode])
  · rintro ⟨w, _, hv⟩
    exact SuccessorTable.verifyBits_sound hv

theorem certificate_size (p : Instance) :
    p.language ↔ ∃ w : Bits,
      w.length ≤ (Polynomial.C 2 * Polynomial.X ^ 2).eval p.encode.length ∧ p.accepts w := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    using certificate_exists_iff p

theorem TheoremOneEncoding_private_cycleTable_card {xs : List ℕ} {P : FinitePermutation}
    (i : Iso (writeCycles_asPermutation xs) P) : (writeCycles xs).size = Nat.card P.State := by
  rw [← Nat.card_congr i.equiv]
  simp [writeCycles_asPermutation, SuccessorTable.State]

theorem TheoremOneEncoding_private_compileFormula_sizes {n : ℕ} (F : Formula n) :
    let T := (compileFormula F).write
    0 < T.1.size ∧ 0 < T.2.size ∧
      T.1.size ≤ scale n ^ 212 ∧ T.2.size ≤ scale n ^ 212 := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := compileFormula_iso F
  have ha := TheoremOneEncoding_private_cycleTable_card a
  have hb := TheoremOneEncoding_private_cycleTable_card b
  have hsa : (specifiedTables F).1.size = Nat.card (reduce F).A.State := by
    rw [specifiedTables, tableOfPermutation_size, stateCount_cycles]
  have hsb : (specifiedTables F).2.size = Nat.card (reduce F).B.State := by
    rw [specifiedTables, tableOfPermutation_size, stateCount_cycles]
  obtain ⟨h₁, h₂⟩ := specifiedTables_size_le F
  rw [hsa] at h₁
  rw [hsb] at h₂
  letI : Nonempty (reduce F).A.State := (reduce F).A_nonempty
  letI : Nonempty (reduce F).B.State := (reduce F).B_nonempty
  exact ⟨ha.symm ▸ Nat.card_pos, hb.symm ▸ Nat.card_pos, ha.trans_le h₁, hb.trans_le h₂⟩

def compiledInstance (f : ValidThreeCNF) : Instance :=
  let T := (compileFormula (NPCompleteFormula.formula f)).write
  ⟨T.1, T.2, (TheoremOneEncoding_private_compileFormula_sizes _).1, (TheoremOneEncoding_private_compileFormula_sizes _).2.1⟩

theorem compiledInstance_correct (f : ValidThreeCNF) :
    (compiledInstance f).language ↔ ThreeSAT f.val :=
  NPCompleteFormula.specification_correct f

def stateBound (L : ℕ) : ℕ := ((2 * L + 4) ^ 4) ^ 212

theorem compiledInstance_states (f : ValidThreeCNF) :
    (compiledInstance f).A.size ≤ stateBound f.encode.length ∧
      (compiledInstance f).B.size ≤ stateBound f.encode.length := by
  obtain ⟨_, _, ha, hb⟩ := TheoremOneEncoding_private_compileFormula_sizes (NPCompleteFormula.formula f)
  have hn : f.val.numVars + 1 ≤ f.encode.length := encodeThreeCNF_numVars_succ_le f.val
  have hs : scale f.val.numVars ^ 212 ≤ stateBound f.encode.length := by
    unfold scale identifierCount stateBound
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
  exact ⟨ha.trans hs, hb.trans hs⟩

theorem TheoremOneEncoding_private_size_le_value (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ n := by positivity
    omega

theorem compiledInstance_bits (f : ValidThreeCNF) :
    (compiledInstance f).encode.length ≤
      2 * (stateBound f.encode.length + 1) * (2 * stateBound f.encode.length + 1) := by
  obtain ⟨ha, hb⟩ := compiledInstance_states f
  let M := stateBound f.encode.length
  have h (T : SuccessorTable) (ht : T.size ≤ M) :
      T.encode.length ≤ (M + 1) * (2 * M + 1) :=
    T.encode_length_le.trans (Nat.mul_le_mul (Nat.add_le_add_right ht 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((TheoremOneEncoding_private_size_le_value T.size).trans ht)) 1))
  rw [Instance.encode, List.length_append]
  calc
    _ ≤ _ := Nat.add_le_add (h _ ha) (h _ hb)
    _ = _ := by unfold M; ring


noncomputable def TheoremOneEncoding_private_outputPolynomialAt (exponent : ℕ) : Polynomial ℕ :=
  let v : Polynomial ℕ := ((Polynomial.C 2 * Polynomial.X + Polynomial.C 4)^4)^exponent
  Polynomial.C 2 * (v + 1) * (Polynomial.C 2 * v + 1)

theorem TheoremOneEncoding_private_outputPolynomialAt_eval (L exponent : ℕ) :
    (TheoremOneEncoding_private_outputPolynomialAt exponent).eval L =
      2 * (((2*L+4)^4)^exponent+1) * (2*((2*L+4)^4)^exponent+1) := by
  simp only [TheoremOneEncoding_private_outputPolynomialAt, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

noncomputable def outputLengthPolynomial : Polynomial ℕ := TheoremOneEncoding_private_outputPolynomialAt 212

theorem compiledInstance_outputLength (f : ValidThreeCNF) :
    (compiledInstance f).encode.length ≤ outputLengthPolynomial.eval f.encode.length := by
  unfold outputLengthPolynomial
  rw [TheoremOneEncoding_private_outputPolynomialAt_eval]
  exact compiledInstance_bits f

theorem TheoremOneEncoding_private_natBits_ends (n : ℕ) (h : 0 < n) :
    ∃ bs, n.bits = bs ++ [true] := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb]
    by_cases hz : n = 0
    · exact ⟨[], by simp [hz, hb hz]⟩
    · obtain ⟨bs, hs⟩ := ih (by omega)
      exact ⟨b::bs, by rw [hs]; rfl⟩

theorem TheoremOneEncoding_private_encodeNat_ends (n : ℕ) : ∃ bs, Section33.encodeNat n = bs ++ [true] := by
  by_cases hn : n = 0
  · subst n
    exact ⟨[], by simp [Section33.encodeNat]⟩
  · obtain ⟨bs, hs⟩ := TheoremOneEncoding_private_natBits_ends n (by omega)
    exact ⟨List.replicate n.size false ++ true :: bs,
      by simp [Section33.encodeNat, hs, List.append_assoc]⟩

theorem TheoremOneEncoding_private_tableEncode_ends (T : SuccessorTable) : ∃ bs, T.encode = bs ++ [true] := by
  have h (xs : List ℕ) (n : ℕ) :
      ∃ bs, Section33.encodeNat n ++ xs.flatMap Section33.encodeNat = bs ++ [true] := by
    induction xs generalizing n with
    | nil => simpa using TheoremOneEncoding_private_encodeNat_ends n
    | cons x xs ih =>
      obtain ⟨bs, hs⟩ := ih x
      exact ⟨Section33.encodeNat n ++ bs, by simp only [List.flatMap_cons, hs, List.append_assoc]⟩
  exact h T.rows T.size

theorem instanceEncode_ends (p : Instance) : ∃ bs, p.encode = bs ++ [true] := by
  obtain ⟨bs, hb⟩ := TheoremOneEncoding_private_tableEncode_ends p.B
  exact ⟨p.A.encode ++ bs, by simp only [Instance.encode, hb, List.append_assoc]⟩

theorem instanceEncode_length (p : Instance) : 2 ≤ p.encode.length := by
  obtain ⟨a, ha⟩ := TheoremOneEncoding_private_tableEncode_ends p.A
  obtain ⟨b, hb⟩ := TheoremOneEncoding_private_tableEncode_ends p.B
  simp only [Instance.encode, ha, hb, List.length_append, List.length_cons, List.length_nil]
  omega

end ExplicitDivision.TheoremOne


