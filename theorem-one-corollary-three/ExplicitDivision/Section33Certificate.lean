module

public import Mathlib
public import ExplicitDivision.Section33Verifier

@[expose] public section

namespace ExplicitDivision.Section33.SuccessorTable

/-- Each true bit closes a unary integer. An unterminated nonzero final
integer is rejected. -/
def readUnaryFrom (count : ℕ) : List Bool → Option (List ℕ)
  | [] => if count = 0 then some [] else none
  | false :: bits => readUnaryFrom (count + 1) bits
  | true :: bits => (readUnaryFrom 0 bits).map (List.cons count)

def readUnary : List Bool → Option (List ℕ) := readUnaryFrom 0

theorem Section33Certificate_private_readUnaryFrom_prefix (count n : ℕ) (bits : List Bool) :
    readUnaryFrom count (List.replicate n false ++ true :: bits) =
      (readUnary bits).map (List.cons (count + n)) := by
  induction n generalizing count with
  | zero => simp [readUnary, readUnaryFrom]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, readUnaryFrom]
    rw [ih]
    simp [Nat.add_comm n 1, Nat.add_assoc]

theorem readUnary_unaryBits (xs : List ℕ) : readUnary (unaryBits xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    change readUnaryFrom 0 ((List.replicate n false ++ [true]) ++ unaryBits xs) = _
    rw [List.append_assoc]
    change readUnaryFrom 0 (List.replicate n false ++ true :: unaryBits xs) = _
    rw [Section33Certificate_private_readUnaryFrom_prefix, ih]
    simp

def ofRows? (rows : List ℕ) : Option SuccessorTable :=
  if h : ∀ i : Fin rows.length, rows[i.val] < rows.length then some ⟨rows, h⟩ else none

theorem ofRows?_rows (T : SuccessorTable) : ofRows? T.rows = some T := by
  cases T
  simp [ofRows?, *]

/-- A verifier that accepts literal bit strings as certificates. The known
quotient size determines how the two unary lists are split. -/
def verifyBits (A B : SuccessorTable) (bits : List Bool) : Bool :=
  if A.size = 0 then false
  else
    match readUnary bits with
    | none => false
    | some rowData =>
      let q := B.size / A.size
      match ofRows? (rowData.take q) with
      | none => false
      | some X => A.verify B X (rowData.drop q)

theorem verifyBits_sound {A B : SuccessorTable} {bits : List Bool}
    (h : A.verifyBits B bits = true) : A.Divides B := by
  unfold verifyBits at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · contradiction
      · exact ⟨_, verify_sound h⟩

theorem divides_iff_bits (A B : SuccessorTable) (ha : 0 < A.size) :
    A.Divides B ↔ ∃ bits : List Bool,
      bits.length ≤ 2 * B.size ^ 2 ∧ A.verifyBits B bits = true := by
  constructor
  · intro h
    obtain ⟨X, image, hv, hl⟩ := (A.divides_iff_bounded_certificate B ha).mp h
    obtain ⟨hcard, _, _⟩ := (A.verify_iff B X image).mp hv
    have hq : B.size / A.size = X.size := by
      rw [← hcard, Nat.mul_comm, Nat.mul_div_cancel _ ha]
    refine ⟨unaryBits (X.rows ++ image), hl, ?_⟩
    simp only [verifyBits, ha.ne', if_false, readUnary_unaryBits, hq]
    change (match ofRows? ((X.rows ++ image).take X.rows.length) with
      | none => false
      | some Y => A.verify B Y ((X.rows ++ image).drop X.rows.length)) = true
    simpa [ofRows?_rows] using hv
  · rintro ⟨bits, _, h⟩
    exact verifyBits_sound h

end ExplicitDivision.Section33.SuccessorTable
