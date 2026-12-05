module

public import Mathlib
public import ExplicitDivision.FaceHeaderMachine
public import ExplicitDivision.FacePlanSpec

/-! Tie the numeric header to the axis order, face codes, and palette of
the verified mathematical compiler. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler

theorem FaceHeaderSpec_private_arity_pos (n : ℕ) (i : Axis (digitCount n)) : 0 < arity (alphabetSize n) i := by
  cases i with
  | none => change 0 < 3; decide
  | some i => have := (alphabetSize_spec n).1; simpa [arity] using (by omega : 0 < alphabetSize n)

def faceDefaultDigit {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) (i : Axis (digitCount n)) :
    Fin (arity (alphabetSize n) i) :=
  (f i).getD ⟨0,FaceHeaderSpec_private_arity_pos n i⟩

def faceHeaderEntry {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) (i : Axis (digitCount n)) :
    FaceAxisEntry :=
  ((f i).elim 0 (fun d => d.val+1),
    primeAt (primeTable (alphabetSize n) (digitCount n)) i (faceDefaultDigit f i))

def canonicalHeaderEntries {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) : List FaceAxisEntry :=
  (axisEnumeration (digitCount n)).values.map (faceHeaderEntry f)

theorem canonicalHeaderEntries_codes {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    (canonicalHeaderEntries f).map Prod.fst = faceCode f := by
  unfold canonicalHeaderEntries faceCode
  rw [List.map_map]
  rfl

theorem canonicalHeaderEntries_period {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    ((canonicalHeaderEntries f).map FaceAxisEntry.factor).prod =
      faceLength (primeTable (alphabetSize n) (digitCount n)) f := by
  rw [canonicalHeaderEntries,faceLength,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : f i <;> simp [Function.comp_def,faceHeaderEntry,FaceAxisEntry.factor,digitLength,faceDefaultDigit,h]

theorem canonicalHeaderEntries_free {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    countFreeAxes (canonicalHeaderEntries f) = freeCount f := by
  unfold canonicalHeaderEntries freeCount
  induction (axisEnumeration (digitCount n)).values with
  | nil => simp [countFreeAxes]
  | cons i is ih =>
    change (List.map Prod.fst ((faceHeaderEntry f i)::is.map (faceHeaderEntry f))).count 0 =
      (if (f i).isNone then 1 else 0)+(is.map fun j => if (f j).isNone then 1 else 0).sum
    change (List.map Prod.fst (is.map (faceHeaderEntry f))).count 0 = _ at ih
    cases h : f i <;> simp [faceHeaderEntry,h,Nat.add_comm] <;> simpa using ih

theorem canonicalHeaderEntries_labelBound {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    ((canonicalHeaderEntries f).map Prod.snd).prod ≤ scale n^84 := by
  let e : RawFace (alphabetSize n) (digitCount n) := fun i => some (faceDefaultDigit f i)
  let a := standardAddresses n
  have hl : ((canonicalHeaderEntries f).map Prod.snd).prod =
      faceLength (primeTable (alphabetSize n) (digitCount n)) e := by
    rw [canonicalHeaderEntries,faceLength,List.map_map]
    rfl
  rw [hl,show faceLength (primeTable (alphabetSize n) (digitCount n)) e =
    (standardGrid n).faceLength (faceIso a e) from faceLength_correct a e]
  exact face_length_le n _

end ExplicitDivision.TheoremOne
