module

public import Mathlib
public import ExplicitDivision.FaceTermStream
public import ExplicitDivision.HistogramBounds

/-! The row stream produces exactly the existing executable signed plan. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler

def canonicalFaceRow {n : ℕ} (F : List (Triple n))
    (f : RawFace (alphabetSize n) (digitCount n)) : FaceRow :=
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  let sites := activeNodes a
  let interval := intervalBounds p sites (Compiler.marks a p sites F) f
  ⟨faceLength p f,freeCount f,interval.1,interval.2⟩

def canonicalFaceRows {n : ℕ} (F : List (Triple n)) : List FaceRow :=
  (rawFaceEnumeration (alphabetSize n) (digitCount n)).values.map (canonicalFaceRow F)

set_option maxHeartbeats 600000 in
theorem compileTriples_signedTerms_by_faceRows {n : ℕ} (F : List (Triple n)) :
    (compileTriples F).signedTerms.map SignedCycleTerm.ofInteger = termsOfFaceRows (canonicalFaceRows F) := by
  let fs := (rawFaceEnumeration (alphabetSize n) (digitCount n)).values
  let f := canonicalFaceRow F
  let term (x : Bool × RawFace (alphabetSize n) (digitCount n)) : ℕ × ℤ :=
    ((if x.1 then 2 else 1)*(f x.2).period,zeroMultiplier 2 (f x.2).free (f x.2).lower (f x.2).upper x.1)
  unfold compileTriples
  change (([false,true].product fs).map term).map SignedCycleTerm.ofInteger =
    termsOfFaceRows (fs.map f)
  simp [List.product,List.map_append,List.map_map,Function.comp_def,termsOfFaceRows,FaceRow.term,faceTerm,term]

theorem canonicalFaceRows_length_le {n : ℕ} (F : List (Triple n)) :
    (canonicalFaceRows F).length ≤ scale n^14 := by
  have hl := enumerate_faces_length (standardAddresses n)
  unfold canonicalFaceRows
  rw [List.length_map,hl]
  exact card_faces_le n

theorem canonicalFaceRows_bounds {n : ℕ} (F : List (Triple n)) :
    ∀ x ∈ canonicalFaceRows F, 2*x.period ≤ scale n^99 ∧
      2*x.lower ≤ scale n^99 ∧ 2*x.upper ≤ scale n^99 := by
  intro x hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  let e := faceIso a f
  have hl : (canonicalFaceRow F f).period ≤ scale n^84 := by
    change faceLength p f ≤ _
    rw [show faceLength p f = (standardGrid n).faceLength e from faceLength_correct a f]
    exact face_length_le n e
  have h := intervalBounds_correct a F f
  have h' := bound_intervals n F e
  have hl' : (canonicalFaceRow F f).lower ≤ scale n^98 := by
    change (intervalBounds p (activeNodes a) (Compiler.marks a p (activeNodes a) F) f).1 ≤ _
    rw [h]
    exact h'.1
  have hh' : (canonicalFaceRow F f).upper ≤ scale n^98 := by
    change (intervalBounds p (activeNodes a) (Compiler.marks a p (activeNodes a) F) f).2 ≤ _
    rw [h]
    exact h'.2
  have hs : 2 ≤ scale n := scale_ge_two n
  have hb (d : ℕ) (hd : d ≤ scale n^98) : 2*d ≤ scale n^99 := by
    calc
      _ ≤ scale n * scale n^98 := Nat.mul_le_mul hs hd
      _ = _ := (pow_succ' _ 98).symm
  exact ⟨hb _ (hl.trans (Nat.pow_le_pow_right (by omega) (by decide))),hb _ hl',hb _ hh'⟩

end ExplicitDivision.TheoremOne
