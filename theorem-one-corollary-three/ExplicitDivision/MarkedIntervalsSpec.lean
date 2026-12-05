module

public import Mathlib
public import ExplicitDivision.MarkedIntervalsMachine
public import ExplicitDivision.CanonicalRank

/-! Numeric keys select the same intervals as the published compiler.
The numerical scan may encounter matching instructions in any order. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Compiler

def numericFaceKey {u g : ℕ} (f : RawFace u g) : ℕ :=
  lexRank (axisRadices u g 1) (faceCode f)

def numericMark {u g : ℕ} (m : Mark u g) : NumericMark :=
  ⟨numericFaceKey m.key, m.limits.1, m.limits.2⟩

def canonicalNumericMarks {n : ℕ} (F : List (Triple n)) : List NumericMark :=
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  (Compiler.marks a p (activeNodes a) F).map numericMark

theorem MarkedIntervalsSpec_private_foldMatching (xs : List NumericMark) (k : ℕ) (v init : ℕ × ℕ)
    (h : ∀ x ∈ xs, x.key = k → (x.lower,x.upper) = v) :
    xs.foldl (fun p x => if x.key = k then (x.lower,x.upper) else p) init =
      if ∃ x ∈ xs, x.key = k then v else init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    by_cases hx : x.key = k
    · have hcons : ∃ y ∈ x::xs, y.key = k := ⟨x,List.mem_cons_self,hx⟩
      rw [if_pos hx, h x List.mem_cons_self hx, if_pos hcons]
      split <;> rfl
    · rw [if_neg hx]
      congr 1
      simp [List.mem_cons,hx]

set_option maxHeartbeats 1500000 in
theorem selectLimits_canonical {n : ℕ} (F : List (Triple n))
    (f : RawFace (alphabetSize n) (digitCount n)) :
    selectLimits (canonicalNumericMarks F) (numericFaceKey f)
      (fullWeight (primeTable (alphabetSize n) (digitCount n))
        (activeNodes (standardAddresses n)) f) =
      ((canonicalFaceRow F f).lower,(canonicalFaceRow F f).upper) := by
  classical
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  let v := a.bounds F (faceIso a f)
  have hkey : Function.Injective (numericFaceKey (u := alphabetSize n) (g := digitCount n)) :=
    faceNumericRank_injective _ _
  have hall (x : NumericMark) (hx : x ∈ canonicalNumericMarks F)
      (he : x.key = numericFaceKey f) : (x.lower,x.upper) = v := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    have ht := computeMark_correct a t
    have hh := hkey he
    change (computeMark a p (activeNodes a) t).key = f at hh
    rw [hh] at ht
    change (computeMark a p (activeNodes a) t).limits = a.bounds F (faceIso a f)
    rw [ht.2,ht.1,a.bounds_test t]
  change selectLimits (canonicalNumericMarks F) (numericFaceKey f) (fullWeight p (activeNodes a) f) =
    intervalBounds p (activeNodes a) (Compiler.marks a p (activeNodes a) F) f
  rw [intervalBounds_correct,selectLimits,MarkedIntervalsSpec_private_foldMatching _ _ v _ hall]
  by_cases he : ∃ x ∈ canonicalNumericMarks F, x.key = numericFaceKey f
  · rw [if_pos he]
  · rw [if_neg he]
    have hn : ¬ a.Marked F (faceIso a f) := by
      rintro ⟨t,ht⟩
      let mark := computeMark a p (activeNodes a) t
      have h := (computeMark_correct a t).1
      have hm : mark.key = f := (faceIso a).injective (h.trans ht)
      have hm' : mark ∈ Compiler.marks a p (activeNodes a) F :=
        List.mem_map.mpr ⟨t,instructions_complete a F t,rfl⟩
      exact he ⟨numericMark mark,List.mem_map.mpr ⟨mark,hm',rfl⟩,congrArg numericFaceKey hm⟩
    rw [fullWeight_correct a f]
    simp [Addresses.bounds,hn]

end ExplicitDivision.TheoremOne
