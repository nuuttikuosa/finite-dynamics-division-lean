module

public import Mathlib
public import ExplicitDivision.ClauseMarkWriter

/-! Separate the three phases of the canonical mark order. Within the
sign phase each variable contributes the same six ordered plane pairs. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses Compiler

def signLiteralKey (n v j k d : ℕ) : ℕ :=
  if d = j then 2*v+1 else if d = k then 2*v else 2*n

def signKeys (n v j k : ℕ) : KeyTriple :=
  (signLiteralKey n v j k 0,signLiteralKey n v j k 1,signLiteralKey n v j k 2)

def signMarkOfKeys (n v : ℕ) (j k : Fin 3) : NumericMark :=
  let u := alphabetSize n
  let g := digitCount n
  let p := planePrimes u g
  ⟨planeLineKey u g (signKeys n v j.val k.val),min (p j) (p k),max (p j) (p k)⟩

def orderedSignPairs : List (Fin 3 × Fin 3) :=
  [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]

def canonicalSignMarks (n : ℕ) : List NumericMark :=
  (List.range n).flatMap fun v => orderedSignPairs.map fun (j,k) => signMarkOfKeys n v j k

def canonicalClauseMarks {n : ℕ} (F : List (Triple n)) : List NumericMark :=
  let u := alphabetSize n
  let g := digitCount n
  F.map (clauseMarkOfKeys u g (planePrimes u g) ∘ tripleKeys)

def compilerCopyMarks {n : ℕ} (F : List (Triple n)) : List NumericMark :=
  let u := alphabetSize n
  let g := digitCount n
  let a := standardAddresses n
  let p := primeTable u g
  let vs := activeNodes a
  vs.flatMap fun v =>
    ((Enumeration.fin n).product Enumeration.bool).values.filterMap fun l =>
      if hc : a.InCopy v l then
        if hr : v ≠ a.root v.1 l then
          some (numericMark (computeMark a p vs (.copy v l hc hr : a.Instruction F)))
        else none
      else none

theorem signLiteralKey_correct {n : ℕ} (v : Fin n) (j k d : Fin 3) :
    signLiteralKey n v.val j.val k.val d.val = identifierCode (signTuple v j k d) := by
  unfold signLiteralKey signTuple
  have h (x y : Fin 3) : x.val = y.val ↔ x = y := ⟨Fin.ext,fun he => congrArg Fin.val he⟩
  simp only [h]
  split <;> (try split) <;> rfl

theorem numericSignMark_fromKeys {n : ℕ} (F : List (Triple n)) (v : Fin n)
    (j k : Fin 3) (hk : j ≠ k) :
    let a := standardAddresses n
    let p := primeTable (alphabetSize n) (digitCount n)
    numericMark (computeMark a p (activeNodes a) (.sign v j k hk : a.Instruction F)) =
      signMarkOfKeys n v.val j k := by
  intro a p
  let m := computeMark a p (activeNodes a) (.sign v j k hk : a.Instruction F)
  have he : numericFaceKey m.key = planeLineKey (alphabetSize n) (digitCount n)
      (signKeys n v.val j.val k.val) := by
    change numericFaceKey (rawLine none (a.onPlane (signTuple v j k) j)) = _
    rw [planeLineKey_canonical]
    have h0 := signLiteralKey_correct v j k (0 : Fin 3)
    have h1 := signLiteralKey_correct v j k (1 : Fin 3)
    have h2 := signLiteralKey_correct v j k (2 : Fin 3)
    change signLiteralKey n v.val j.val k.val 0 = _ at h0
    change signLiteralKey n v.val j.val k.val 1 = _ at h1
    change signLiteralKey n v.val j.val k.val 2 = _ at h2
    rw [signKeys,h0,h1,h2]
  have hl := computeSignMark_limits a (F := F) v j k hk
  change NumericMark.mk (numericFaceKey m.key) m.limits.1 m.limits.2 = _
  change m.limits = _ at hl
  rw [he,hl]
  rfl

theorem OrderedNumericMarks_private_copy_map_filter {n : ℕ} (F : List (Triple n)) (v : Node (alphabetSize n) (digitCount n)) :
    let a := standardAddresses n
    let p := primeTable (alphabetSize n) (digitCount n)
    let vs := activeNodes a
    let fn := fun t : a.Instruction F => numericMark (computeMark a p vs t)
    let ls := ((Enumeration.fin n).product Enumeration.bool).values
    (ls.filterMap fun l => if hc : a.InCopy v l then
      if hr : v ≠ a.root v.1 l then some (.copy v l hc hr : a.Instruction F) else none else none).map fn =
    ls.filterMap (fun l => if hc : a.InCopy v l then
      if hr : v ≠ a.root v.1 l then some (fn (.copy v l hc hr)) else none else none) := by
  intro a p vs fn ls
  rw [List.map_filterMap]
  congr 1
  funext l
  by_cases hc : a.InCopy v l <;> by_cases hr : v ≠ a.root v.1 l <;> simp [hc,hr]

theorem OrderedNumericMarks_private_compiledVariableSigns {n : ℕ} (F : List (Triple n)) (v : Fin n) :
    let a := standardAddresses n
    let p := primeTable (alphabetSize n) (digitCount n)
    ((List.finRange 3).flatMap fun j =>
      (List.finRange 3).filterMap fun k =>
        if h : j ≠ k then some (.sign v j k h : a.Instruction F) else none).map
          (fun t => numericMark (computeMark a p (activeNodes a) t)) =
    orderedSignPairs.map (fun x => signMarkOfKeys n v.val x.1 x.2) := by
  rw [show List.finRange 3 = [0,1,2] by rfl]
  simp [orderedSignPairs]
  repeat' apply And.intro
  all_goals apply numericSignMark_fromKeys F v <;> decide

theorem canonicalNumericMarks_in_order {n : ℕ} (F : List (Triple n)) :
    canonicalNumericMarks F = compilerCopyMarks F ++ canonicalSignMarks n ++ canonicalClauseMarks F := by
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  unfold canonicalNumericMarks Compiler.marks instructions
  simp only [List.map_map,Function.comp_def,List.map_append,List.map_flatMap]
  have hc : ∀ v, _ = _ := OrderedNumericMarks_private_copy_map_filter F
  simp only [hc]
  have hv : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  unfold compilerCopyMarks canonicalSignMarks canonicalClauseMarks
  rw [← hv,List.flatMap_map]
  simp only [OrderedNumericMarks_private_compiledVariableSigns]
  have h : (fun c : {c // c ∈ F} =>
      numericMark (computeMark a p (activeNodes a) (.clause c.val c.property))) =
        fun c => clauseMarkOfKeys (alphabetSize n) (digitCount n)
          (planePrimes (alphabetSize n) (digitCount n)) (tripleKeys c.val) := by
    funext c
    exact numericClauseMark_fromKeys F c.val c.property
  change _ ++ _ ++ (F.attach.map _) = _
  rw [h]
  simp [Function.comp_def]
  congr 1
  funext v
  simpa only [ne_eq,dite_not,List.map_flatMap] using OrderedNumericMarks_private_compiledVariableSigns F v

end ExplicitDivision.TheoremOne
