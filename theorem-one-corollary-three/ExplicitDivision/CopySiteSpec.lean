module

public import Mathlib
public import ExplicitDivision.CopyParentDigits
public import ExplicitDivision.OrderedNumericMarks

/-! Express the copying prefix as a scan of all site records. Each active
non-root site contributes exactly one mark because its literal is unique. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses Compiler

def copyMarksAtSite {n : ℕ} (F : List (Triple n)) (v : Node (alphabetSize n) (digitCount n)) :
    List NumericMark :=
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  ((Enumeration.fin n).product Enumeration.bool).values.filterMap fun l =>
    if hc : a.InCopy v l then
      if hr : v ≠ a.root v.1 l then
        some (numericMark (computeMark a p (activeNodes a) (.copy v l hc hr : a.Instruction F)))
      else none
    else none

theorem filterMap_none_of {α β : Type} (ls : List α) (f : α → Option β)
    (h : ∀ l ∈ ls, f l = none) : ls.filterMap f = [] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp),ih (fun l hl => h l (by simp [hl]))]

theorem filterMap_once {α β : Type} [DecidableEq α] (ls : List α)
    (l : α) (x : β) (hm : l ∈ ls) (hn : ls.Nodup) :
    ls.filterMap (fun j => if j = l then some x else none) = [x] := by
  induction ls with
  | nil => simp at hm
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    by_cases h : y = l
    · subst y
      have hz : ys.filterMap (fun j => if j = l then some x else none) = [] :=
        filterMap_none_of ys (fun j => if j = l then some x else none) (by
          intro j hj
          exact if_neg (fun (e : j = l) => hn.1 (e ▸ hj)))
      simp [hz]
    · have h' : l ∈ ys := by simpa [List.mem_cons,Ne.symm h] using hm
      simp [h,ih h' hn.2]

theorem copyMarksAtSite_inactive {n : ℕ} (F : List (Triple n))
    (v : Node (alphabetSize n) (digitCount n))
    (h : ¬(standardAddresses n).Active v) : copyMarksAtSite F v = [] := by
  unfold copyMarksAtSite
  apply filterMap_none_of
  intro l _
  have hn : ¬(standardAddresses n).InCopy v l := fun hv => h ⟨l,hv⟩
  simp [hn]

theorem copyMarksAtSite_root {n : ℕ} (F : List (Triple n))
    (v : Node (alphabetSize n) (digitCount n)) (l : Lit n)
    (hc : (standardAddresses n).InCopy v l) (hr : v = (standardAddresses n).root v.1 l) :
    copyMarksAtSite F v = [] := by
  unfold copyMarksAtSite
  apply filterMap_none_of
  intro j hj
  by_cases hn : (standardAddresses n).InCopy v j
  · have he := (standardAddresses n).copy_unique hn hc
    subst j
    simp only [dif_pos hc,dif_neg (not_not_intro hr)]
  · simp [hn]

theorem copyMarksAtSite_nonroot {n : ℕ} (F : List (Triple n))
    (v : Node (alphabetSize n) (digitCount n)) (l : Lit n)
    (hc : (standardAddresses n).InCopy v l) (hr : v ≠ (standardAddresses n).root v.1 l) :
    let a := standardAddresses n
    copyMarksAtSite F v = [numericMark (computeMark a (primeTable (alphabetSize n) (digitCount n))
      (activeNodes a) (.copy v l hc hr : a.Instruction F))] := by
  intro a
  let m := numericMark (computeMark a (primeTable (alphabetSize n) (digitCount n))
      (activeNodes a) (.copy v l hc hr : a.Instruction F))
  let en := (Enumeration.fin n).product Enumeration.bool
  have hh (j : Lit n) :
      (if hn : a.InCopy v j then
        if hq : v ≠ a.root v.1 j then
          some (numericMark (computeMark a (primeTable (alphabetSize n) (digitCount n))
            (activeNodes a) (.copy v j hn hq : a.Instruction F))) else none else none) =
      if j = l then some m else none := by
    by_cases he : j = l
    · subst j
      simp [a,m,hc,hr]
    · have hn : ¬a.InCopy v j := fun hv => he (a.copy_unique hv hc)
      simp [he,hn]
  change en.values.filterMap (fun j =>
    if hn : a.InCopy v j then
      if hq : v ≠ a.root v.1 j then
        some (numericMark (computeMark a (primeTable (alphabetSize n) (digitCount n))
          (activeNodes a) (.copy v j hn hq : a.Instruction F))) else none else none) = [m]
  simp only [hh]
  exact filterMap_once en.values l m (en.complete l) en.nodup

theorem compilerCopyMarks_scan_sites {n : ℕ} (F : List (Triple n)) :
    compilerCopyMarks F =
      (nodeEnumeration (alphabetSize n) (digitCount n)).values.flatMap (copyMarksAtSite F) := by
  let a := standardAddresses n
  let vs := (nodeEnumeration (alphabetSize n) (digitCount n)).values
  change (activeNodes a).flatMap (copyMarksAtSite F) = vs.flatMap (copyMarksAtSite F)
  change (vs.filter fun v => decide (a.Active v)).flatMap (copyMarksAtSite F) = _
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : a.Active v
    · simp [h,ih]
    · simp [h,ih,copyMarksAtSite_inactive F v h]

end ExplicitDivision.TheoremOne
