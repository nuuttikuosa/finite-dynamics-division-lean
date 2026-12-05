module

public import Mathlib
public import ExplicitDivision.CompilerEnumeration
public import ExplicitDivision.Section3Intervals
public import ExplicitDivision.Section33PrimeSearch

@[expose] public section

namespace ExplicitDivision.Compiler

open Section3 Section33
open scoped BigOperators

variable {n u g : ℕ}

instance (a : Addresses n u g) (v : Node u g) (l : Lit n) :
    Decidable (a.InCopy v l) := by
  unfold Addresses.InCopy Section3.Path
  infer_instance

instance (a : Addresses n u g) (v : Node u g) : Decidable (a.Active v) := by
  unfold Addresses.Active
  infer_instance

def primeTable (u g : ℕ) : Array ℕ :=
  (generatePrimeLabels (6 * g * u + 3)).toArray

/-- The palette is precomputed once during compilation. -/
def primeAt (primes : Array ℕ) (i : Axis g) (d : Fin (arity u i)) : ℕ :=
  primes[(labelIndex i d).val]?.getD 2

theorem primeAt_correct (i : Axis g) (d : Fin (arity u i)) :
    primeAt (primeTable u g) i d = labelPrime i d := by
  have h : (labelIndex i d).val < (generatePrimeLabels (6 * g * u + 3)).length := by
    simp [generatePrimeLabels]
  simp only [primeAt, primeTable, List.getElem?_toArray, List.getElem?_eq_getElem h, Option.getD_some]
  exact generatePrimeLabels_entry _ (labelIndex i d)

def CompilerWeights_private_optionLabel {D : ℕ} (G : PrimeGrid D) (j : Fin D) :
    Option ↑(G.groups j) ≃ ↑(insert 1 (G.groups j)) where
  toFun p := p.elim (G.unspecified j) (fun d => ⟨d.val, Finset.mem_insert_of_mem d.2⟩)
  invFun p := if h : p.val = 1 then none else
    some ⟨p.val, (Finset.mem_insert.mp p.2).resolve_left h⟩
  left_inv p := by
    cases p with
    | none => simp [PrimeGrid.unspecified]
    | some p => simp [G.group_label_ne_one p]
  right_inv p := by
    apply Subtype.ext
    dsimp only
    split
    · exact ‹p.val = 1›.symm
    · rfl

noncomputable def faceIso (a : Addresses n u g) : RawFace u g ≃ a.primeGrid.Face :=
  (axisNumber g).piCongr fun i =>
    (Equiv.optionCongr (gridDigit a.alphabet i)).trans (CompilerWeights_private_optionLabel a.primeGrid (axisNumber g i))

theorem enumerate_faces_length (a : Addresses n u g) :
    (rawFaceEnumeration u g).values.length = Fintype.card a.primeGrid.Face := by
  simpa [Enumeration.transport] using
    ((rawFaceEnumeration u g).transport (faceIso a)).length_univ

theorem faceIso_value (a : Addresses n u g) (f : RawFace u g) (i : Axis g) :
    (faceIso a f (axisNumber g i) : ℕ) = (f i).elim 1 (labelPrime i) := by
  simp only [faceIso, Equiv.piCongr_apply_apply, Equiv.trans_apply]
  cases h : f i with
  | none => rfl
  | some d => exact gridDigit_val a.alphabet i d

def rawLine (axis : Axis g) (base : Node u g) : RawFace u g :=
  fun i => if i = axis then none else some (get base i)

theorem rawLine_correct (a : Addresses n u g) (axis : Axis g) (base : Node u g) :
    faceIso a (rawLine axis base) = a.line axis base := by
  funext j
  obtain ⟨i, rfl⟩ := (axisNumber g).surjective j
  apply Subtype.ext
  rw [faceIso_value]
  by_cases hi : i = axis
  · subst i
    simpa [rawLine] using ((a.line_free axis axis base).mpr rfl).symm
  · rw [rawLine, if_neg hi, Option.elim_some, Addresses.line, PrimeGrid.erase,
      a.primeGrid.setLabel_other _ _ (fun h => hi ((axisNumber g).injective h))]
    exact (gridSite_val a.alphabet base i).symm

def digitLength (primes : Array ℕ) (f : RawFace u g) (i : Axis g) : ℕ :=
  (f i).elim 1 (primeAt primes i)

def faceLength (primes : Array ℕ) (f : RawFace u g) : ℕ :=
  ((axisEnumeration g).values.map (digitLength primes f)).prod

theorem faceLength_correct (a : Addresses n u g) (f : RawFace u g) :
    faceLength (primeTable u g) f = a.primeGrid.faceLength (faceIso a f) := by
  rw [faceLength, Enumeration.prod_univ, PrimeGrid.faceLength, ← (axisNumber g).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [faceIso_value]
  cases h : f i <;> simp [digitLength, h, primeAt_correct]

def freeCount (f : RawFace u g) : ℕ :=
  ((axisEnumeration g).values.map (fun i => if (f i).isNone then 1 else 0)).sum

theorem freeCount_correct (a : Addresses n u g) (f : RawFace u g) :
    freeCount f = a.primeGrid.freeCount (faceIso a f) := by
  classical
  rw [freeCount, Enumeration.sum_univ, PrimeGrid.freeCount]
  have h (i : Axis g) : (f i).isNone = true ↔ (faceIso a f (axisNumber g i) : ℕ) = 1 := by
    rw [faceIso_value]
    cases he : f i with
    | none => simp
    | some d => simp [(labelPrime_prime i d).ne_one]
  have he : ∑ i : Axis g, (if (f i).isNone then 1 else 0 : ℕ) =
      ∑ j : Fin (Dimension g), (if (faceIso a f j : ℕ) = 1 then 1 else 0 : ℕ) := by
    rw [← (axisNumber g).sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp only [h i]
  rw [he, ← Finset.sum_filter]
  simp

def localWeight (primes : Array ℕ) (f : RawFace u g) (v : Node u g) (i : Axis g) : ℕ :=
  match f i with
  | none => primeAt primes i (get v i)
  | some d => if d = get v i then 1 else 0

/-- Stop as soon as a fixed coordinate disagrees. -/
def weightProduct (factor : Axis g → ℕ) : List (Axis g) → ℕ
  | [] => 1
  | i :: is => let w := factor i
                if w = 0 then 0 else w * weightProduct factor is

theorem weightProduct_eq (factor : Axis g → ℕ) (axes : List (Axis g)) :
    weightProduct factor axes = (axes.map factor).prod := by
  induction axes with
  | nil => rfl
  | cons i is ih =>
    by_cases h : factor i = 0 <;> simp [weightProduct, h, ih]

def faceWeight (primes : Array ℕ) (f : RawFace u g) (v : Node u g) : ℕ :=
  weightProduct (localWeight primes f v) (axisEnumeration g).values

theorem faceWeight_correct (a : Addresses n u g) (f : RawFace u g) (v : Node u g) :
    faceWeight (primeTable u g) f v = a.primeGrid.faceWeight (faceIso a f) (a.site v) := by
  rw [faceWeight, weightProduct_eq, Enumeration.prod_univ, PrimeGrid.faceWeight, ← (axisNumber g).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [localWeight, PrimeGrid.localWeight, faceIso_value, Addresses.site, gridSite_val]
  cases h : f i
  · simp [primeAt_correct]
  · rename_i d
    simp [labelPrime_injective i |>.eq_iff, (labelPrime_prime i d).ne_one]

def activeNodes (a : Addresses n u g) : List (Node u g) :=
  (nodeEnumeration u g).values.filter (fun v => decide (a.Active v))

def fullWeight (primes : Array ℕ) (sites : List (Node u g)) (f : RawFace u g) : ℕ :=
  let axes := (axisEnumeration g).values
  (sites.map (fun v => weightProduct (localWeight primes f v) axes)).sum

theorem fullWeight_correct (a : Addresses n u g) (f : RawFace u g) :
    fullWeight (primeTable u g) (activeNodes a) f = a.fullWeight (faceIso a f) := by
  let e := faceIso a f
  unfold fullWeight activeNodes Addresses.fullWeight
  rw [← a.site.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [← Enumeration.sum_univ (nodeEnumeration u g)]
  let xs := (nodeEnumeration u g).values
  change ((xs.filter (fun v => decide (a.Active v))).map (faceWeight (primeTable u g) f)).sum =
    (xs.map (fun v => a.primeGrid.faceWeight e (a.site v) * a.capacity v)).sum
  induction xs with
  | nil => simp
  | cons v xs ih =>
    by_cases h : a.Active v
    · simp [h, a.capacity_on h, faceWeight_correct a f v, e, ih]
    · simp [h, a.capacity_off h, ih]

def axisProduct (primes : Array ℕ) (i : Axis g) : ℕ :=
  ((Enumeration.fin (arity u i)).values.map (primeAt primes i)).prod

theorem axisProduct_correct (a : Addresses n u g) (i : Axis g) :
    axisProduct (u := u) (primeTable u g) i = a.primeGrid.axisLength (axisNumber g i) := by
  rw [axisProduct, Enumeration.prod_univ]
  simp only [primeAt_correct]
  have h : a.primeGrid.groups (axisNumber g i) = primeGroup u i := by
    simp [Addresses.primeGrid, grid]
  unfold PrimeGrid.axisLength
  rw [h, primeGroup, Finset.prod_image (fun _ _ _ _ e => labelPrime_injective i e)]

end ExplicitDivision.Compiler
