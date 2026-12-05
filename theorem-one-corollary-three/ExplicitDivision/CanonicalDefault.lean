module

public import Mathlib
public import ExplicitDivision.DefaultFaceBounds
public import ExplicitDivision.ActiveSiteCode

/-! The numerical site records carry exactly the capacity predicate
and coordinate factors of the canonical compiler. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler

def canonicalSiteActive (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) : Bool := by
  haveI : Decidable (∀ j, Section3.Path (v.2 j)) := by unfold Section3.Path; infer_instance
  exact decide ((∀ j, Section3.Path (v.2 j)) ∧ (∀ j, (v.2 (v.1,j)).1 = (v.2 (v.1,j)).2) ∧
      encodeDigits (alphabetSize n) (siteOwnDigits n v) < 2*n)

def canonicalWeightRows {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    List (Bool × List CopySlot) :=
  let p := primeTable (alphabetSize n) (digitCount n)
  (nodeEnumeration (alphabetSize n) (digitCount n)).values.map fun v =>
    (canonicalSiteActive n v,faceWeightRecords p f v)

theorem CanonicalDefault_private_sum_active_eq {α : Type} (vs : List α) (test : α → Bool) (w : α → ℕ) :
    (vs.map fun v => if test v then w v else 0).sum = ((vs.filter test).map w).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h : test v <;> simp [h,ih]

theorem canonicalSiteActive_iff (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    canonicalSiteActive n v = true ↔ (standardAddresses n).Active v := by
  rw [standardSite_active_code]
  simp only [canonicalSiteActive,decide_eq_true_iff]

theorem canonicalWeightRows_sum {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    ((canonicalWeightRows f).map activeWeight).sum =
      fullWeight (primeTable (alphabetSize n) (digitCount n)) (activeNodes (standardAddresses n)) f := by
  let a := standardAddresses n
  let p := primeTable (alphabetSize n) (digitCount n)
  let vs := (nodeEnumeration (alphabetSize n) (digitCount n)).values
  have h (v : Node (alphabetSize n) (digitCount n)) :
      activeWeight (canonicalSiteActive n v,faceWeightRecords p f v) =
        if canonicalSiteActive n v then faceWeight p f v else 0 := by
    rw [activeWeight,faceWeightRecords_product]
  have he : vs.filter (canonicalSiteActive n) = activeNodes a := by
    unfold activeNodes
    apply List.filter_congr
    intro v hv
    apply Bool.eq_iff_iff.mpr
    simpa [a] using canonicalSiteActive_iff n v
  unfold canonicalWeightRows
  rw [List.map_map]
  change (vs.map fun v => activeWeight (canonicalSiteActive n v,faceWeightRecords p f v)).sum =
    fullWeight p (activeNodes a) f
  rw [List.map_congr_left (fun v _ => h v),CanonicalDefault_private_sum_active_eq,he]
  rfl

theorem canonicalWeightRows_sum_le {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n)) :
    ((canonicalWeightRows f).map activeWeight).sum ≤ scale n^98 := by
  rw [canonicalWeightRows_sum,fullWeight_correct (standardAddresses n) f]
  exact fullWeight_le n _

theorem CanonicalDefault_private_product_le_siteLength (xs : List CopySlot) (h : ∀ x ∈ xs, 0 < x.2.2) :
    (xs.map coordinateWeight).prod ≤ (xs.map fun x => x.2.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : coordinateWeight x ≤ x.2.2 := by
      have hpos := h x (List.mem_cons_self)
      unfold coordinateWeight
      split
      · exact le_rfl
      · split <;> omega
    exact Nat.mul_le_mul hx (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem canonicalWeightRows_reserve {n : ℕ} (f : RawFace (alphabetSize n) (digitCount n))
    (i : ℕ) (hi : i < (canonicalWeightRows f).length) :
    (((canonicalWeightRows f).take i).map activeWeight).sum +
      ((canonicalWeightRows f)[i].2.map coordinateWeight).prod ≤ scale n^99 := by
  let rows := canonicalWeightRows f
  let p := primeTable (alphabetSize n) (digitCount n)
  let a := standardAddresses n
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (show rows[i] ∈ rows from List.getElem_mem hi)
  let e : RawFace (alphabetSize n) (digitCount n) := fun j => some (get v j)
  have hr : rows[i].2 = faceWeightRecords p f v := congrArg Prod.snd he.symm
  have hp : ∀ x ∈ faceWeightRecords p f v, 0 < x.2.2 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    change 0 < primeAt p j (get v j)
    rw [show primeAt p j (get v j) = labelPrime j (get v j) from primeAt_correct _ _]
    exact (labelPrime_prime _ _).pos
  have hlen : ((faceWeightRecords p f v).map fun x => x.2.2).prod = (standardGrid n).faceLength (faceIso a e) := by
    rw [← show faceLength p e = (standardGrid n).faceLength (faceIso a e) from faceLength_correct a e]
    simp only [faceWeightRecords,faceLength,List.map_map,Function.comp_def]
    rfl
  have hterm : (rows[i].2.map coordinateWeight).prod ≤ scale n^84 := by
    rw [hr]
    exact (CanonicalDefault_private_product_le_siteLength _ hp).trans (hlen.trans_le (face_length_le n _))
  have hpref : ((rows.take i).map activeWeight).sum ≤ (rows.map activeWeight).sum := by
    conv_rhs => rw [← List.take_append_drop i rows]
    rw [List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  have hsum : ((rows.take i).map activeWeight).sum ≤ scale n^98 :=
    hpref.trans (canonicalWeightRows_sum_le f)
  have hterm' := hterm.trans (Nat.pow_le_pow_right (by have := scale_ge_two n; omega) (by decide : 84 ≤ 98))
  change ((rows.take i).map activeWeight).sum + (rows[i].2.map coordinateWeight).prod ≤ _
  calc
    _ ≤ 2 * scale n^98 := by omega
    _ ≤ scale n * scale n^98 := Nat.mul_le_mul_right _ (scale_ge_two n)
    _ = _ := (pow_succ' _ 98).symm

end ExplicitDivision.TheoremOne
