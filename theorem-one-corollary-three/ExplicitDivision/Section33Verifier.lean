module

public import Mathlib
public import ExplicitDivision.Section33Tables

/-! A Boolean certificate checker for the general successor-table language. -/

@[expose] public section

namespace ExplicitDivision.Section33

namespace SuccessorTable

abbrev size (T : SuccessorTable) := T.rows.length

def Divides (A B : SuccessorTable) : Prop := ∃ X : SuccessorTable, A.ProductIso X B

def proposed (A X : SuccessorTable) (image : List ℕ) (p : A.State × X.State) : ℕ :=
  image[(finProdFinEquiv p).val]?.getD 0

def Checks (A B X : SuccessorTable) (image : List ℕ) : Prop :=
  A.size * X.size = B.size ∧ image.length = B.size ∧
  (∀ p : A.State × X.State, A.proposed X image p < B.size) ∧
  (∀ p q : A.State × X.State, A.proposed X image p = A.proposed X image q → p = q) ∧
  (∀ p : A.State × X.State,
    A.proposed X image (A.next p.1, X.next p.2) = B.rows[A.proposed X image p]?.getD 0)

def verify (A B X : SuccessorTable) (image : List ℕ) : Bool :=
  @decide (A.Checks B X image) (by unfold Checks; infer_instance)

theorem verify_iff (A B X : SuccessorTable) (image : List ℕ) :
    A.verify B X image = true ↔ A.Checks B X image := by simp [verify]

theorem verify_sound {A B X : SuccessorTable} {image : List ℕ}
    (h : A.verify B X image = true) : A.ProductIso X B := by
  obtain ⟨hcard, _, hbound, hinj, hcom⟩ := (A.verify_iff B X image).mp h
  let f (p : A.State × X.State) : B.State := ⟨A.proposed X image p, hbound p⟩
  have hf : Function.Injective f := fun p q he => hinj p q (congrArg Fin.val he)
  let e₀ : A.State × X.State ≃ B.State := finProdFinEquiv.trans (finCongr hcard)
  have hs : Function.Surjective (f ∘ e₀.symm) :=
    Finite.injective_iff_surjective.mp (hf.comp e₀.symm.injective)
  let e := Equiv.ofBijective f ⟨hf, fun y => by
    obtain ⟨x, hx⟩ := hs y
    exact ⟨e₀.symm x, hx⟩⟩
  refine ⟨e, fun p => Fin.ext ?_⟩
  change A.proposed X image (A.next p.1, X.next p.2) = B.rows[A.proposed X image p]'(hbound p)
  simpa only [List.getElem?_eq_getElem (hbound p), Option.getD_some] using hcom p

theorem verify_complete {A B X : SuccessorTable}
    (h : A.ProductIso X B) :
    ∃ image : List ℕ, A.verify B X image = true ∧ ∀ i ∈ image, i < B.size := by
  obtain ⟨e, he⟩ := h
  have hcard : A.size * X.size = B.size := by simpa [State] using Fintype.card_congr e
  let f : A.State × X.State ≃ Fin B.size := finProdFinEquiv.trans (finCongr hcard)
  let image := List.ofFn (fun i : Fin B.size => (e (f.symm i)).val)
  have hf (p : A.State × X.State) : A.proposed X image p = (e p).val := by
    have hi : (finProdFinEquiv p).val < B.size := by
      rw [← hcard]
      exact (finProdFinEquiv p).isLt
    have h' : (f p).val = (finProdFinEquiv p).val := rfl
    unfold proposed
    rw [← h', List.getElem?_eq_getElem (by simp [image])]
    simp [image]
  refine ⟨image, (A.verify_iff B X image).mpr ?_, ?_⟩
  · refine ⟨hcard, List.length_ofFn, fun p => (hf p).symm ▸ (e p).isLt, ?_, ?_⟩
    · intro p q hh
      rw [hf, hf] at hh
      exact e.injective (Fin.ext hh)
    · intro p
      rw [hf, hf, he]
      simp [next]
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact (e (f.symm i)).isLt

theorem divides_iff_verify (A B : SuccessorTable) :
    A.Divides B ↔ ∃ (X : SuccessorTable) (image : List ℕ), A.verify B X image = true := by
  constructor
  · rintro ⟨X, h⟩
    obtain ⟨image, hi, _⟩ := verify_complete h
    exact ⟨X, image, hi⟩
  · rintro ⟨X, image, h⟩
    exact ⟨X, verify_sound h⟩

/-- An elementary count of the bits in a unary-delimited list of integers.
Unary witnesses suffice here because every label is below the table size. -/
def unaryBits (xs : List ℕ) : List Bool :=
  xs.flatMap (fun n => List.replicate n false ++ [true])

theorem unaryBits_length_le (xs : List ℕ) (b : ℕ) (hb : ∀ i ∈ xs, i < b) :
    (unaryBits xs).length ≤ xs.length * b := by
  induction xs with
  | nil => simp [unaryBits]
  | cons x xs ih =>
    have hx : x < b := hb x (by simp)
    have hxs := ih (fun i hi => hb i (by simp [hi]))
    simp only [unaryBits, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_nil, List.length_cons, Nat.succ_mul] at hxs ⊢
    omega

theorem divides_iff_bounded_certificate (A B : SuccessorTable) (ha : 0 < A.size) :
    A.Divides B ↔ ∃ (X : SuccessorTable) (image : List ℕ),
      A.verify B X image = true ∧
      (unaryBits (X.rows ++ image)).length ≤ 2 * B.size ^ 2 := by
  constructor
  · rintro ⟨X, h⟩
    obtain ⟨image, hv, hi⟩ := verify_complete h
    obtain ⟨hcard, himg, _⟩ := (A.verify_iff B X image).mp hv
    have hx : X.size ≤ B.size := by
      rw [← hcard]
      exact Nat.le_mul_of_pos_left _ ha
    have hr : ∀ j ∈ X.rows, j < B.size := by
      intro j hj
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hj
      exact (X.inRange ⟨i, hi'⟩).trans_le hx
    refine ⟨X, image, hv, ?_⟩
    calc
      _ ≤ (X.rows ++ image).length * B.size :=
        unaryBits_length_le _ _ (fun j hj => (List.mem_append.mp hj).elim (hr j) (hi j))
      _ ≤ (2 * B.size) * B.size := by
        apply Nat.mul_le_mul_right
        simp only [List.length_append, himg]
        change X.size + B.size ≤ 2 * B.size
        omega
      _ = 2 * B.size ^ 2 := by ring
  · rintro ⟨X, image, h, _⟩
    exact ⟨X, verify_sound h⟩

end SuccessorTable
end ExplicitDivision.Section33
