module

public import Mathlib
public import ExplicitDivision.Section3Reduction

@[expose] public section

namespace ExplicitDivision.Section3

open FinitePermutation

/-- Renaming finite variable labels preserves the original literal order in
each clause, as well as repetitions and explicitly listed unused variables. -/
def relabel {V : Type*} {n : ℕ} (e : V ≃ Fin n) (F : List (List (V × Bool))) : Formula n :=
  F.map (List.map fun l => (e l.1, l.2))

def NamedSat {V : Type*} (F : List (List (V × Bool))) (b : V → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, (if l.2 then b l.1 else !(b l.1)) = true

theorem relabel_width {V : Type*} {n : ℕ} (e : V ≃ Fin n) {F : List (List (V × Bool))}
    (hw : ∀ c ∈ F, c.length ≤ 3) : WidthThree (relabel e F) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa using hw d hd

theorem relabel_sat {V : Type*} {n : ℕ} (e : V ≃ Fin n) (F : List (List (V × Bool))) (b : V → Bool) :
    Satisfies (relabel e F) (b ∘ e.symm) ↔ NamedSat F b := by
  constructor
  · intro h c hc
    have hm : c.map (fun l : V × Bool => (e l.1, l.2)) ∈ relabel e F := List.mem_map_of_mem hc
    obtain ⟨l, hl, hread⟩ := h _ hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact ⟨k, hk, by simpa [reads, Function.comp_def] using hread⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k, hk, he⟩ := h d hd
    exact ⟨(e k.1, k.2), List.mem_map_of_mem hk,
      by simpa [reads, Function.comp_def] using he⟩

def relabelAssignments {V : Type*} {n : ℕ} (e : V ≃ Fin n) (F : List (List (V × Bool))) :
    {b : V → Bool // NamedSat F b} ≃ {b : Assignment n // Satisfies (relabel e F) b} where
  toFun b := ⟨b.1 ∘ e.symm, (relabel_sat e F b.1).mpr b.2⟩
  invFun b := ⟨b.1 ∘ e, (relabel_sat e F _).mp (by simpa [Function.comp_def] using b.2)⟩
  left_inv b := Subtype.ext (funext fun v => by simp)
  right_inv b := Subtype.ext (funext fun v => by simp)

/-- The finite set of variable names may be given before renaming. -/
noncomputable def namedSatQuotientEquiv {V : Type*} [Fintype V] (F : List (List (V × Bool)))
    (hw : ∀ c ∈ F, c.length ≤ 3) :
    {b : V → Bool // NamedSat F b} ≃
      QuotientClasses (reduce (relabel (Fintype.equivFin V) F)).A
        (reduce (relabel (Fintype.equivFin V) F)).B :=
  (relabelAssignments (Fintype.equivFin V) F).trans
    (satQuotientEquiv _ (relabel_width _ hw))

theorem quotient_class_count {n : ℕ} (F : Formula n) (hw : WidthThree F) :
    Nat.card (QuotientClasses (reduce F).A (reduce F).B) =
      Nat.card {b : Assignment n // Satisfies F b} :=
  Nat.card_congr (satQuotientEquiv F hw).symm

/-- An arbitrary finite quotient map has exactly one corresponding satisfying
assignment. The witness agrees with the quotient map up to conjugacy. -/
theorem arbitrary_quotient_unique_assignment {n : ℕ} (F : Formula n) (hw : WidthThree F)
    {S : Type*} [Finite S] (f : S → S)
    (e : (reduce F).A.State × S ≃ (reduce F).B.State)
    (he : ∀ p : (reduce F).A.State × S,
      e ((reduce F).A.next p.1, f p.2) = (reduce F).B.next (e p)) :
    ∃! b : {b : Assignment n // Satisfies F b},
      ∃ P : FinitePermutation, classOf P = (satQuotientEquiv F hw b).val ∧
        ∃ k : S ≃ P.State, ∀ s, k (f s) = P.next (k s) := by
  let R := reduce F
  letI := Fintype.ofFinite S
  let r := Fintype.equivFin S
  let fPerm := Equiv.ofBijective f (resulting_map_bijective F f e he)
  let Q : FinitePermutation := ⟨_, (r.symm.trans fPerm).trans r⟩
  have hr (q : Q.State) : r.symm (Q.next q) = f (r.symm q) := r.symm_apply_apply _
  have hQr (s : S) : Q.next (r s) = r (f s) := by
    apply r.symm.injective
    rw [hr, r.symm_apply_apply, r.symm_apply_apply]
  let prodIso : Iso (R.A.prod Q) R.B :=
    ⟨((Equiv.refl R.A.State).prodCongr r.symm).trans e, fun p => by
      change e (R.A.next p.1, r.symm (Q.next p.2)) = R.B.next (e (p.1, r.symm p.2))
      rw [hr]
      exact he (p.1, r.symm p.2)⟩
  let C : QuotientClasses R.A R.B := ⟨classOf Q,
    (classProduct_classOf _ _).trans ((classOf_eq_iff _ _).mpr ⟨prodIso⟩)⟩
  let H := satQuotientEquiv F hw
  refine ⟨H.symm C, ⟨Q, ?_, r, fun s => (hQr s).symm⟩, ?_⟩
  · change classOf Q = (H (H.symm C)).val
    rw [H.apply_symm_apply]
  · rintro b ⟨P, hP, k, hk⟩
    let eqv : Iso Q P := ⟨r.symm.trans k, fun q => by
      change k (r.symm (Q.next q)) = P.next (k (r.symm q))
      rw [hr]
      exact hk _⟩
    have hPQ : classOf P = classOf Q := (classOf_eq_iff _ _).mpr ⟨eqv.symm⟩
    apply H.injective
    rw [H.apply_symm_apply]
    apply Subtype.ext
    exact hP.symm.trans hPQ

end ExplicitDivision.Section3
