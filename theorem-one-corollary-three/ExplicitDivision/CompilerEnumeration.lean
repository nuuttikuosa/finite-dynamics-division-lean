module

public import Mathlib
public import ExplicitDivision.Section3Grid

@[expose] public section

namespace ExplicitDivision.Compiler

open Section3
open scoped BigOperators

/-- An executable list of every element of a finite type, once each. -/
structure Enumeration (α : Type*) where
  values : List α
  nodup : values.Nodup
  complete : ∀ x, x ∈ values

namespace Enumeration

variable {α β : Type*}

def transport (E : Enumeration α) (e : α ≃ β) : Enumeration β where
  values := E.values.map e
  nodup := E.nodup.map e.injective
  complete x := List.mem_map.mpr ⟨e.symm x, E.complete _, e.apply_symm_apply x⟩

def fin (n : ℕ) : Enumeration (Fin n) where
  values := List.finRange n
  nodup := List.nodup_finRange n
  complete _ := by simp

def bool : Enumeration Bool where
  values := [false, true]
  nodup := by decide
  complete x := by cases x <;> simp

def option (E : Enumeration α) : Enumeration (Option α) where
  values := none :: E.values.map some
  nodup := List.nodup_cons.mpr ⟨by simp, E.nodup.map (Option.some_injective _)⟩
  complete x := by cases x <;> simp [E.complete]

def product (E : Enumeration α) (F : Enumeration β) : Enumeration (α × β) where
  values := E.values.product F.values
  nodup := E.nodup.product F.nodup
  complete _ := List.mem_product.mpr ⟨E.complete _, F.complete _⟩

@[noinline, nospecialize] def CompilerEnumeration_private_prependChoices {n : ℕ} {T : Fin (n + 1) → Type*}
    (heads : List (T 0)) (tails : List (∀ i : Fin n, T i.succ)) : List (∀ i, T i) :=
  heads.flatMap fun x => tails.map (Fin.cons x)

@[nospecialize] def finFunctions : (n : ℕ) → (T : Fin n → Type*) →
    (∀ i, Enumeration (T i)) → Enumeration (∀ i, T i)
  | 0, _, _ => {
    values := [fun i => Fin.elim0 i]
    nodup := by simp
    complete f := List.mem_singleton.mpr (funext fun i => Fin.elim0 i) }
  | n + 1, T, E => by
    let tail := finFunctions n (fun i => T i.succ) (fun i => E i.succ)
    refine ⟨CompilerEnumeration_private_prependChoices (E 0).values tail.values, ?_, ?_⟩
    · unfold CompilerEnumeration_private_prependChoices
      apply List.nodup_flatMap.mpr
      refine ⟨?_, ?_⟩
      · intro x _
        apply tail.nodup.map
        intro a b h
        funext i
        exact congrFun h i.succ
      · apply (E 0).nodup.imp
        intro x y hxy f hx hy
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
        obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
        exact hxy (by simpa using congrFun (ha.trans hb.symm) 0)
    · intro f
      unfold CompilerEnumeration_private_prependChoices
      exact List.mem_flatMap.mpr ⟨f 0, (E 0).complete _, List.mem_map.mpr
        ⟨Fin.tail f, tail.complete _, Fin.cons_self_tail f⟩⟩

theorem perm_univ [Fintype α] (E : Enumeration α) :
    E.values.Perm (Finset.univ : Finset α).toList := by
  apply (List.perm_ext_iff_of_nodup E.nodup (Finset.nodup_toList _)).mpr
  intro x
  simp [E.complete]

theorem length_univ [Fintype α] (E : Enumeration α) :
    E.values.length = Fintype.card α := by
  simpa using E.perm_univ.length_eq

theorem sum_univ [Fintype α] {R : Type*} [AddCommMonoid R] (E : Enumeration α) (f : α → R) :
    (E.values.map f).sum = ∑ x, f x := by
  rw [((E.perm_univ).map f).sum_eq]
  change ((↑((Finset.univ : Finset α).val.toList.map f) : Multiset R)).sum =
    ((Finset.univ : Finset α).val.map f).sum
  rw [← Multiset.map_coe, Multiset.coe_toList]

theorem prod_univ [Fintype α] {R : Type*} [CommMonoid R] (E : Enumeration α) (f : α → R) :
    (E.values.map f).prod = ∏ x, f x := by
  rw [((E.perm_univ).map f).prod_eq]
  change ((↑((Finset.univ : Finset α).val.toList.map f) : Multiset R)).prod =
    ((Finset.univ : Finset α).val.map f).prod
  rw [← Multiset.map_coe, Multiset.coe_toList]

end Enumeration

def axisEnumeration (g : ℕ) : Enumeration (Axis g) :=
  (Enumeration.fin (Dimension g)).transport (axisNumber g).symm

/-- Unspecified coordinates are represented by `none`. -/
abbrev RawFace (u g : ℕ) := (i : Axis g) → Option (Fin (arity u i))

def rawFaceEnumeration (u g : ℕ) : Enumeration (RawFace u g) :=
  (Enumeration.finFunctions (Dimension g) _ (fun j =>
    (Enumeration.fin (arity u ((axisNumber g).symm j))).option)).transport
      (Equiv.piCongrLeft' (fun i => Option (Fin (arity u i))) (axisNumber g)).symm

def nodeEnumeration (u g : ℕ) : Enumeration (Node u g) :=
  (Enumeration.finFunctions (Dimension g) _ (fun j =>
    Enumeration.fin (arity u ((axisNumber g).symm j)))).transport
      ((Equiv.piCongrLeft' (fun i => Fin (arity u i)) (axisNumber g)).symm.trans
        (nodeEquiv u g).symm)

end ExplicitDivision.Compiler
