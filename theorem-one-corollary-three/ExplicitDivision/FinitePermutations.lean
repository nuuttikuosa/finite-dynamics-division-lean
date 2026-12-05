module

public import Mathlib
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Quotient

/-! Finite permutations and coordinates along their cycles. -/

@[expose] public section

namespace ExplicitDivision

structure FinitePermutation where
  State : Type
  [finiteState : Finite State]
  next : Equiv.Perm State

attribute [instance] FinitePermutation.finiteState

namespace FinitePermutation

structure Iso (P Q : FinitePermutation) where
  equiv : P.State ≃ Q.State
  commute : ∀ a, equiv (P.next a) = Q.next (equiv a)

def Iso.refl (P : FinitePermutation) : Iso P P := ⟨Equiv.refl _, fun _ => rfl⟩

def Iso.symm {P Q : FinitePermutation} (e : Iso P Q) : Iso Q P where
  equiv := e.equiv.symm
  commute y := by simpa using congrArg e.equiv.symm (e.commute (e.equiv.symm y)).symm

def Iso.trans {P Q S : FinitePermutation} (e : Iso P Q) (f : Iso Q S) : Iso P S where
  equiv := e.equiv.trans f.equiv
  commute a := by simp [e.commute, f.commute]

def prod (P Q : FinitePermutation) : FinitePermutation :=
  ⟨P.State × Q.State, P.next.prodCongr Q.next⟩

def Iso.prod {P P' Q Q' : FinitePermutation} (e : Iso P P') (f : Iso Q Q') :
    Iso (P.prod Q) (P'.prod Q') where
  equiv := e.equiv.prodCongr f.equiv
  commute v := by
    change (e.equiv (P.next v.1), f.equiv (Q.next v.2)) =
      (P'.next (e.equiv v.1), Q'.next (f.equiv v.2))
    rw [e.commute, f.commute]

/-- Take one cyclic permutation of length l(i) for each index i. -/
def family {ι : Type} [Finite ι] (l : ι → ℕ) : FinitePermutation :=
  ⟨Σ i, Fin (l i), Equiv.sigmaCongrRight (fun i => finRotate (l i))⟩

theorem family_next {ι : Type} [Finite ι] (l : ι → ℕ) (i : ι) (x : Fin (l i)) :
    (family l).next ⟨i, x⟩ = ⟨i, finRotate (l i) x⟩ := rfl

theorem family_pow {ι : Type} [Finite ι] (l : ι → ℕ) (m : ℕ) (i : ι) (x : Fin (l i)) :
    ((family l).next ^ m) ⟨i, x⟩ = ⟨i, (finRotate (l i) ^ m) x⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, family_next]; rfl

theorem FinitePermutations_private_finRotate_val_mod {d : ℕ} (a : Fin d) :
    (finRotate d a).val = (a.val + 1) % d := by
  cases d
  · exact Fin.elim0 a
  · simp [Fin.add_def, Nat.add_mod_mod]

theorem finRotate_cycleOn (d : ℕ) : (finRotate d).IsCycleOn Set.univ := by
  by_cases hd : 2 ≤ d
  · have h := (isCycle_finRotate_of_le hd).isCycleOn
    have hs := support_finRotate_of_le hd
    have he : {x : Fin d | finRotate d x ≠ x} = Set.univ := by
      ext x
      have hx : x ∈ (finRotate d).support := by rw [hs]; exact Finset.mem_univ x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Equiv.Perm.mem_support.mp hx
    rwa [he] at h
  · have h : d ≤ 1 := by omega
    haveI : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr h
    exact Equiv.Perm.isCycleOn_of_subsingleton _ _

theorem finRotate_pow_fixed {d : ℕ} (a : Fin d) (m : ℕ) :
    (finRotate d ^ m) a = a ↔ d ∣ m := by
  have h : (finRotate d).IsCycleOn (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)) := by
    simpa using finRotate_cycleOn d
  simpa using h.pow_apply_eq (Finset.mem_univ a) (n := m)

abbrev Orbit (P : FinitePermutation) := Quotient (Equiv.Perm.SameCycle.setoid P.next)

def orbitOf (P : FinitePermutation) (x : P.State) : P.Orbit :=
  Quotient.mk _ x

@[simp] theorem orbitOf_next (P : FinitePermutation) (x : P.State) :
    P.orbitOf (P.next x) = P.orbitOf x := by
  exact Quotient.sound ((Equiv.Perm.SameCycle.refl P.next x).apply_left)

noncomputable def orbitStates (P : FinitePermutation) (q : P.Orbit) : Finset P.State := by
  classical
  letI := Fintype.ofFinite P.State
  exact Finset.univ.filter fun x => P.orbitOf x = q

@[simp] theorem mem_orbitStates {P : FinitePermutation} {q : P.Orbit} {x : P.State} :
    x ∈ P.orbitStates q ↔ P.orbitOf x = q := by
  classical
  simp [orbitStates]

theorem orbit_isCycle (P : FinitePermutation) (q : P.Orbit) :
    P.next.IsCycleOn (P.orbitStates q : Set P.State) := by
  refine ⟨P.next.bijOn (fun x => ?_), fun x hx y hy => ?_⟩
  · simp
  · have h : P.orbitOf x = P.orbitOf y := (mem_orbitStates.mp hx).trans (mem_orbitStates.mp hy).symm
    exact Quotient.exact h

noncomputable def orbitLength (P : FinitePermutation) (q : P.Orbit) : ℕ :=
  (P.orbitStates q).card

theorem orbitLength_pos (P : FinitePermutation) (q : P.Orbit) : 0 < P.orbitLength q := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  exact Finset.card_pos.mpr ⟨a, mem_orbitStates.mpr ha⟩

theorem FinitePermutations_private_cycleCoordinate_bijective (P : FinitePermutation) (q : P.Orbit)
    (a : P.orbitStates q) :
    Function.Bijective (fun i : Fin (P.orbitLength q) =>
      (⟨(P.next ^ i.val) a.val, (P.orbit_isCycle q).1.mapsTo.perm_pow _ a.2⟩ :
        P.orbitStates q)) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have hmod := ((P.orbit_isCycle q).pow_apply_eq_pow_apply a.2).mp (congrArg Subtype.val h)
    change i.val % P.orbitLength q = j.val % P.orbitLength q at hmod
    exact (Nat.mod_eq_of_lt i.isLt).symm.trans (hmod.trans (Nat.mod_eq_of_lt j.isLt))
  · intro x
    obtain ⟨m, hm, he⟩ := (P.orbit_isCycle q).exists_pow_eq a.2 x.2
    exact ⟨⟨m, hm⟩, Subtype.ext he⟩

noncomputable def FinitePermutations_private_orbitStart (P : FinitePermutation) (q : P.Orbit) :
    P.orbitStates q :=
  ⟨q.out, mem_orbitStates.mpr (Quotient.out_eq q)⟩

noncomputable def FinitePermutations_private_orbitCoords (P : FinitePermutation) (q : P.Orbit) :
    Fin (P.orbitLength q) ≃ P.orbitStates q :=
  Equiv.ofBijective _ (FinitePermutations_private_cycleCoordinate_bijective P q (FinitePermutations_private_orbitStart P q))

theorem FinitePermutations_private_orbitCoords_next (P : FinitePermutation) (q : P.Orbit)
    (i : Fin (P.orbitLength q)) :
    (P.FinitePermutations_private_orbitCoords q (finRotate (P.orbitLength q) i)).val =
      P.next ((P.FinitePermutations_private_orbitCoords q i).val) := by
  let a := P.FinitePermutations_private_orbitStart q
  change (P.next ^ (finRotate (P.orbitLength q) i).val) a.val = P.next ((P.next ^ i.val) a.val)
  rw [← Equiv.Perm.mul_apply, ← pow_succ', FinitePermutations_private_finRotate_val_mod]
  exact ((P.orbit_isCycle q).pow_apply_eq_pow_apply a.2).mpr (Nat.mod_modEq _ _)

noncomputable def FinitePermutations_private_orbitFiber (P : FinitePermutation) (q : P.Orbit) :
    ↥(P.orbitStates q) ≃ {x // P.orbitOf x = q} :=
  Equiv.subtypeEquivRight fun _ => mem_orbitStates

/-- Every finite permutation is isomorphic to its disjoint family of cycles. -/
noncomputable def decomposition (P : FinitePermutation) : Iso (family P.orbitLength) P where
  equiv := (Equiv.sigmaCongrRight (fun q => (P.FinitePermutations_private_orbitCoords q).trans (P.FinitePermutations_private_orbitFiber q))).trans
    (Equiv.sigmaFiberEquiv P.orbitOf)
  commute v := P.FinitePermutations_private_orbitCoords_next v.1 v.2

end FinitePermutation
end ExplicitDivision
