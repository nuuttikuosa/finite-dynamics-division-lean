module

public import ExplicitDivision.SquareRealization

@[expose] public section

namespace ExplicitDivision.SquareGrid

variable {D : ℕ} (G : SquareGrid D)

theorem anchor_injective : Function.Injective G.anchor := by
  intro i j h
  have he : lone i 2 = lone j 2 :=
    G.length_injective (by simpa only [length_lone,anchor] using h)
  by_contra hn
  have hh := congrFun he i
  simp [lone,hn] at hh

theorem divisor_coeff (k : ℕ) :
    G.divisor (R := ℕ) k = if ∃ i, G.anchor i = k then 1 else 0 := by
  classical
  rw [divisor,fromCycles_apply]
  by_cases h : ∃ i, G.anchor i = k
  · obtain ⟨i,rfl⟩ := h
    rw [if_pos ⟨i,rfl⟩,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact if_neg (fun he => hj (G.anchor_injective he))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun i _ => if_neg (fun hi => h ⟨i,hi⟩)

namespace Intervals

open FinitePermutation

variable {G} (I : G.Intervals)

/-- The target of Lemma 6 is a nonempty permutation whose coefficients
are exactly the signed product at zero. -/
theorem lemmaSix_target (hf : ∃ x, I.Feasible x) (hc : ∃ v, 0 < I.capacity v) :
    Nonempty I.targetPerm.State ∧
      mapCoeffs (Nat.castRingHom ℚ) I.targetPerm.cycles =
        multiplyCycles G.divisor (I.Y (fun _ => (0:ℚ))) := by
  exact ⟨I.targetPerm_nonempty hf hc, by
    rw [targetPerm, cycles_ofCycles _ (I.target_zero hf),I.target_cast hf]⟩

/-- The bijection in Lemma 6 sends an integral array to the class of its
realization. The return map reads the marked coefficient of each full site. -/
theorem arrayQuotientEquiv_class (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (x : {x : Site D → ℕ // I.Feasible (fun v => (x v : ℚ))}) :
    (I.arrayQuotientEquiv hD hf x).val = classOf (ofCycles (I.realize x.val)) := by
  apply classEquiv.injective
  simp only [arrayQuotientEquiv,Equiv.trans_apply,arrayCycleEquiv,cycleClassEquiv,
    Equiv.coe_fn_mk,Equiv.apply_symm_apply,classEquiv_classOf]
  apply Subtype.ext
  exact (cycles_ofCycles _ (I.realize_zero x.val)).symm

theorem arrayQuotientEquiv_symm_read (hD : 0 < D) (hf : ∃ x, I.Feasible x)
    (C : ExplicitDivision.Section3.QuotientClasses I.divisorPerm I.targetPerm) (v : Site D) :
    ((I.arrayQuotientEquiv hD hf).symm C).val v =
      (classEquiv C.val).val (G.period (true,siteFace v)) := rfl

theorem quotient_map_bijective (S : Type*) [Finite S] (f : S → S)
    (e : I.divisorPerm.State × S ≃ I.targetPerm.State)
    (he : ∀ p : I.divisorPerm.State × S,
      e (I.divisorPerm.next p.1,f p.2) = I.targetPerm.next (e p)) :
    Function.Bijective f :=
  ExplicitDivision.Section3.finite_map_bijective_of_product I.divisorPerm_nonempty f e he

end Intervals
end ExplicitDivision.SquareGrid
