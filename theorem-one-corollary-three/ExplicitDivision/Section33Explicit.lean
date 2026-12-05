module

public import Mathlib
public import ExplicitDivision.Section33Verifier
public import ExplicitDivision.Section33Restrictions
public import ExplicitDivision.Section33Bounds

@[expose] public section

namespace ExplicitDivision.Section33

open FinitePermutation Section3

/-- Expand a list of period–multiplicity pairs, retaining all copies. -/
def expandCycles (xs : List (ℕ × ℕ)) : List ℕ :=
  xs.flatMap (fun x => List.replicate x.2 x.1)

theorem cycleBag_apply (xs : List ℕ) (d : ℕ) : cycleBag xs d = xs.count d := by
  induction xs with
  | nil => simp [cycleBag]
  | cons a xs ih =>
    simp only [cycleBag, cycle, Finsupp.add_apply, Finsupp.single_apply, ih, List.count_cons]
    by_cases h : a = d <;> simp [h, Nat.add_comm]

/-- A semantic cycle list, used to connect the previously verified construction
to the explicit table representation. -/
noncomputable def cycleList (X : CycleSum ℕ) : List ℕ :=
  expandCycles (X.support.toList.map (fun d => (d, X d)))

theorem cycleList_mem_pos (X : CycleSum ℕ) (h0 : X 0 = 0) :
    ∀ d ∈ cycleList X, 0 < d := by
  intro d hd
  rw [cycleList, expandCycles, List.mem_flatMap] at hd
  obtain ⟨p, hp, hd⟩ := hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have he' := Finset.mem_toList.mp he
  have hde : d = e := List.eq_of_mem_replicate hd
  subst e
  have hne := Finsupp.mem_support_iff.mp he'
  by_contra hn
  have hz : d = 0 := by omega
  exact hne (hz ▸ h0)

theorem cycleList_bag (X : CycleSum ℕ) : cycleBag (cycleList X) = X := by
  classical
  ext d
  rw [cycleBag_apply, cycleList, expandCycles, List.count_flatMap, List.map_map]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  have h : (X.support.toList.map fun e => if e = d then X e else 0).sum =
      ∑ e ∈ X.support, if e = d then X e else 0 := by
    change (↑(X.support.val.toList.map fun e => if e = d then X e else 0) : Multiset ℕ).sum =
      (X.support.val.map fun e => if e = d then X e else 0).sum
    rw [← Multiset.map_coe, Multiset.coe_toList]
  rw [h, Finset.sum_ite_eq']
  by_cases hd : d ∈ X.support
  · simp [hd]
  · have hz : X d = 0 := by simpa [Finsupp.mem_support_iff] using hd
    simp [hd, hz]

noncomputable def tableOfPermutation (P : FinitePermutation) : SuccessorTable :=
  writeCycles (cycleList P.cycles)

theorem tableOfPermutation_iso (P : FinitePermutation) :
    Nonempty (Iso (writeCycles_asPermutation (cycleList P.cycles)) P) := by
  apply (cycles_eq_iff_iso _ _).mp
  rw [writeCycles_cycleBag _ (cycleList_mem_pos _ P.cycles_zero_coeff), cycleList_bag]

theorem tableOfPermutation_size (P : FinitePermutation) :
    (tableOfPermutation P).size = stateCount P.cycles := by
  obtain ⟨e⟩ := tableOfPermutation_iso P
  rw [stateCount_cycles, ← Nat.card_congr e.equiv]
  simp [writeCycles_asPermutation, tableOfPermutation, SuccessorTable.State]

theorem writtenTables_divide_iff (as bs : List ℕ) (A B : FinitePermutation) (ha : Nonempty A.State)
    (a : Iso (writeCycles_asPermutation as) A) (b : Iso (writeCycles_asPermutation bs) B) :
    (writeCycles as).Divides (writeCycles bs) ↔ Nonempty (QuotientClasses A B) := by
  let TA := writeCycles as
  let TB := writeCycles bs
  change TA.Divides TB ↔ _
  constructor
  · rintro ⟨X, e, he⟩
    let e' := (a.equiv.symm.prodCongr (Equiv.refl X.State)).trans (e.trans b.equiv)
    have h' : ∀ p : A.State × X.State,
        e' (A.next p.1, X.next p.2) = B.next (e' p) := by
      intro p
      have ha' := a.symm.commute p.1
      change a.equiv.symm (A.next p.1) =
        (writeCycles_asPermutation as).next (a.equiv.symm p.1) at ha'
      rw [writeCycles_next_eq] at ha'
      change a.equiv.symm (A.next p.1) = TA.next (a.equiv.symm p.1) at ha'
      change b.equiv (e (a.equiv.symm (A.next p.1), X.next p.2)) =
        B.next (b.equiv (e (a.equiv.symm p.1, p.2)))
      rw [ha', he (a.equiv.symm p.1, p.2)]
      have hh := b.commute (e (a.equiv.symm p.1, p.2))
      rw [writeCycles_next_eq] at hh
      exact hh
    let Q : FinitePermutation :=
      ⟨X.State, Equiv.ofBijective X.next (finite_map_bijective_of_product ha X.next e' h')⟩
    let f : Iso (A.prod Q) B := ⟨e', h'⟩
    exact ⟨⟨classOf Q, (classProduct_classOf _ _).trans ((classOf_eq_iff _ _).mpr ⟨f⟩)⟩⟩
  · rintro ⟨⟨C, hC⟩⟩
    let Q := ofCycles (classEquiv C).val
    have hc : classOf Q = C := classEquiv.symm_apply_apply C
    have h : classOf (A.prod Q) = classOf B := by rw [← classProduct_classOf, hc, hC]
    obtain ⟨e⟩ := (classOf_eq_iff _ _).mp h
    obtain ⟨q⟩ := tableOfPermutation_iso Q
    let i := ((a.prod q).trans e).trans b.symm
    exact ⟨tableOfPermutation Q, i.equiv, fun p => by
      have hh := i.commute p
      change i.equiv
        ((writeCycles_asPermutation as).next p.1,
         (writeCycles_asPermutation (cycleList Q.cycles)).next p.2) =
        (writeCycles_asPermutation bs).next (i.equiv p) at hh
      change i.equiv ((writeCycles as).next p.1,
        (writeCycles (cycleList Q.cycles)).next p.2) =
        (writeCycles bs).next (i.equiv p)
      simpa only [writeCycles_next_eq] using hh⟩

theorem tables_divide_iff (A B : FinitePermutation) (ha : Nonempty A.State) :
    (tableOfPermutation A).Divides (tableOfPermutation B) ↔ Nonempty (QuotientClasses A B) := by
  obtain ⟨a⟩ := tableOfPermutation_iso A
  obtain ⟨b⟩ := tableOfPermutation_iso B
  exact writtenTables_divide_iff _ _ A B ha a b

noncomputable def specifiedTables {n : ℕ} (F : Formula n) : SuccessorTable × SuccessorTable :=
  (tableOfPermutation (reduce F).A, tableOfPermutation (reduce F).B)

theorem specifiedTables_correct {n : ℕ} (F : Formula n) (hw : WidthThree F) :
    (specifiedTables F).1.Divides (specifiedTables F).2 ↔ ∃ b, Satisfies F b := by
  rw [specifiedTables, tables_divide_iff _ _ (reduce F).A_nonempty]
  exact ⟨fun ⟨C⟩ => ⟨(satQuotientEquiv F hw).symm C |>.val,
    ((satQuotientEquiv F hw).symm C).2⟩,
    fun ⟨b, hb⟩ => ⟨satQuotientEquiv F hw ⟨b, hb⟩⟩⟩

theorem specifiedTables_restrictions {n : ℕ} (F : Formula n) :
    CycleRestrictions
      (writeCycles_asPermutation (cycleList (reduce F).A.cycles)).cycles
      (writeCycles_asPermutation (cycleList (reduce F).B.cycles)).cycles := by
  rw [writeCycles_cycleBag _ (cycleList_mem_pos _ (reduce F).A.cycles_zero_coeff),
    writeCycles_cycleBag _ (cycleList_mem_pos _ (reduce F).B.cycles_zero_coeff),
    cycleList_bag, cycleList_bag]
  exact reduction_cycle_restrictions F

end ExplicitDivision.Section33
