module

public import Mathlib
public import ExplicitDivision.CountingCNFModels

/-! All variables read by the semantic tableau are one-hot selectors.
These selectors occur in the formula even when their values are forced false. -/

@[expose] public section

namespace ExplicitDivision.Counting
open Turing TM0 NPComplete.SAT NPComplete.CookLevin

variable {Γ Λ : Type}

inductive Selector [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) (W T : ℕ) : ℕ → Prop
  | state (t : ℕ) (q : Λ) : t ≤ T → q ∈ S → Selector S W T (stateVar t (stateIdx S q))
  | head (t p : ℕ) : t ≤ T → p < W → Selector S W T (headVar t p)
  | cell (t p : ℕ) (a : Γ) : t ≤ T → p < W → Selector S W T (cellVar t p (letterIdx a))

theorem uniqueness_state_block [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) {W T t : ℕ} (ht : t ≤ T) {c : Clause}
    (hc : c ∈ exactlyOne (S.toList.map fun q => stateVar t (stateIdx S q))) :
    c ∈ uniquenessClauses (Γ := Γ) S W T :=
  List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))⟩

theorem uniqueness_head_block [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) {W T t : ℕ} (ht : t ≤ T) {c : Clause}
    (hc : c ∈ exactlyOne ((List.range W).map fun p => headVar t p)) :
    c ∈ uniquenessClauses (Γ := Γ) S W T :=
  List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))⟩

theorem uniqueness_cell_block [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) {W T t p : ℕ} (ht : t ≤ T) (hp : p < W) {c : Clause}
    (hc : c ∈ exactlyOne ((letters Γ).map fun a => cellVar t p (letterIdx a))) :
    c ∈ uniquenessClauses (Γ := Γ) S W T :=
  List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,hc⟩))⟩

theorem CountingTableauSelectors_private_selector_uniqueness [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) (W T : ℕ) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (uniquenessClauses (Γ := Γ) S W T) := by
  apply clausesVarsSat_flatMap
  intro t ht
  have ht' := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
  rw [List.append_assoc]
  apply clausesVarsSat_append
  · apply clausesVarsSat_exactlyOne
    rintro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    exact .state t q ht' (Finset.mem_toList.mp hq)
  · apply clausesVarsSat_append
    · apply clausesVarsSat_exactlyOne
      intro v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      exact .head t p ht' (List.mem_range.mp hp)
    · apply clausesVarsSat_flatMap
      intro p hp
      apply clausesVarsSat_exactlyOne
      intro v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      exact .cell t p a ht' (List.mem_range.mp hp)

theorem CountingTableauSelectors_private_selector_transOne [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Inhabited Λ] [DecidableEq Λ] (M : Machine Γ Λ)
    (S : Finset Λ) {W T t p : ℕ} {q : Λ} (a : Γ)
    (ht : t < T) (hp : p < W) (hq : q ∈ S) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (transOne M S W t p q a) := by
  let P := Selector (Γ := Γ) S W T
  have hs : P (stateVar t (stateIdx S q)) := .state t q ht.le hq
  have hh : P (headVar t p) := .head t p ht.le hp
  have hc : P (cellVar t p (letterIdx a)) := .cell t p a ht.le hp
  have good (q' : Λ) (hq' : q' ∈ S) (p' : ℕ) (hp' : p' < W) (b : Γ) :
      ClausesVarsSat P
      [imply3 (stateVar t (stateIdx S q)) (headVar t p) (cellVar t p (letterIdx a))
         (stateVar (t+1) (stateIdx S q')),
       imply3 (stateVar t (stateIdx S q)) (headVar t p) (cellVar t p (letterIdx a))
         (headVar (t+1) p'),
       imply3 (stateVar t (stateIdx S q)) (headVar t p) (cellVar t p (letterIdx a))
         (cellVar (t+1) p (letterIdx b))] := by
    exact clausesVarsSat_cons (imply3_vars hs hh hc (.state _ q' (by omega) hq'))
      (clausesVarsSat_cons (imply3_vars hs hh hc (.head _ p' (by omega) hp'))
        (clausesVarsSat_cons (imply3_vars hs hh hc (.cell _ p b (by omega) hp))
          clausesVarsSat_nil))
  have bad : ClausesVarsSat P
      [forbid3 (stateVar t (stateIdx S q)) (headVar t p) (cellVar t p (letterIdx a))] :=
    clausesVarsSat_cons (forbid3_vars hs hh hc) clausesVarsSat_nil
  unfold transOne
  cases hM : M q a with
  | none => exact good q hq p hp a
  | some entry =>
    obtain ⟨q',stmt⟩ := entry
    by_cases h : q' ∈ S
    · cases stmt with
      | write b => simpa [h] using good q' h p hp b
      | move d =>
        cases hnext : nextIdx W p d with
        | none => simpa [h,hnext] using bad
        | some p' => simpa [h,hnext] using good q' h p' (nextIdx_lt hp hnext) a
    · simpa [h] using bad

theorem CountingTableauSelectors_private_selector_trans [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Inhabited Λ] [DecidableEq Λ] (M : Machine Γ Λ)
    (S : Finset Λ) (W T : ℕ) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (transClauses M S W T) := by
  unfold transClauses
  apply clausesVarsSat_flatMap
  intro t ht
  apply clausesVarsSat_flatMap
  intro p hp
  apply clausesVarsSat_flatMap
  intro q hq
  apply clausesVarsSat_flatMap
  intro a _
  exact CountingTableauSelectors_private_selector_transOne M S a (List.mem_range.mp ht) (List.mem_range.mp hp) (Finset.mem_toList.mp hq)

theorem CountingTableauSelectors_private_selector_persist [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (S : Finset Λ) (W T : ℕ) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (persistClauses (Γ := Γ) W T) := by
  unfold persistClauses
  apply clausesVarsSat_flatMap
  intro t ht
  apply clausesVarsSat_flatMap
  intro p hp
  apply clausesVarsSat_flatMap
  intro j hj
  by_cases h : p = j
  · rw [ite_eq_left h]
    exact clausesVarsSat_nil
  · rw [ite_eq_right h]
    intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    have ht' := List.mem_range.mp ht
    exact imply2_vars (Selector.head t p ht'.le (List.mem_range.mp hp))
      (Selector.cell t j a ht'.le (List.mem_range.mp hj))
      (Selector.cell (t+1) j a (by omega) (List.mem_range.mp hj))

theorem CountingTableauSelectors_private_selector_accept [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Inhabited Λ] [DecidableEq Λ] (M : Machine Γ Λ)
    (S : Finset Λ) (out : List Γ) (W T : ℕ) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (acceptClauses M S out W T) := by
  unfold acceptClauses
  apply clausesVarsSat_append
  · apply clausesVarsSat_flatMap
    intro p hp c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact implyPos_vars (Selector.head T p le_rfl (List.mem_range.mp hp))
      (Selector.cell T j _ le_rfl (List.mem_range.mp hj))
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    apply clausesVarsSat_atLeastOne
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    exact Selector.state T q le_rfl (Finset.mem_toList.mp (List.mem_filter.mp hq).1)

theorem CountingTableauSelectors_private_selector_bounded_init [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Inhabited Λ] [DecidableEq Λ] (S : Finset Λ) (pref allowed : List Γ) (blank : Γ)
    (b W T : ℕ) (hspan : T+pref.length+b < W) :
    ClausesVarsSat (Selector (Γ := Γ) S W T) (boundedPrefixInitClauses S pref b allowed blank W T) := by
  unfold boundedPrefixInitClauses
  apply clausesVarsSat_append
  · apply clausesVarsSat_cons
    · unfold initStateClause
      by_cases h : default ∈ S
      · rw [ite_eq_left h]
        exact unitPos_vars (.state 0 _ (Nat.zero_le _) h)
      · rw [ite_eq_right h]
        intro l hl
        exact (List.not_mem_nil hl).elim
    · apply clausesVarsSat_cons
      · exact unitPos_vars (.head 0 (originIdx T) (Nat.zero_le _) (by unfold originIdx; omega))
      · intro c hc
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
        have hp' := List.mem_range.mp hp
        split
        · exact unitPos_vars (.cell 0 p _ (Nat.zero_le _) hp')
        · split
          · apply clausesVarsSat_atLeastOne
            intro v hv
            obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
            exact .cell 0 p a (Nat.zero_le _) hp'
          · exact unitPos_vars (.cell 0 p blank (Nat.zero_le _) hp')
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hi' := List.mem_range.mp hi
    exact implyPos_vars (.cell 0 _ blank (Nat.zero_le _) (by omega))
      (.cell 0 _ blank (Nat.zero_le _) (by omega))

theorem tableauOccurrences_iff (tm : TM0ComputableAux Bool) (x : List Bool) (b T W v : ℕ)
    (hspan : T+(pairBits x []).length+b < W) :
    CNFOccurs (generateBoundedVerifierCNFAtWindow tm x b T W) v ↔
      Selector (Γ := Option Bool) tm.S W T v := by
  constructor
  · rintro ⟨c,hc,l,hl,rfl⟩
    have hr : ClausesVarsSat (Selector (Γ := Option Bool) tm.S W T)
        (generateBoundedVerifierCNFAtWindow tm x b T W).clauses := by
      unfold generateBoundedVerifierCNFAtWindow tableauMachineWithInitAtWindow
      simp only [List.append_assoc]
      exact clausesVarsSat_append (CountingTableauSelectors_private_selector_uniqueness _ _ _)
        (clausesVarsSat_append (CountingTableauSelectors_private_selector_bounded_init _ _ _ _ _ _ _ (by simpa using hspan))
          (clausesVarsSat_append (CountingTableauSelectors_private_selector_trans _ _ _ _)
            (clausesVarsSat_append (CountingTableauSelectors_private_selector_persist _ _ _) (CountingTableauSelectors_private_selector_accept _ _ _ _ _))))
    exact hr c hc l hl
  · intro h
    have occ (vs : List ℕ) (hv : v ∈ vs)
        (hc : atLeastOne vs ∈ uniquenessClauses (Γ := Option Bool) tm.S W T) :
        CNFOccurs (generateBoundedVerifierCNFAtWindow tm x b T W) v := by
      refine ⟨atLeastOne vs,?_,Literal.pos v, List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩
      simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
      tauto
    cases h with
    | state t q ht hq =>
      exact occ (tm.S.toList.map fun q => stateVar t (stateIdx tm.S q)) (List.mem_map.mpr ⟨q,Finset.mem_toList.mpr hq,rfl⟩)
        (uniqueness_state_block _ ht (by simp [exactlyOne]))
    | head t p ht hp =>
      exact occ ((List.range W).map fun p => headVar t p) (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
        (uniqueness_head_block _ ht (by simp [exactlyOne]))
    | cell t p a ht hp =>
      exact occ ((letters (Option Bool)).map fun a => cellVar t p (letterIdx a)) (List.mem_map.mpr ⟨a,mem_letters a,rfl⟩)
        (uniqueness_cell_block _ ht hp (by simp [exactlyOne]))

end ExplicitDivision.Counting


