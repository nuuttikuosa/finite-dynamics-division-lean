module

public import Mathlib
public import ExplicitDivision.CountingTableauSelectors

/-! A satisfying tableau has exactly the selector values of its deterministic
run. The only possible choices come from the bounded initial witness. -/

@[expose] public section

namespace ExplicitDivision.Counting
open Turing TM0 NPComplete.SAT NPComplete.CookLevin

def witnessSuffix (b : ℕ) (w : List Bool) : List (Option Bool) :=
  w.map some ++ List.replicate (b-w.length) none

theorem witnessSuffix_length {b : ℕ} {w : List Bool} (h : w.length ≤ b) :
    (witnessSuffix b w).length = b := by
  simp only [witnessSuffix,List.length_append,List.length_map,List.length_replicate]
  omega

@[simp] theorem witnessSuffix_filterMap (b : ℕ) (w : List Bool) :
    (witnessSuffix b w).filterMap id = w := by
  have hn (k : ℕ) : (List.replicate k (none : Option Bool)).filterMap id = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]
  simp [witnessSuffix,List.filterMap_append,hn,List.filterMap_map]

def WitnessOnTape (x : List Bool) (b T : ℕ) (a : Literal.Assignment) (w : List Bool) : Prop :=
  w.length ≤ b ∧ ∀ i < b,
    a (cellVar 0 (T+(pairBits x []).length+i) (letterIdx ((witnessSuffix b w).getI i))) = true

theorem CountingTableauTrace_private_agrees_of_oneHot (vs : List ℕ) (a d : Literal.Assignment) {chosen v : ℕ}
    (hc : chosen ∈ vs) (hv : v ∈ vs) (ha : a chosen = true) (hd : d chosen = true)
    (has : ∀ c ∈ exactlyOne vs, c.Satisfied a) (hds : ∀ c ∈ exactlyOne vs, c.Satisfied d) :
    a v = d v := by
  by_cases h : v = chosen
  · rw [h,ha,hd]
  · have one (u : Literal.Assignment) (hu : u chosen = true)
        (hs : ∀ c ∈ exactlyOne vs, c.Satisfied u) : u v = false := by
      cases h' : u v
      · rfl
      · exact (h (atMostOne_unique u vs (fun c hc => hs c (by simp [exactlyOne,hc]))
          v chosen hv hc h' hu)).elim
    rw [one a ha has,one d hd hds]

theorem CountingTableauTrace_private_raw_agrees_run (tm : TM0ComputableAux Bool)
    (input out : List (Option Bool)) (T W : ℕ)
    (hW : windowSize input.length out.length T ≤ W) (a : Literal.Assignment)
    (hs : CNFSatisfies (tableauMachineAtWindow tm.M tm.S input out T W) a) :
    ∀ v, Selector (Γ := Option Bool) tm.S W T v →
      a v = runAssignAtWindow tm.M tm.S input out T W v := by
  have uniq (c : Clause) (hc : c ∈ uniquenessClauses (Γ := Option Bool) tm.S W T) :
      c.Satisfied a := by
    apply hs
    simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hinit (c : Clause) (hc : c ∈ initClauses tm.S input W T) : c.Satisfied a := by
    apply hs
    simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have htrans (c : Clause) (hc : c ∈ transClauses tm.M tm.S W T) : c.Satisfied a := by
    apply hs
    simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hpersist (c : Clause) (hc : c ∈ persistClauses (Γ := Option Bool) W T) :
      c.Satisfied a := by
    apply hs
    simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hr := sat_run_at_window tm.supports hW hinit htrans hpersist
  have hd := uniquenessClauses_at_window_of_run (W := W) tm.supports hW
  intro v hv
  cases hv with
  | state t q ht hq =>
    let vs := tm.S.toList.map fun q => stateVar t (stateIdx tm.S q)
    have hq0 := runCfg_state_mem tm.supports input t
    exact CountingTableauTrace_private_agrees_of_oneHot vs _ _
      (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr hq0,rfl⟩)
      (List.mem_map.mpr ⟨q,Finset.mem_toList.mpr hq,rfl⟩)
      (hr t ht).1 (runAssignAtWindow_state ht hq0)
      (fun c hc => uniq c (uniqueness_state_block _ ht hc))
      (fun c hc => hd c (uniqueness_state_block _ ht hc))
  | head t p ht hp =>
    let vs := (List.range W).map fun p => headVar t p
    have hp0 := (runHead_posToIdx_lt_window tm.M input ht).trans_le hW
    have hh : runHead tm.M input t = idxToPos T (posToIdx T (runHead tm.M input t)) :=
      (idxToPos_posToIdx (by have := (runHead_abs_le tm.M input t).1; omega)).symm
    exact CountingTableauTrace_private_agrees_of_oneHot vs _ _
      (List.mem_map.mpr ⟨_,List.mem_range.mpr hp0,rfl⟩)
      (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
      (hr t ht).2.1 (runAssignAtWindow_head ht hp0 hh)
      (fun c hc => uniq c (uniqueness_head_block _ ht hc))
      (fun c hc => hd c (uniqueness_head_block _ ht hc))
  | cell t p z ht hp =>
    let vs := (letters (Option Bool)).map fun a => cellVar t p (letterIdx a)
    exact CountingTableauTrace_private_agrees_of_oneHot vs _ _ (List.mem_map.mpr ⟨_,mem_letters _,rfl⟩)
      (List.mem_map.mpr ⟨z,mem_letters z,rfl⟩)
      ((hr t ht).2.2 p hp) (runAssignAtWindow_cell ht hp rfl)
      (fun c hc => uniq c (uniqueness_cell_block _ ht hp hc))
      (fun c hc => hd c (uniqueness_cell_block _ ht hp hc))

theorem existsWitnessOnTape (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hspan : T+(pairBits x []).length+b < W)
    (a : Literal.Assignment)
    (h : CNFSatisfies (generateBoundedVerifierCNFAtWindow tm x b T W) a) :
    ∃ w, WitnessOnTape x b T a w := by
  let pref := (pairBits x []).map some
  have hInit : ∀ c ∈ boundedPrefixInitClauses tm.S pref b
      [some false,some true] none W T, c.Satisfied a := by
    intro c hc
    apply h
    simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hpref : pref.length = (pairBits x []).length := List.length_map _
  have hfree : ∀ i < b,
      a (cellVar 0 (T+pref.length+i) (letterIdx (none : Option Bool))) = true ∨
      a (cellVar 0 (T+pref.length+i) (letterIdx (some false))) = true ∨
      a (cellVar 0 (T+pref.length+i) (letterIdx (some true))) = true := by
    intro i hi
    obtain ⟨v,hv,ht⟩ := bounded_free_cell_of_clauses
      (S := tm.S) (pref := pref) (freeLen := b)
      (allowed := [some false,some true]) (blank := (none : Option Bool)) (W := W) (T := T)
      hInit (p := T+pref.length+i) (by omega) (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  have hNext (i : ℕ) (hi : i < b)
      (hv : a (cellVar 0 (T+pref.length+i) (letterIdx (none : Option Bool))) = true) :
      a (cellVar 0 (T+pref.length+i+1) (letterIdx (none : Option Bool))) = true :=
    bounded_no_hole_of_clauses hInit hi hv
  obtain ⟨w,hw,hbits,hblank⟩ := bounded_suffix_extract (τ := a) (T+pref.length) b hfree hNext
  refine ⟨w,hw,?_⟩
  intro i hi
  rw [← hpref]
  by_cases hb : i < w.length
  · have hget : (witnessSuffix b w).getI i = some (w.getI i) := by
      unfold witnessSuffix
      rw [List.getI_append _ _ _ (by simpa using hb)]
      exact getI_map_some w i hb
    rw [hget]
    exact hbits i hb
  · have hget : (witnessSuffix b w).getI i = none := by
      unfold witnessSuffix
      rw [List.getI_append_right _ _ _ (by simpa using (Nat.le_of_not_gt hb))]
      have hn : i-(w.map some).length < (List.replicate (b-w.length) (none : Option Bool)).length := by
        simpa [List.length_replicate] using (show i-w.length < b-w.length by omega)
      rw [List.getI_eq_getElem _ hn]
      simp
    rw [hget]
    exact hblank i (by omega) hi

theorem witnessOnTape_unique (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hspan : T+(pairBits x []).length+b < W)
    (a : Literal.Assignment) (h : CNFSatisfies (generateBoundedVerifierCNFAtWindow tm x b T W) a)
    {w w' : List Bool} (h1 : WitnessOnTape x b T a w) (h2 : WitnessOnTape x b T a w') :
    w = w' := by
  have he : witnessSuffix b w = witnessSuffix b w' := by
    apply List.ext_getElem ((witnessSuffix_length h1.1).trans (witnessSuffix_length h2.1).symm)
    intro i hi hi'
    have hib : i < b := hi.trans_le ((witnessSuffix_length h1.1).le)
    let p := T+(pairBits x []).length+i
    have hp : p < W := by dsimp [p]; omega
    let d := (witnessSuffix b w).getI i
    let d' := (witnessSuffix b w').getI i
    let vs := (letters (Option Bool)).map fun z => cellVar 0 p (letterIdx z)
    have huniq (c : Clause) (hc : c ∈ atMostOne vs) : c.Satisfied a := by
      have hh := uniqueness_cell_block (Γ := Option Bool) tm.S (Nat.zero_le T) hp
        (show c ∈ exactlyOne vs by simp [exactlyOne,hc])
      apply h
      simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
      tauto
    have huv := atMostOne_unique a vs huniq (cellVar 0 p (letterIdx d)) (cellVar 0 p (letterIdx d'))
      (List.mem_map.mpr ⟨d,mem_letters _,rfl⟩) (List.mem_map.mpr ⟨d',mem_letters _,rfl⟩)
      (h1.2 i hib) (h2.2 i hib)
    have he : d = d' := letterIdx_inj (cellVar_eq_iff.mp huv).2.2
    simpa only [d,d',List.getI_eq_getElem _ hi,List.getI_eq_getElem _ hi'] using he
  simpa only [witnessSuffix_filterMap] using congrArg (List.filterMap id) he

theorem CountingTableauTrace_private_asStandardTableau (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    {a : Literal.Assignment} {w : List Bool}
    (h : CNFSatisfies (generateBoundedVerifierCNFAtWindow tm x b T W) a)
    (hm : WitnessOnTape x b T a w) :
    CNFSatisfies (tableauMachineAtWindow tm.M tm.S
      ((pairBits x []).map some ++ witnessSuffix b w) (tapeSymbols [true]) T W) a := by
  let pref := (pairBits x []).map some
  have hc : ∀ c ∈ prefixInitClauses tm.S pref b [none,some false,some true] W T,
      c.Satisfied a := by
    intro c hc
    have hi := prefixInitClauses_mem_boundedPrefixInitClauses rfl hc
    apply h
    simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hinit := prefixInitClauses_satisfied_implies_initClauses (witnessSuffix_length hm.1) hc
    (by simpa only [pref,List.length_map] using hm.2)
  intro c hc
  by_cases hh : c ∈ initClauses tm.S (pref ++ witnessSuffix b w) W T
  · exact hinit c hh
  · simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append] at hc
    apply h
    simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto

theorem matchedTableau_outputs (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hW : windowSize ((pairBits x []).length+b) (tapeSymbols [true] : List (Option Bool)).length T ≤ W)
    {a : Literal.Assignment} {w : List Bool}
    (h : CNFSatisfies (generateBoundedVerifierCNFAtWindow tm x b T W) a)
    (hm : WitnessOnTape x b T a w) :
    MachineOutputsInTime tm.M (tapeSymbols (pairBits x w)) (tapeSymbols [true]) T := by
  let pref := (pairBits x []).map some
  let input := pref ++ witnessSuffix b w
  have hlen : input.length = (pairBits x []).length+b := by simp [input,pref,witnessSuffix_length hm.1]
  have hpad := (tableauMachineAtWindow_sat_iff tm.M tm.S input (tapeSymbols [true]) T W tm.supports
    (by rw [hlen];exact hW)).mp ⟨a,CountingTableauTrace_private_asStandardTableau _ _ _ _ _ h hm⟩
  have hi : input = tapeSymbols (pairBits x w) ++ List.replicate (b-w.length) none := by
    simp [input,pref,witnessSuffix,tapeSymbols,pairBits,List.map_append,List.append_assoc]
  rw [hi] at hpad
  exact machineOutputsInTime_of_append_blank hpad

theorem matchedTableau_model_unique (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hW : windowSize ((pairBits x []).length+b) (tapeSymbols [true] : List (Option Bool)).length T ≤ W)
    (a d : CNFModels (generateBoundedVerifierCNFAtWindow tm x b T W)) {w : List Bool}
    (ha : WitnessOnTape x b T a.val w) (hd : WitnessOnTape x b T d.val w) : a = d := by
  apply cnfModels_ext
  intro v hv
  have hs := (tableauOccurrences_iff tm x b T W v
    ((init_bound_of_windowSize (pairBits x []).length b T).trans_le hW)).mp hv
  have hw : windowSize (((pairBits x []).map some ++ witnessSuffix b w).length)
      (tapeSymbols [true] : List (Option Bool)).length T ≤ W := by
    simpa [witnessSuffix_length ha.1] using hW
  exact (CountingTableauTrace_private_raw_agrees_run tm _ _ T W hw _ (CountingTableauTrace_private_asStandardTableau _ _ _ _ _ a.property.1 ha) v hs).trans
    (CountingTableauTrace_private_raw_agrees_run tm _ _ T W hw _ (CountingTableauTrace_private_asStandardTableau _ _ _ _ _ d.property.1 hd) v hs).symm

end ExplicitDivision.Counting


