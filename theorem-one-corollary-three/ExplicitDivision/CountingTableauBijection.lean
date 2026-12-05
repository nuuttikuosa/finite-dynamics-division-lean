module

public import Mathlib
public import ExplicitDivision.CountingTableauTrace

/-! Count-preserving Cook–Levin tableau extraction, including certificates
shorter than their polynomial bound and the empty certificate. -/

@[expose] public section

namespace ExplicitDivision.Counting
open Turing TM0 NPComplete.SAT NPComplete.CookLevin
open Computability (encodeBool)

abbrev BoundedAcceptingRun (tm : TM0ComputableAux Bool) (x : List Bool) (b T : ℕ) :=
  { w : List Bool // w.length ≤ b ∧ MachineOutputsInTime tm.M (tapeSymbols (pairBits x w))
    (tapeSymbols [true]) T }

theorem modelOfAcceptingRun (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hW : windowSize ((pairBits x []).length+b) (tapeSymbols [true] : List (Option Bool)).length T ≤ W)
    (w : BoundedAcceptingRun tm x b T) :
    ∃ a : CNFModels (generateBoundedVerifierCNFAtWindow tm x b T W), WitnessOnTape x b T a.val w.val := by
  let pref := (pairBits x []).map some
  let suf := witnessSuffix b w.val
  let out : List (Option Bool) := tapeSymbols [true]
  let input := pref ++ suf
  have hb : suf.length = b := witnessSuffix_length w.property.1
  have hlen : input.length = (pairBits x []).length+b := by simp [input,pref,hb]
  have hWindow : windowSize input.length out.length T ≤ W := by
    rw [hlen]
    exact hW
  have hi : input = tapeSymbols (pairBits x w.val) ++ List.replicate (b-w.val.length) none := by
    simp [input,pref,suf,witnessSuffix,tapeSymbols,pairBits,List.map_append,List.append_assoc]
  have hr : MachineOutputsInTime tm.M input out T := by
    rw [hi]
    exact machineOutputsInTime_append_blank w.property.2
  obtain ⟨a,hs⟩ := (tableauMachineAtWindow_sat_iff tm.M tm.S input out T W tm.supports hWindow).mpr hr
  have hspan : T+pref.length+b < W := by
    simpa [pref] using (init_bound_of_windowSize (pairBits x []).length b T).trans_le hW
  have hInit : ∀ c ∈ boundedPrefixInitClauses tm.S pref b
      [some false,some true] none W T, c.Satisfied a := by
    apply bounded_prefix_init_sat_core pref suf out b T W w.val
      (fun input out T W => tableauMachineAtWindow tm.M tm.S input out T W)
      (boundedPrefixInitClauses tm.S pref b [some false,some true] none W T) rfl hb w.property.1
    · intro τ hstd hprefix hfree htail _
      exact boundedPrefixInitClauses_of_at_window_sat hspan hstd hprefix hfree htail
    · exact hs
  have hSat : CNFSatisfies (generateBoundedVerifierCNFAtWindow tm x b T W) a := by
    intro c hc
    by_cases h : c ∈ boundedPrefixInitClauses tm.S pref b [some false,some true] none W T
    · exact hInit c h
    · apply hs
      simp only [generateBoundedVerifierCNFAtWindow,tableauMachineWithInitAtWindow,List.mem_append] at hc
      simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
      tauto
  refine ⟨modelOfSat hSat,w.property.1,?_⟩
  intro i hi
  have hpref : (pairBits x []).length = pref.length := (List.length_map _).symm
  have hp : T+pref.length+i < W := by omega
  have hocc := (tableauOccurrences_iff tm x b T W _ (by simpa [pref] using hspan)).mpr
    (Selector.cell 0 (T+pref.length+i) (suf.getI i) (Nat.zero_le T) hp)
  have hc : ∀ c ∈ initClauses tm.S input W T, c.Satisfied a := by
    intro c hc
    apply hs
    simp only [tableauMachineAtWindow,tableauMachineWithInitAtWindow,List.mem_append]
    tauto
  have hv := initSymbol_of_initClauses hc hp
  have hsym : initSymbol input (idxToPos T (T+pref.length+i)) = suf.getI i := by
    have hh := initSymbol_append_idxToPos_suffix pref suf T (T+pref.length+i)
      (by omega) (by omega)
    rw [show T+pref.length+i-(T+pref.length) = i by omega] at hh
    exact hh
  rw [hsym] at hv
  change normalizeCNF (generateBoundedVerifierCNFAtWindow tm x b T W) a _ = _
  rw [hpref,normalizeCNF_on hocc]
  exact hv

noncomputable def boundedTableauEquiv (tm : TM0ComputableAux Bool) (x : List Bool) (b T W : ℕ)
    (hW : windowSize ((pairBits x []).length+b) (tapeSymbols [true] : List (Option Bool)).length T ≤ W) :
    CNFModels (generateBoundedVerifierCNFAtWindow tm x b T W) ≃ BoundedAcceptingRun tm x b T := by
  let φ := generateBoundedVerifierCNFAtWindow tm x b T W
  have hspan := (init_bound_of_windowSize (pairBits x []).length b T).trans_le hW
  let cert (a : CNFModels φ) := Classical.choose (existsWitnessOnTape tm x b T W hspan a.val a.property.1)
  have hs (a : CNFModels φ) : WitnessOnTape x b T a.val (cert a) :=
    Classical.choose_spec (existsWitnessOnTape tm x b T W hspan a.val a.property.1)
  let f : CNFModels φ → BoundedAcceptingRun tm x b T := fun a =>
    ⟨cert a,(hs a).1,matchedTableau_outputs tm x b T W hW a.property.1 (hs a)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a d h
    have he : cert a = cert d := congrArg Subtype.val h
    exact matchedTableau_model_unique tm x b T W hW a d (hs a) (he ▸ hs d)
  · intro w
    obtain ⟨a,ha⟩ := modelOfAcceptingRun tm x b T W hW w
    exact ⟨a,Subtype.ext (witnessOnTape_unique tm x b T W hspan a.val a.property.1 (hs a) ha)⟩

theorem boundedVerifier_run_iff {α : Type} (enc : α → List Bool) (p : Polynomial ℕ)
    {V : α → List Bool → Bool}
    (M : TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      encodeBool (fun xw => V xw.1 xw.2)) (x : α) (w : List Bool)
    (hw : w.length ≤ p.eval (enc x).length) :
    MachineOutputsInTime M.M (tapeSymbols (pairBits (enc x) w)) (tapeSymbols [true])
      (boundedVerifierTimeBound enc p M x) ↔ V x w = true := by
  constructor
  · intro h
    have htape := machineOutputsInTime_unique_tape (M.outputsFun (x,w)) h
    apply tape_mk₁_bool_injective
    simpa [encodeBool] using htape
  · intro h
    obtain ⟨q,t,ht,hs,hh⟩ := M.outputsFun (x,w)
    have hlen : (pairBits (enc x) w).length ≤ 2*(enc x).length+1+boundedCertificateBound enc p x := by
      rw [pairBits_length]; exact Nat.add_le_add_left hw _
    exact ⟨q,t,ht.trans (eval_mono_nat M.time hlen),
      by simpa [encodeBool,h] using hs,by simpa [encodeBool,h] using hh⟩

noncomputable def verifierTableauEquiv {α : Type} (enc : α → List Bool) (p : Polynomial ℕ)
    {V : α → List Bool → Bool}
    (M : TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      encodeBool (fun xw => V xw.1 xw.2)) (x : α) (W : ℕ)
    (hW : windowSize ((pairBits (enc x) []).length+boundedCertificateBound enc p x)
      (tapeSymbols [true] : List (Option Bool)).length (boundedVerifierTimeBound enc p M x) ≤ W) :
    CNFModels (generateBoundedVerifierCNFAtWindow M.toTM0ComputableAux (enc x)
      (boundedCertificateBound enc p x) (boundedVerifierTimeBound enc p M x) W) ≃
      AcceptedCertificate enc p V x :=
  (boundedTableauEquiv _ _ _ _ _ hW).trans (Equiv.subtypeEquivRight fun w =>
    and_congr_right (fun hw => boundedVerifier_run_iff enc p M x w hw))

end ExplicitDivision.Counting


