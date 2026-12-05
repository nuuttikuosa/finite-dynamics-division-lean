module

public import Mathlib
public import ExplicitDivision.CountingTableauBijection
public import NPComplete.CookLevin.ReductionProg.HgenAssembly

/-! Transport counting through all layouts of the verified Cook–Levin
producer. This proof refers to the same CNF that the machine writes. -/

@[expose] public section

namespace ExplicitDivision.Counting
open Turing TM0 NPComplete.SAT NPComplete.CookLevin
open Computability (encodeBool)

theorem selector_encodable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    {S : Finset Λ} {W T i : ℕ} (h : Selector (Γ := Γ) S W T i) : ExecEncodableVar i := by
  cases h with
  | state t q _ _ => exact Or.inl ⟨t,stateIdx S q,rfl⟩
  | head t p _ _ => exact Or.inr (Or.inl ⟨t,p,rfl⟩)
  | cell t p a _ _ => exact Or.inr (Or.inr ⟨t,p,letterIdx a,rfl⟩)

noncomputable def cnfModels_rename_of_inj (φ : CNF) (m : ℕ → ℕ)
    (hi : Set.InjOn m {v | CNFOccurs φ v}) : CNFModels (execMapCNF m φ) ≃ CNFModels φ := by
  classical
  let inv : ℕ → ℕ := fun z => if h : ∃ v, CNFOccurs φ v ∧ m v = z then h.choose else 0
  apply cnfModels_rename φ m inv
  intro i hi'
  have hex : ∃ v, CNFOccurs φ v ∧ m v = m i := ⟨i,hi',rfl⟩
  simp only [inv,dite_eq_left hex]
  exact hi hex.choose_spec.1 hi' hex.choose_spec.2

noncomputable def descriptorTableauEquiv (tm : ExecutableTableauAux)
    (x : List Bool) (b T W : ℕ) (hspan : T+(pairBits x []).length+b < W) :
    CNFModels (descTableauCNF
      (denseLayout (tm.stateList.length+1) W (tm.letterList.length+1))
      (descriptorOf tm.base.M tm.stateList tm.letterList)
      (((pairBits x []).map some).map (execLetterIdx tm.letterList)) b
      (([some false,some true] : List (Option Bool)).map (execLetterIdx tm.letterList))
      ((tapeSymbols [true] : List (Option Bool)).map (execLetterIdx tm.letterList)) W T) ≃
    CNFModels (generateBoundedVerifierCNFAtWindow tm.base x b T W) := by
  let n := tm.stateList.length+1
  let k := tm.letterList.length+1
  let d := descriptorOf tm.base.M tm.stateList tm.letterList
  let pref := ((pairBits x []).map some).map (execLetterIdx tm.letterList)
  let allowed := ([some false,some true] : List (Option Bool)).map (execLetterIdx tm.letterList)
  let out := (tapeSymbols [true] : List (Option Bool)).map (execLetterIdx tm.letterList)
  let compact := descTableauCNF execCompactLayout d pref b allowed out W T
  have he : descTableauCNF (denseLayout n W k) d pref b allowed out W T =
      execMapCNF (denseOfCompact n W k) compact :=
    congrArg CNF.mk (descTableauCNF_denseOfCompact n W k T d pref b allowed out).symm
  change CNFModels (descTableauCNF (denseLayout n W k) d pref b allowed out W T) ≃ _
  rw [he]
  have h1 := cnfModels_rename compact (denseOfCompact n W k) (compactOfDense n W k) (by
    rintro i ⟨c,hc,l,hl,rfl⟩
    exact compactOfDense_denseOfCompact (descTableauCNF_pair_generate_vars_at_window tm x b T W
      hspan c hc l hl))
  have h2 := cnfModels_mem_equiv compact
    (execPairGenerateBoundedVerifierCNFAtWindow (executableTableauMachineOf tm) x b T W)
    (descTableauCNF_pair_generate_mem_at_window tm x b T W)
  let raw := generateBoundedVerifierCNFAtWindow tm.base x b T W
  have h3 : CNFModels (execPairGenerateBoundedVerifierCNFAtWindow (executableTableauMachineOf tm) x b T W) ≃
      CNFModels raw := by
    rw [execPairGenerateBoundedVerifierCNFAtWindow_eq_map,
      execGenerateBoundedVerifierCNFAtWindow_eq]
    change CNFModels (execMapCNF execVarMap raw) ≃ CNFModels raw
    apply cnfModels_rename_of_inj
    intro i hi j hj hij
    exact execVarMap_injective_encodable
      (selector_encodable ((tableauOccurrences_iff tm.base x b T W i hspan).mp hi))
      (selector_encodable ((tableauOccurrences_iff tm.base x b T W j hspan).mp hj)) hij
  exact h1.trans (h2.trans h3)

noncomputable def emittedCountingCNF {α : Type} (enc : α → List Bool) (p : Polynomial ℕ)
    {V : α → List Bool → Bool}
    (M : TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      encodeBool (fun xw => V xw.1 xw.2)) (x : α) : CNF :=
  let aux := executableTableauAuxOf M.toTM0ComputableAux
  let d := descriptorOf aux.base.M aux.stateList aux.letterList
  let W := (cookWindowPoly p M.time).eval (enc x).length
  descTableauCNF (denseLayout (d.numStates+1) W (d.numLetters+1)) d
    (prefixWord d (enc x)) (p.eval (enc x).length)
    (([some false,some true] : List (Option Bool)).map (execLetterIdx aux.letterList))
    ((tapeSymbols [true] : List (Option Bool)).map (execLetterIdx aux.letterList))
    W ((timePoly p M.time).eval (enc x).length)

theorem emittedCountingCNF_computable {α : Type} (enc : α → List Bool) (p : Polynomial ℕ)
    {V : α → List Bool → Bool}
    (M : TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      encodeBool (fun xw => V xw.1 xw.2)) :
    Nonempty (TM0ComputableInPolyTime enc encodeCNF (emittedCountingCNF enc p M)) := by
  let aux := executableTableauAuxOf M.toTM0ComputableAux
  let d := descriptorOf aux.base.M aux.stateList aux.letterList
  apply generator_abi_computable_of_enc enc p M.time d
  · exact descriptorOf_abi_write _ _ _
  · exact descriptorOf_abi_blank _ _ _
  · exact descriptorOf_abi_false _ _ _
  · exact descriptorOf_abi_true _ _ _
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact execLetterIdx_lt _ _
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact execLetterIdx_lt _ _

noncomputable def emittedCountingCNF_equiv {α : Type} (enc : α → List Bool) (p : Polynomial ℕ)
    {V : α → List Bool → Bool}
    (M : TM0ComputableInPolyTime (fun xw : α × List Bool => pairBits (enc xw.1) xw.2)
      encodeBool (fun xw => V xw.1 xw.2)) (x : α) :
    CNFModels (emittedCountingCNF enc p M x) ≃ AcceptedCertificate enc p V x := by
  let aux := executableTableauAuxOf M.toTM0ComputableAux
  let d := descriptorOf aux.base.M aux.stateList aux.letterList
  let W := (cookWindowPoly p M.time).eval (enc x).length
  let T := boundedVerifierTimeBound enc p M x
  let b := boundedCertificateBound enc p x
  have hW : windowSize ((pairBits (enc x) []).length+b)
      (tapeSymbols [true] : List (Option Bool)).length T ≤ W := cookWindowPoly_ge_target enc p M x
  have hprefix : prefixWord d (enc x) = (((pairBits (enc x) []).map some).map (execLetterIdx aux.letterList)) :=
    prefixWord_eq_pairBits_execLetterIdx _ _ _ rfl rfl
  have hT : (timePoly p M.time).eval (enc x).length = T := by rw [timePoly_eval]; rfl
  have he := descriptorTableauEquiv aux (enc x) b T W
    ((init_bound_of_windowSize (pairBits (enc x) []).length b T).trans_le hW)
  have hr : CNFModels (emittedCountingCNF enc p M x) ≃
      CNFModels (generateBoundedVerifierCNFAtWindow M.toTM0ComputableAux (enc x) b T W) := by
    change CNFModels (descTableauCNF (denseLayout (d.numStates+1) W (d.numLetters+1)) d
      (prefixWord d (enc x)) b _ _ W ((timePoly p M.time).eval (enc x).length)) ≃ _
    rw [hprefix,hT]
    exact he
  exact hr.trans (verifierTableauEquiv enc p M x W hW)

theorem sharpP_parsimonious_to_CNF {α : Type} (enc : α → List Bool) (C : α → ℕ)
    (h : InSharpP enc C) : Nonempty (ParsimoniousReduction enc encodeCNF C countCNF) := by
  obtain ⟨p,V,⟨M⟩,hs⟩ := h
  exact ⟨⟨emittedCountingCNF enc p M,emittedCountingCNF_computable enc p M,fun x =>
    (hs x).trans (Nat.card_congr (emittedCountingCNF_equiv enc p M x)).symm⟩⟩

end ExplicitDivision.Counting


