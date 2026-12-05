module

public import Mathlib
public import ExplicitDivision.FaceTermEmitter
public import ExplicitDivision.PlanCycleWriter

/-! Append one signed period in the three-word format consumed by the
verified histogram program. Cell 74 is the next destination. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def storeFaceTerm : Program :=
  .seq (.assignInd (.reg 74) (.reg 40))
    (.seq (.assignInd (.add (.reg 74) (.const 1)) (.reg 42))
      (.seq (.assignInd (.add (.reg 74) (.const 2)) (.reg 43))
        (.assign 74 (.add (.reg 74) (.const 3)))))

def emitFaceTerm : Program := .seq prepareFaceTerm storeFaceTerm

theorem storeFaceTerm_scanFree : ScanFree storeFaceTerm := ⟨trivial,trivial,trivial,trivial⟩

theorem emitFaceTerm_scanFree : ScanFree emitFaceTerm :=
  ⟨prepareFaceTerm_scanFree,storeFaceTerm_scanFree⟩

theorem storeFaceTerm_correct_bounded (B : ℕ) (s : Store)
    (hbase : planScratchEnd < s 74) (hcap : s 74+3 ≤ B) :
    let t := storeFaceTerm.eval s
    (t 74 = s 74+3 ∧ t (s 74) = s 40 ∧ t (s 74+1) = s 42 ∧ t (s 74+2) = s 43 ∧
      ∀ r, r ≠ 74 → r ≠ s 74 → r ≠ s 74+1 → r ≠ s 74+2 → t r = s r) ∧
    ProgramBoundedIn B s storeFaceTerm := by
  have hb : 95 < s 74 := hbase
  let a := s 74
  let v := writeReg (writeReg (writeReg s a (s 40)) (a+1) (s 42)) (a+2) (s 43)
  have f (i j : ℕ) (hi : i ≤ 95) : i ≠ s 74+j := by omega
  have h74_0 : (74 : ℕ) ≠ s 74 := by omega
  have h74_1 := f 74 1 (by decide)
  have h74_2 := f 74 2 (by decide)
  have h42_0 : (42 : ℕ) ≠ s 74 := by omega
  have h43_0 : (43 : ℕ) ≠ s 74 := by omega
  have h43_1 := f 43 1 (by decide)
  have he : storeFaceTerm.eval s = writeReg v 74 (a+3) := by
    simp [storeFaceTerm,eval_seq,eval_assignInd,eval_assign,Expr.eval,writeReg_diff,v,a,
      h74_0,h74_1,h74_2,h42_0,h43_0,h43_1]
  refine ⟨?_,?_⟩
  · rw [he]
    have h01 : a ≠ a+1 := by omega
    have h02 : a ≠ a+2 := by omega
    have h12 : a+1 ≠ a+2 := by omega
    refine ⟨writeReg_same _ _ _,?_,?_,?_,?_⟩
    · change writeReg v 74 (a+3) a = _
      simp [v,writeReg_diff,h01,h02,show a ≠ 74 by omega]
    · change writeReg v 74 (a+3) (a+1) = _
      simp [v,writeReg_diff,h12,show a+1 ≠ 74 by omega]
    · change writeReg v 74 (a+3) (a+2) = _
      simp [v,writeReg_diff,show a+2 ≠ 74 by omega]
    · intro r hr hr0 hr1 hr2
      simp [v,writeReg_diff,hr,hr0,hr1,hr2,a]
  · bounded_simp [storeFaceTerm,h74_0,h74_1,h74_2,h42_0,h43_0,h43_1]
    omega

abbrev EmitFaceTermKeeps (r : ℕ) : Prop := r ≠ 40 ∧ r ≠ 42 ∧ r ≠ 43 ∧ r ≠ 74

theorem emitFaceTerm_correct_bounded (B : ℕ) (s : Store)
    (free : ℕ) (tag : Bool) (hpar : s 70 = 0 ↔ Even free) (htag : s 71 = tag.toNat)
    (hbase : planScratchEnd < s 74) (hcap : s 74+3 ≤ B)
    (hperiod : 2*s 69 ≤ B) (hlo : 2*s 72 ≤ B) (hhi : 2*s 73 ≤ B) :
    let t := emitFaceTerm.eval s
    let x := faceTerm (s 69) free (s 72) (s 73) tag
    (t 74 = s 74+3 ∧ t (s 74) = x.period ∧ t (s 74+1) = x.sign ∧ t (s 74+2) = x.magnitude ∧
      ∀ r, EmitFaceTermKeeps r → r ≠ s 74 → r ≠ s 74+1 → r ≠ s 74+2 → t r = s r) ∧
    ProgramBoundedIn B s emitFaceTerm := by
  have hb : 95 < s 74 := hbase
  let t := prepareFaceTerm.eval s
  obtain ⟨⟨h0,h1,h2,hframe⟩,htb⟩ :=
    prepareFaceTerm_correct_bounded B s free tag hpar htag (by omega) hperiod hlo hhi
  have ht74 : t 74 = s 74 := hframe _ (by decide) (by decide) (by decide)
  obtain ⟨⟨hu74,hu0,hu1,hu2,huFrame⟩,hub⟩ := storeFaceTerm_correct_bounded B t
    (by rwa [ht74]) (by rwa [ht74])
  simp only [emitFaceTerm,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨?_, ?_, ?_, ?_,?_⟩,htb,hub⟩
  · simpa only [ht74] using hu74
  · simpa only [ht74] using hu0.trans h0
  · simpa only [ht74] using hu1.trans h1
  · simpa only [ht74] using hu2.trans h2
  · intro r hr hr0 hr1 hr2
    exact (huFrame r hr.2.2.2 (by rwa [ht74]) (by rwa [ht74]) (by rwa [ht74])).trans
      (hframe r hr.1 hr.2.1 hr.2.2.1)

end ExplicitDivision.TheoremOne
