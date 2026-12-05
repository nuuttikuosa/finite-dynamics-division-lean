module

public import Mathlib
public import ExplicitDivision.FinishHistogram

/-! From a compiled grid plan to target cycle descriptors. Inclusion of
zero multiplicities preserves the increasing order used by targetCycles. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section3 Section33 Compiler

def buildTargetDescriptors : Program := .seq accumulateDivisors finishHistogram

theorem buildTargetDescriptors_scanFree : ScanFree buildTargetDescriptors :=
  ⟨accumulateDivisors_scanFree, finishHistogram_scanFree⟩

theorem buildTargetDescriptors_correct_bounded (P : NumericalPlan)
    (hNonnegative : ∀ d, 0 ≤ P.coefficient d)
    (B M : ℕ) (s : Store)
    (hs : StoreValuesLe B s) (hsrc : 63 < s 60) (hdiv : 63 < s 61)
    (hsep : s 60+3*P.signedTerms.length ≤ s 41)
    (hdiv' : s 61+P.divisor.length ≤ s 41)
    (hdata : TermData s (s 60) (P.signedTerms.map SignedCycleTerm.ofInteger))
    (hread : DivisorData s (s 61) P.divisor)
    (hlen : s 63 = P.signedTerms.length)
    (haLen : s 59 = P.divisor.length)
    (hf : ∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger,
        TermFit B a P.periodLimit M x)
    (hbudget : P.divisor.length*(P.signedTerms.length*M) ≤ B)
    (hzero : ∀ d e, d < P.periodLimit → e ≤ 1 → s (bucket (s 41) d e) = 0)
    (hhist : s 41+2*P.periodLimit ≤ s 53)
    (hout : s 53+2*P.periodLimit ≤ B)
    (hcount : s 54 = P.periodLimit) :
    let t := buildTargetDescriptors.eval s
    (t 53 = s 53 ∧ t 54 = P.periodLimit ∧
      DescriptorData t (s 53) (histogramDescriptors (fun d => (P.coefficient d).toNat) P.periodLimit) ∧
      (∀ r, DivisorRun r → r ≠ 56 →
        (r < s 41 ∨ s 41+2*P.periodLimit ≤ r) →
        (r < s 53 ∨ s 53+2*P.periodLimit ≤ r) → t r = s r)) ∧
      ProgramBoundedIn B s buildTargetDescriptors := by
  let ts := P.signedTerms.map SignedCycleTerm.ofInteger
  let t := accumulateDivisors.eval s
  have hl : ts.length = P.signedTerms.length := List.length_map _
  have hB : 1 ≤ B := le_trans (by omega : 1 ≤ s 60) (hs 60)
  have hp : s 41+2*P.periodLimit ≤ B := by exact hhist.trans (hs 53)
  have hh : 63 < s 41 := by omega
  obtain ⟨⟨_, htCounts, htFrame⟩, htBound⟩ :=
    accumulateDivisors_correct_bounded B P.periodLimit M P.divisor ts s hs hsrc hdiv
      (by rw [hl]; exact hsep) hdiv' hp hread hdata (by rwa [hl]) haLen hf 0
      (by intro d e hd he; simp [hzero d e hd he])
      (by rw [Nat.zero_add, hl]; exact hbudget)
  have htS := program_eval_storeValuesLe s accumulateDivisors hB hs htBound accumulateDivisors_scanFree
  have HT (r : ℕ) (hr : DivisorRun r) (ho : r < s 41 ∨ s 41+2*P.periodLimit ≤ r) :
      t r = s r := htFrame r hr ho
  have h41 : t 41 = s 41 := HT 41 (by decide) (Or.inl (by omega))
  have h53 : t 53 = s 53 := HT 53 (by decide) (Or.inl (by omega))
  have h54 : t 54 = P.periodLimit := (HT 54 (by decide) (Or.inl (by omega))).trans hcount
  have hrw (d : ℕ) (e : ℕ) (hd : d < P.periodLimit) (he : e ≤ 1) :
      t (bucket (t 41) d e) = divisorTotal P.divisor ts d e := by
    rw [h41]
    exact (htCounts d e hd he).trans (by rw [hzero d e hd he, Nat.zero_add])
  obtain ⟨⟨hu53,hu54,huD,huF⟩,huB⟩ :=
    finishHistogram_correct_bounded B t P.periodLimit
      (fun d => (P.coefficient d).toNat) htS
      (by rwa [h41]) (by rwa [h41,h53]) (by rwa [h53]) h54
      (by
        intro d hd
        rw [hrw d 0 hd (by decide), hrw d 1 hd (by decide)]
        have h := divisorTotal_sub P d
        change (divisorTotal P.divisor ts d 0 : ℤ)
          - (divisorTotal P.divisor ts d 1 : ℤ) = P.coefficient d at h
        have hn := hNonnegative d
        omega)
  simp only [buildTargetDescriptors, eval_seq, programBoundedIn_seq_iff]
  refine ⟨⟨hu53.trans h53, hu54, ?_, ?_⟩, htBound, huB⟩
  · simpa only [h53] using huD
  · intro r hr hr' hd hd'
    exact (huF r hr' (by simpa only [h53] using hd')).trans (HT _ hr hd)

theorem buildTargetDescriptors_polynomial_cost :
    ∃ c, ∀ B s, 1 ≤ B → StoreValuesLe B s → ProgramBoundedIn B s buildTargetDescriptors →
      buildTargetDescriptors.cost s ≤ c*(B+1)^c :=
  exists_cost_le_of_programBoundedIn _ buildTargetDescriptors_scanFree

end ExplicitDivision.TheoremOne
