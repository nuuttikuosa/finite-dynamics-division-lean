module

public import Mathlib
public import ExplicitDivision.HistogramSpec
public import ExplicitDivision.TheoremOneEncoding

/-! Positive and negative buckets are bounded independently of cancellation. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section33 Compiler NPComplete.SAT NPComplete.RAMToTM

theorem HistogramBounds_private_histogramTermFits (S a d : ℕ) (z : ℤ) (hS : 2 ≤ S)
    (ha : 0 < a) (ha' : a ≤ S^12) (hd : d ≤ S^85)
    (hz : z.natAbs ≤ S^99) (hl : Nat.lcm a d ≤ S^97) :
    TermFit (S^129) a (S^97+1) (S^111) (SignedCycleTerm.ofInteger (d,z)) := by
  have hp (i j : ℕ) (h : i ≤ j) : S^i ≤ S^j := Nat.pow_le_pow_right (by omega) h
  have hAdd : a+d ≤ S^129 := by
    calc
      _ ≤ S^97+S^97 := Nat.add_le_add (ha'.trans (hp 12 97 (by decide)))
        (hd.trans (hp 85 97 (by decide)))
      _ = 2*S^97 := (two_mul _).symm
      _ ≤ S*S^97 := Nat.mul_le_mul_right _ hS
      _ = S^98 := (pow_succ' S 97).symm
      _ ≤ _ := hp 98 129 (by decide)
  have hProd : a*d ≤ S^129 := by
    calc
      _ ≤ S^12*S^85 := Nat.mul_le_mul ha' hd
      _ = S^97 := (pow_add S 12 85).symm
      _ ≤ S^129 := hp 97 129 (by decide)
  have hWeight : Nat.gcd a d*z.natAbs ≤ S^111 := by
    calc
      _ ≤ S^12*S^99 := Nat.mul_le_mul ((Nat.gcd_le_left _ ha).trans ha') hz
      _ = _ := (pow_add S 12 99).symm
  exact ⟨hAdd, hProd, Nat.lt_succ_of_le hl,
    by dsimp [SignedCycleTerm.ofInteger]; split <;> decide, hWeight⟩

set_option maxHeartbeats 600000 in
theorem compileTriples_histogram_bounds {n : ℕ} (F : List (Triple n)) :
    let P := compileTriples F
    let S := scale n
    (∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger,
        TermFit (S^129) a P.periodLimit (S^111) x) ∧
    P.divisor.length * (P.signedTerms.length * S^111) ≤ S^129 := by
  let P := compileTriples F
  let S := scale n
  let G := standardGrid n
  let I := standardIntervals F
  let Q := gridPlan I (S^97+1)
  change (∀ a ∈ P.divisor, 0 < a ∧
      ∀ x ∈ P.signedTerms.map SignedCycleTerm.ofInteger,
        TermFit (S^129) a P.periodLimit (S^111) x) ∧
    P.divisor.length * (P.signedTerms.length * S^111) ≤ S^129
  have hS : 2 ≤ S := scale_ge_two n
  have hD : P.divisor.Perm Q.divisor := compileTriples_divisor F
  have hT : P.signedTerms.Perm Q.signedTerms := compileTriples_terms F
  have hDiv : P.divisor.length ≤ S^3 := by
    rw [hD.length_eq]
    simpa [gridPlan, Q] using coordinate_count_le n
  have hTerm : P.signedTerms.length ≤ S^15 := by
    rw [hT.length_eq]
    have ht : Fintype.card G.TaggedFace = 2 * Fintype.card G.Face := by simp [PrimeGrid.TaggedFace]
    have hFaces : Fintype.card G.Face ≤ S^14 := card_faces_le n
    calc
      _ = Fintype.card G.TaggedFace := by simp [gridPlan, Q, G]
      _ = 2 * Fintype.card G.Face := ht
      _ ≤ S * S^14 := Nat.mul_le_mul hS hFaces
      _ = S^15 := by rw [← pow_succ']
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha' := hD.mem_iff.mp ha
    simp only [Q, gridPlan, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha'
    obtain ⟨i, rfl⟩ := ha'
    change 0 < G.divisorLength i ∧ _
    have hpos : 0 < G.divisorLength i := by
      cases i with
      | none => exact Nat.prime_two.pos
      | some j => exact G.axisLength_pos j
    refine ⟨hpos, ?_⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have hv' := hT.mem_iff.mp hv
    simp only [Q, gridPlan, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hv'
    obtain ⟨t, rfl⟩ := hv'
    let z := zeroMultiplier G.marker (G.freeCount t.2) (I.lower t.2) (I.upper t.2) t.1
    have hZ : z.natAbs ≤ S^99 := by
      have h := zero_coefficient_le n F t
      rw [← cast_zeroMultiplier I t] at h
      have hz : (z.natAbs : ℚ) = |(z : ℚ)| := by
        by_cases hp : 0 ≤ z
        · have hz' : (z.natAbs : ℤ) = z := by omega
          rw [abs_of_nonneg (by exact_mod_cast hp)]
          simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℚ)) hz'
        · have hz' : (z.natAbs : ℤ) = -z := by omega
          rw [abs_of_neg (by exact_mod_cast (show z < 0 by omega))]
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun k : ℤ => (k : ℚ)) hz'
      exact_mod_cast hz.trans_le h
    have hA : G.divisorLength i ≤ S^12 := divisor_length_le n i
    have hP : G.period t ≤ S^85 := tagged_period_le n t
    change TermFit (S^129) (G.divisorLength i) (S^97+1) (S^111)
      (SignedCycleTerm.ofInteger (G.period t, z))
    exact HistogramBounds_private_histogramTermFits S _ _ z hS hpos hA hP hZ (output_period_le n i t)
  · calc
      P.divisor.length*(P.signedTerms.length*S^111) ≤ S^3*(S^15*S^111) :=
        Nat.mul_le_mul hDiv (Nat.mul_le_mul_right _ hTerm)
      _ = S^129 := by rw [← pow_add, ← pow_add]

theorem histogramMachineBudget_input_bits (f : ValidThreeCNF) :
    scale f.val.numVars ^ 129 ≤ ((2*f.encode.length+4)^4)^129 := by
  have hn : f.val.numVars + 1 ≤ f.encode.length := encodeThreeCNF_numVars_succ_le f.val
  unfold scale identifierCount
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _

end ExplicitDivision.TheoremOne
