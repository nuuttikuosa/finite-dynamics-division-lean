module

public import Mathlib
public import ExplicitDivision.CanonicalDefault
public import ExplicitDivision.MarkedIntervalsSpec

/-! Compute the canonical interval for one face from the site and mark
tables. No interval or weight is supplied as a numeric input. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section3 Compiler

def resolveFaceBounds : Program := .seq defaultFaceUpper scanMarkedIntervals

theorem resolveFaceBounds_scanFree : ScanFree resolveFaceBounds :=
  ⟨defaultFaceUpper_scanFree,scanMarkedIntervals_scanFree⟩

set_option maxHeartbeats 1500000 in
theorem resolveFaceBounds_correct_bounded {n : ℕ} (F : List (Triple n))
    (f : RawFace (alphabetSize n) (digitCount n)) (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s)
    (hdefault : let t := defaultFaceUpper.eval s
      (t 73 = ((canonicalWeightRows f).map activeWeight).sum ∧
        ∀ r, r ≠ 58 → r ≠ 73 → r ≠ 82 → r ≠ 91 → r ≠ 93 → t r = s r) ∧
      ProgramBoundedIn B s defaultFaceUpper)
    (hbase : 95 < s 76) (hn : s 77 = (canonicalNumericMarks F).length)
    (hspan : s 76+3*(canonicalNumericMarks F).length ≤ B)
    (hdata : NumericMarksAt s (s 76) (canonicalNumericMarks F))
    (hkey : s 78 = numericFaceKey f) :
    let t := resolveFaceBounds.eval s
    (t 72 = (canonicalFaceRow F f).lower ∧ t 73 = (canonicalFaceRow F f).upper) ∧
      ProgramBoundedIn B s resolveFaceBounds := by
  let t := defaultFaceUpper.eval s
  have hB : 95 ≤ B := by omega
  have htS : StoreValuesLe B t :=
    program_eval_storeValuesLe s defaultFaceUpper (by omega) hS hdefault.2 defaultFaceUpper_scanFree
  have h76 : t 76 = s 76 := hdefault.1.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h77 : t 77 = s 77 := hdefault.1.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h78 : t 78 = s 78 := hdefault.1.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have htD : NumericMarksAt t (t 76) (canonicalNumericMarks F) := by
    rw [h76]
    intro i hi
    apply (hdata i hi).frame
    intro j hj
    exact hdefault.1.2 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs := scanMarkedIntervals_correct_bounded B t (canonicalNumericMarks F) htS
    (by rwa [h76]) (h77.trans hn) (by rwa [h76]) htD
  have ht73 : t 73 = fullWeight (primeTable (alphabetSize n) (digitCount n))
      (activeNodes (standardAddresses n)) f :=
    hdefault.1.1.trans (canonicalWeightRows_sum f)
  have hlim : selectLimits (canonicalNumericMarks F) (t 78) (t 73) =
      ((canonicalFaceRow F f).lower,(canonicalFaceRow F f).upper) := by
    rw [h78,hkey,ht73,selectLimits_canonical]
  simp only [resolveFaceBounds,eval_seq,programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s defaultFaceUpper ∧ ProgramBoundedIn B t scanMarkedIntervals
  exact ⟨⟨hs.1.1.trans (congrArg Prod.fst hlim),hs.1.2.1.trans (congrArg Prod.snd hlim)⟩,
    hdefault.2,hs.2⟩

end ExplicitDivision.TheoremOne
