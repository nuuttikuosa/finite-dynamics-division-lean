module

public import Mathlib
public import ExplicitDivision.SiteCatalogFromBits
public import ExplicitDivision.HistogramBounds

/-! Reserve the marked rows, the two face digit buffers, and the face
rows after the site arena, using the original input bit length. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.SAT Section3 Section33 Compiler

def markFaceMemoryReserve (L : ℕ) : ℕ :=
  3*(geometryScale L^14*(2*L)+10*L) + 2*(7*(2*L+4)) + 4*geometryScale L^14

def markFaceBudget (L : ℕ) : ℕ :=
  siteCatalogBudget L + markFaceMemoryReserve L + geometryScale L^129

noncomputable def MarkFaceBudget_private_markFaceBudgetPolynomialAt (k : ℕ) : Polynomial ℕ :=
  let t : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  let r := t^4
  siteCatalogBudgetPolynomial +
    (Polynomial.C 3*(r^14*(Polynomial.C 2*Polynomial.X)+Polynomial.C 10*Polynomial.X)
      + Polynomial.C 2*(Polynomial.C 7*t)+Polynomial.C 4*r^14) + r^k

noncomputable def markFaceBudgetPolynomial : Polynomial ℕ := MarkFaceBudget_private_markFaceBudgetPolynomialAt 129

theorem MarkFaceBudget_private_markFaceBudgetPolynomialAt_eval (L k : ℕ) :
    (MarkFaceBudget_private_markFaceBudgetPolynomialAt k).eval L =
      siteCatalogBudget L + markFaceMemoryReserve L + geometryScale L^k := by
  simp only [MarkFaceBudget_private_markFaceBudgetPolynomialAt,markFaceMemoryReserve,geometryScale,
    siteCatalogBudgetPolynomial_eval,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]

theorem markFaceBudgetPolynomial_eval (L : ℕ) :
    markFaceBudgetPolynomial.eval L = markFaceBudget L :=
  MarkFaceBudget_private_markFaceBudgetPolynomialAt_eval L 129

theorem markFaceMemoryReserve_bits (f : ValidThreeCNF) (hn : 0 < f.val.numVars) :
    let F := regularTriples f hn
    3*(canonicalNumericMarks F).length+2*Dimension (digitCount f.val.numVars)+
      4*(canonicalFaceRows F).length ≤ markFaceMemoryReserve f.encode.length := by
  let L := f.encode.length
  have H := exhaustiveGeometryBounds_bits f hn
  unfold markFaceMemoryReserve
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 H.2.2.1)
    (Nat.mul_le_mul_left 2 H.2.2.2)) (Nat.mul_le_mul_left 4 H.1)

theorem markFaceBudget_numeric (f : ValidThreeCNF) :
    scale f.val.numVars^129 ≤ markFaceBudget f.encode.length := by
  exact (histogramMachineBudget_input_bits f).trans (Nat.le_add_left _ _)

end ExplicitDivision.TheoremOne
