module

public import Mathlib
public import ExplicitDivision.FaceRank
public import ExplicitDivision.Section3Grid

/-! An active site's own plane contains a literal code. One comparison
against the padding code replaces enumeration of all literals. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3

theorem fixedRadixDigits_at (b x k i : ℕ) (hi : i < k) :
    (fixedRadixDigits b x k)[i]'(by rwa [fixedRadixDigits_length]) = Section3.digitValue b x i := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [fixedRadixDigits,Section3.digitValue]
    | succ i =>
      have h := ih (x/b) i (by omega)
      simp only [fixedRadixDigits,List.getElem_cons_succ] at *
      rw [h,Section3.digitValue,Section3.digitValue,Nat.div_div_eq_div_mul,← pow_succ']

def literalOfCode (n x : ℕ) (h : x < 2*n) : Lit n :=
  (⟨x/2,Nat.div_lt_of_lt_mul h⟩, x%2 = 1)

theorem literalOfCode_correct (n x : ℕ) (h : x < 2*n) :
    identifierCode (some (literalOfCode n x h)) = x := by
  have hr : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hr with hr|hr <;> simp [identifierCode,literalOfCode,hr,Bool.toNat] <;> omega

def siteOwnDigits (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) : List ℕ :=
  List.ofFn fun i : Fin (digitCount n) => (v.2 (v.1,i)).1.val

theorem siteOwnDigits_length (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    (siteOwnDigits n v).length = digitCount n := by simp [siteOwnDigits]

theorem ActiveSiteCode_private_mem_siteOwnDigits (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    ∀ x ∈ siteOwnDigits n v, x < alphabetSize n := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (v.2 (v.1,i)).1.isLt

theorem standardSite_active_code (n : ℕ) (v : Node (alphabetSize n) (digitCount n)) :
    (standardAddresses n).Active v ↔
      (∀ j, Section3.Path (v.2 j)) ∧ (∀ j, (v.2 (v.1,j)).1 = (v.2 (v.1,j)).2) ∧
      encodeDigits (alphabetSize n) (siteOwnDigits n v) < 2*n := by
  let u := alphabetSize n
  let g := digitCount n
  let a := standardAddresses n
  let ds := siteOwnDigits n v
  have hu : 0 < u := by have := (alphabetSize_spec n).1; omega
  have hg : ds.length = g := siteOwnDigits_length n v
  have hd : fixedRadixDigits u (encodeDigits u ds) g = ds := by
    rw [← hg]
    exact fixedRadixDigits_encodeDigits _ hu _ (ActiveSiteCode_private_mem_siteOwnDigits n v)
  have hdigit (j : Fin g) : Section3.digitValue u (encodeDigits u ds) j.val = (v.2 (v.1,j)).1.val := by
    rw [← fixedRadixDigits_at u (encodeDigits u ds) g j.val j.isLt]
    have h₀ : j.val < (fixedRadixDigits u (encodeDigits u ds) g).length := by simp [j.isLt]
    have h₁ : j.val < ds.length := by simpa only [hg] using j.isLt
    have h := congrArg (fun xs : List ℕ => xs[j.val]?) hd
    simp only [List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h₁, Option.some.injEq] at h
    simpa [ds,siteOwnDigits] using h
  constructor
  · rintro ⟨l,h⟩
    refine ⟨h.1,fun j => ?_,?_⟩
    · rw [h.2 j]
    · have hlt : identifierCode (some l) < u^g :=
        (identifierCode_lt (some l)).trans_le (digitCount_spec n).2
      have he : ds = fixedRadixDigits u (identifierCode (some l)) g := by
        apply List.ext_getElem
        · rw [hg,fixedRadixDigits_length]
        intro i hi hj
        let j : Fin g := ⟨i,by rwa [hg] at hi⟩
        have hh := congrArg (fun p : Fin u × Fin u => p.1.val) (h.2 j)
        change (v.2 (v.1,j)).1.val = Section3.digitValue u (identifierCode (some l)) i at hh
        rw [fixedRadixDigits_at u (identifierCode (some l)) g i j.isLt]
        exact (by simpa [ds,siteOwnDigits,j] using hh)
      change encodeDigits u ds < 2*n
      rw [he,encodeDigits_fixedRadixDigits _ _ _ hu hlt]
      have hl := l.1.isLt
      cases hb : l.2 <;> simp [identifierCode,hb,Bool.toNat] <;> omega
  · rintro ⟨hpath,hdiag,hcode⟩
    let c := encodeDigits u ds
    have hc : c < 2*n := hcode
    let l := literalOfCode n c hc
    refine ⟨l,hpath,?_⟩
    intro j
    have he : (v.2 (v.1,j)).1 = a.word (some l) j := by
      apply Fin.ext
      change (v.2 (v.1,j)).1.val = Section3.digitValue u (identifierCode (some l)) j.val
      rw [literalOfCode_correct n c hc]
      exact (hdigit j).symm
    exact Prod.ext he ((hdiag j).symm.trans he)

end ExplicitDivision.TheoremOne
