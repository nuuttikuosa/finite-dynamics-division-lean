module

public import Mathlib
public import ExplicitDivision.FaceRowsMachine

/-! Emit the false-tag terms followed by the true-tag terms, in the same
order as the mathematical compiler. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def termsOfFaceRows (xs : List FaceRow) : List SignedCycleTerm :=
  xs.map (FaceRow.term false) ++ xs.map (FaceRow.term true)

theorem TermData.append {s : Store} {p : ℕ} {xs ys : List SignedCycleTerm}
    (ha : TermData s p xs) (hb : TermData s (p+3*xs.length) ys) :
    TermData s p (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact ha i h
  · rw [List.getElem_append_right (by omega)]
    have h' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have hidx : p+3*xs.length+3*(i-xs.length) = p+3*i := by omega
    simpa only [hidx] using hb (i-xs.length) h'

def beginTerms : Program := .seq (.assign 74 (.reg 60)) (.assign 71 (.const 0))

def endTerms : Program := .assign 63 (.mul (.const 2) (.reg 94))

def emitAllFaceTerms : Program :=
  .seq beginTerms (.seq emitFaceRows (.seq (.assign 71 (.const 1)) (.seq emitFaceRows endTerms)))

theorem emitAllFaceTerms_scanFree : ScanFree emitAllFaceTerms :=
  ⟨⟨trivial,trivial⟩,emitFaceRows_scanFree,trivial,emitFaceRows_scanFree,trivial⟩

theorem emitAllFaceTerms_correct_bounded (B : ℕ) (s : Store) (xs : List FaceRow)
    (hs : StoreValuesLe B s) (hbase : planScratchEnd < s 92) (hn : s 94 = xs.length)
    (hdata : FaceRowData s (s 92) xs) (hsep : s 92+4*xs.length ≤ s 60)
    (hcap : s 60+6*xs.length ≤ B)
    (hvals : ∀ x ∈ xs, 2*x.period ≤ B ∧ 2*x.lower ≤ B ∧ 2*x.upper ≤ B) :
    let t := emitAllFaceTerms.eval s
    (t 63 = (termsOfFaceRows xs).length ∧ TermData t (s 60) (termsOfFaceRows xs) ∧
      ∀ r, FaceRowKeeps r → r ≠ 71 → r ≠ 93 → r ≠ 63 →
        (r < s 60 ∨ s 60+6*xs.length ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s emitAllFaceTerms := by
  let a := s 60
  let n := xs.length
  let t := beginTerms.eval s
  let u := emitFaceRows.eval t
  let v := writeReg u 71 1
  let w := emitFaceRows.eval v
  have hbase' : 95 < s 92 := hbase
  have ha : 95 < a := by omega
  have hB : 95 ≤ B := by omega
  have hf (r : ℕ) (h : 95 < r) : FaceRowKeeps r :=
    ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
  have htF (r : ℕ) (h74 : r ≠ 74) (h71 : r ≠ 71) : t r = s r := by
    simp [t,beginTerms,eval_seq,eval_assign,Expr.eval,writeReg_diff,h74,h71]
  have ht92 : t 92 = s 92 := htF 92 (by decide) (by decide)
  have ht94 : t 94 = n := (htF 94 (by decide) (by decide)).trans hn
  have ht74 : t 74 = a := by simp [t,beginTerms,eval_seq,eval_assign,Expr.eval,writeReg_diff,a]
  have ht71 : t 71 = false.toNat := by simp [t,beginTerms,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have htB : ProgramBoundedIn B s beginTerms :=
    ⟨⟨show 74 ≤ B by omega,show 60 ≤ B by omega⟩,show 71 ≤ B by omega,show 0 ≤ B by omega⟩
  have htS := program_eval_storeValuesLe s beginTerms (by omega) hs htB (by exact ⟨trivial,trivial⟩)
  have htD : FaceRowData t (t 92) xs := by
    intro i hi
    rw [ht92]
    apply (hdata i hi).frame
    intro j hj
    exact htF _ (by omega) (by omega)
  obtain ⟨⟨huAddr,huD,huF⟩,huB⟩ := emitFaceRows_correct_bounded B t xs false htS
    (by rwa [ht92]) (by rw [ht92,ht74]; exact hsep) (by rw [ht74]; omega) htD ht71 ht94 hvals
  have hu74 : u 74 = a+3*n := by simpa only [ht74] using huAddr
  have huS := program_eval_storeValuesLe t emitFaceRows (by omega) htS huB emitFaceRows_scanFree
  have hvS : StoreValuesLe B v := storeValuesLe_writeReg huS 71 (by omega)
  have hvF (r : ℕ) (hr : FaceRowKeeps r) (h71 : r ≠ 71) (h93 : r ≠ 93)
      (hl : r < a ∨ a+3*n ≤ r) : v r = s r :=
    (writeReg_diff _ _ _ _ h71).trans
      ((huF r hr h93 (by rwa [ht74])).trans (htF r hr.2.2.2.2 h71))
  have hv92 : v 92 = s 92 := hvF _ (by decide) (by decide) (by decide) (Or.inl (by omega))
  have hv94 : v 94 = n :=
    (hvF _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans hn
  have hv74 : v 74 = a+3*n := (writeReg_diff _ _ _ _ (by decide)).trans hu74
  have hv71 : v 71 = true.toNat := writeReg_same _ _ _
  have hvD : FaceRowData v (v 92) xs := by
    intro i hi
    rw [hv92]
    apply (hdata i hi).frame
    intro j hj
    have h' : j < 4 := by simpa [FaceRow.words] using hj
    exact hvF _ (hf _ (by omega)) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨⟨_,hwD,hwF⟩,hwB⟩ := emitFaceRows_correct_bounded B v xs true hvS
    (by rwa [hv92]) (by rw [hv92,hv74]; omega) (by rw [hv74]; omega) hvD hv71 hv94 hvals
  have hw94 : w 94 = n := by
    exact (hwF 94 (by decide) (by decide) (Or.inl (by omega))).trans hv94
  let z := writeReg w 63 (2*n)
  have he : endTerms.eval w = z := by simp only [endTerms,eval_assign,Expr.eval,hw94,z]
  have hzF (r : ℕ) (hr : r ≠ 63) : z r = w r := writeReg_diff _ _ _ _ hr
  have hE : ProgramBoundedIn B w endTerms :=
    ⟨show 63 ≤ B by omega,show 2 ≤ B by omega,show 94 ≤ B by omega,show 2*w 94 ≤ B by omega⟩
  have h1 : TermData z a (xs.map (FaceRow.term false)) := by
    intro i hi
    have hi' : i < n := by simpa [n] using hi
    have hh := huD i hi
    simp only [ht74] at hh
    have hz (r : ℕ) (h1 : 95 < r) (h2 : r < a+3*n) : z r = u r :=
      (hzF r (by omega)).trans
        ((hwF r (hf _ h1) (by omega) (Or.inl (by omega))).trans (writeReg_diff _ _ _ _ (by omega)))
    exact ⟨(hz _ (by omega) (by omega)).trans hh.1,(hz _ (by omega) (by omega)).trans hh.2.1,
      (hz _ (by omega) (by omega)).trans hh.2.2⟩
  have h2 : TermData z (a+3*(xs.map (FaceRow.term false)).length) (xs.map (FaceRow.term true)) := by
    intro i hi
    have hh := hwD i hi
    simp only [List.length_map,hv74] at hh ⊢
    exact ⟨(hzF _ (by omega)).trans hh.1,(hzF _ (by omega)).trans hh.2.1,(hzF _ (by omega)).trans hh.2.2⟩
  simp only [emitAllFaceTerms,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  change ((endTerms.eval w) 63 = _ ∧ TermData (endTerms.eval w) _ _ ∧ _) ∧
    ProgramBoundedIn B s beginTerms ∧ ProgramBoundedIn B t emitFaceRows ∧
      ProgramBoundedIn B u (.assign 71 (.const 1)) ∧ ProgramBoundedIn B v emitFaceRows ∧
      ProgramBoundedIn B w endTerms
  rw [he]
  refine ⟨⟨?_,h1.append h2,?_⟩,htB,huB,⟨show 71 ≤ B by omega,show 1 ≤ B by omega⟩,hwB,hE⟩
  · simp [z,termsOfFaceRows,n,Nat.two_mul]
  · intro r hr hr' hr'' h63 ho
    exact (hzF _ h63).trans ((hwF _ hr hr'' (by rcases ho with h|h <;> omega)).trans
      (hvF _ hr hr' hr'' (by rcases ho with h|h <;> omega)))

end ExplicitDivision.TheoremOne
