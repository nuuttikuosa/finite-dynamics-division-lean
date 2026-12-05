module

public import Mathlib
public import ExplicitDivision.SignMarkLoop

/-! Complete the canonical mark buffer from its copy prefix. The clause
input stays in the normalized order, including repeated clauses. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def appendSignAndClauseMarks : Program := .seq appendSignMarks appendClauseMarks

theorem appendSignAndClauseMarks_scanFree : ScanFree appendSignAndClauseMarks :=
  ⟨appendSignMarks_scanFree,appendClauseMarks_scanFree⟩

set_option maxHeartbeats 1500000 in
theorem appendSignAndClauseMarks_correct_bounded {n : ℕ} (F : List (Triple n)) (B a : ℕ)
    (s : Store) (hS : StoreValuesLe B s)
    (hN : s 2 = n) (hU : s 84 = alphabetSize n) (hG : s 49 = digitCount n)
    (hNcap : 2*n+1 ≤ B) (hPower : 4*(alphabetSize n+1)^(6*digitCount n) ≤ B)
    (hGE : 1 ≤ digitCount n) (hUE : 3 ≤ alphabetSize n)
    (hInput : 95 < s 71) (hTriples : TripleRowsAt s (s 71) (F.map tripleKeys))
    (hNumClauses : s 44 = F.length) (hSrc : s 71+3*F.length ≤ s 42)
    (hbuf : 95 < s 42) (hbufptr : s 65 = s 42) (hbase : 95 < a)
    (hptr : s 74 = a+3*(compilerCopyMarks F).length)
    (hcnt : s 75 = (compilerCopyMarks F).length)
    (hcap : a+3*((compilerCopyMarks F).length+6*n+F.length) ≤ B) (hsep : s 42+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSep : s 83+6*s 49*s 84+3 ≤ s 42)
    (hp : PlanePrimesAt s (planePrimes (alphabetSize n) (digitCount n)))
    (hP : (planePrimes (alphabetSize n) (digitCount n)) 0+
      (planePrimes (alphabetSize n) (digitCount n)) 1+
      (planePrimes (alphabetSize n) (digitCount n)) 2 ≤ B)
    (hdata : NumericMarksAt s a (compilerCopyMarks F)) :
    let out := appendSignAndClauseMarks.eval s
    (NumericMarksAt out a (canonicalNumericMarks F) ∧
      out 74 = a+3*(canonicalNumericMarks F).length ∧ out 75 = (canonicalNumericMarks F).length ∧
      ∀ r, ClauseLoopKeeps r → (r < s 42 ∨ s 42+s 49 ≤ r) →
        (r < s 74 ∨ a+3*((compilerCopyMarks F).length+6*n+F.length) ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s appendSignAndClauseMarks := by
  let p := planePrimes (alphabetSize n) (digitCount n)
  let pre := compilerCopyMarks F
  change a+3*(pre.length+6*n+F.length) ≤ B at hcap
  change s 74 = a+3*pre.length at hptr
  let ys := pre ++ canonicalSignMarks n
  let z := appendSignMarks.eval s
  have h := appendSignMarks_correct_bounded B a s pre p hS (by rwa [hbufptr]) hbufptr
    hbase hptr hcnt (by rw [hN]; omega) (by rwa [hbufptr]) hpal (by rwa [hbufptr]) hp
    (by rwa [hN]) (by rwa [hU]) (by rwa [hG]) (by rwa [hU,hG]) hdata
  have hDefinitions :
      (List.range (s 2)).flatMap (fun v =>
        orderedSignPairs.map (fun (j,k) => signRow (s 84) (s 49) (s 2) v p j k)) =
        canonicalSignMarks n := by
    rw [hN,hG,hU]
    rfl
  have hlen : (canonicalSignMarks n).length = 6*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold canonicalSignMarks
      -- The weights depend on the problem size. The length does not.
      simp [List.length_flatMap,orderedSignPairs,Nat.mul_comm]
  have hY : ys.length = pre.length+6*n := by simp [ys,hlen]
  have hZ := h.1.1
  have hZ74 := h.1.2.1
  have hZ75 := h.1.2.2.1
  rw [hDefinitions] at hZ hZ74 hZ75
  have hfr (r : ℕ) (hk : ClauseLoopKeeps r) (hz : r < s 42 ∨ s 42+s 49 ≤ r)
      (hm : r < s 74 ∨ a+3*(pre.length+6*n) ≤ r) : z r = s r :=
    h.1.2.2.2.2 r hk (by rwa [hbufptr]) (by rwa [hN,← hptr])
  have low (r : ℕ) (hr : r ≤ 95) (hk : ClauseLoopKeeps r) : z r = s r :=
    hfr r hk (Or.inl (by omega)) (Or.inl (by omega))
  have hz42 := low 42 (by decide) (by decide)
  have hz49 := low 49 (by decide) (by decide)
  have hz71 := low 71 (by decide) (by decide)
  have hz83 := low 83 (by decide) (by decide)
  have hz84 := low 84 (by decide) (by decide)
  have hz44 := low 44 (by decide) (by decide)
  have hzS := program_eval_storeValuesLe s appendSignMarks (by omega) hS h.2 appendSignMarks_scanFree
  have above (r : ℕ) (hr : 95 < r) : ClauseLoopKeeps r := by
    unfold ClauseLoopKeeps ClauseMarkKeeps PlaneKeyKeeps PlaneWordKeeps StoreDigitRun
      ClauseLimitsKeeps TripleWriterKeeps
    omega
  have hp' : PlanePrimesAt z p := by
    intro j
    rw [hz83,hz49,hz84]
    have hj := j.isLt
    exact (hfr _ (above _ (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans (hp j)
  have htr : TripleRowsAt z (z 71) (F.map tripleKeys) := by
    rw [hz71]
    intro i hi
    apply (hTriples i hi).frame
    intro j hj
    have hj' : j < 3 := by simpa [KeyTriple.words] using hj
    have hi' : i < F.length := by simpa using hi
    exact hfr _ (above _ (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hB := appendClauseMarks_correct_bounded B a z ys (F.map tripleKeys) p hzS
    (by rwa [hz42]) hbase (by rwa [hz71]) (by rw [hz71,hz42,List.length_map]; exact hSrc)
    (by rwa [hz42,hz49]) (by rwa [hz83]) (by rwa [hz83,hz49,hz84,hz42]) hp' hP
    (by rwa [hz84,hU]) (by rwa [hz49,hG]) (by rwa [hz84,hz49,hU,hG])
    (by rw [hz44,List.length_map]; exact hNumClauses) hZ75 hZ74
    (by rw [hY,List.length_map]; exact hcap) htr hZ
  have hm : ys ++ (F.map tripleKeys).map (clauseMarkOfKeys (z 84) (z 49) p) =
      canonicalNumericMarks F := by
    rw [hz84,hz49,hU,hG,canonicalNumericMarks_in_order]
    simp only [ys,pre,canonicalClauseMarks,List.map_map]
    rfl
  have hrows := hB.1.1
  have hptr' := hB.1.2.1
  have hcnt' := hB.1.2.2.1
  rw [hm] at hrows hptr' hcnt'
  simp only [appendSignAndClauseMarks,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨hrows,hptr',hcnt',?_⟩,h.2,hB.2⟩
  intro r hr hout hout'
  change r < s 74 ∨ a+3*(pre.length+6*n+F.length) ≤ r at hout'
  exact (hB.1.2.2.2 r hr (by rwa [hz42,hz49]) (by rw [hY,List.length_map]; omega)).trans
    (hfr r hr hout (by omega))

end ExplicitDivision.TheoremOne
