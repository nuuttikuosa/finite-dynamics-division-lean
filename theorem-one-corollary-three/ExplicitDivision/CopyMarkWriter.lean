module

public import Mathlib
public import ExplicitDivision.CopyLineKey
public import ExplicitDivision.PushNumericMark
public import ExplicitDivision.ClauseMarkWriter

/-! Emit the copy mark after the parent search has identified the free
coordinate and looked up the two endpoint primes. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

theorem numericCopyMark_fromBody {n u g : ℕ} (a : Addresses n u g)
    (F : List (Triple n)) (v : Node u g) (l : Lit n) (hv : a.InCopy v l)
    (hr : v ≠ a.root v.1 l) :
    let w := a.parent v l hv hr
    let j := some w.coordinate
    let p := primeAt (primeTable u g) j (get v j)
    let q := primeAt (primeTable u g) j (get w.node j)
    numericMark (computeMark a (primeTable u g) (activeNodes a) (.copy v l hv hr : a.Instruction F)) =
      ⟨copyBodyKey u (axisNumber g j).val v.1.val
        ((packedSitePairs v).flatMap (fun x => [x.2.1,x.2.2])), min p q, max p q⟩ := by
  intro w j p q
  change NumericMark.mk (numericFaceKey (rawLine j v)) (min p q) (max p q) = _
  rw [show j = some w.coordinate from rfl,copyBodyKey_rawLine]

def copyEndpointInterval : Program :=
  .seq (.assign 65 (.reg 58)) (.seq (.assign 66 (.reg 59)) emitPairInterval)

def writeCopyMark : Program := .seq copyKeyProgram (.seq copyEndpointInterval pushNumericMark)

theorem writeCopyMark_scanFree : ScanFree writeCopyMark :=
  ⟨copyKeyProgram_scanFree,⟨trivial,trivial,emitPairInterval_scanFree⟩,pushNumericMark_scanFree⟩

abbrev CopyMarkKeeps (r : ℕ) : Prop :=
  CopyKeyKeeps r ∧ ClauseLimitsKeeps r ∧ TripleWriterKeeps r ∧ r ≠ 89 ∧ r ≠ 90 ∧ r ≠ 91

set_option maxHeartbeats 1100000 in
theorem writeCopyMark_correct_bounded (B a : ℕ) (s : Store) (ds : List ℕ)
    (xs : List NumericMark) (hS : StoreValuesLe B s) (hbase : 95 < s 65)
    (hlen : s 49 = ds.length) (hspan : s 65+ds.length ≤ B)
    (hD : NatWords s (s 65) ds) (hDigits : ∀ d ∈ ds, d < s 84)
    (hRadix : s 84+1 ≤ B) (hPlane : s 55 < 3) (hP : 4*(s 84+1)^ds.length ≤ B)
    (hA : 95 < a) (hPtr : s 74 = a+3*xs.length) (hCount : s 75+1 ≤ B) (hCap : s 74+3 ≤ B)
    (hData : NumericMarksAt s a xs) :
    let out := writeCopyMark.eval s
    let m : NumericMark := ⟨copyBodyKey (s 84) (s 64) (s 55) ds,
      min (s 58) (s 59),max (s 58) (s 59)⟩
    (NumericMarksAt out a (xs++[m]) ∧ out 74 = a+3*(xs++[m]).length ∧ out 75 = s 75+1 ∧
      ∀ r, CopyMarkKeeps r → (r < s 74 ∨ s 74+3 ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s writeCopyMark := by
  let m : NumericMark := ⟨copyBodyKey (s 84) (s 64) (s 55) ds,
    min (s 58) (s 59),max (s 58) (s 59)⟩
  let t := copyKeyProgram.eval s
  let u := writeReg (writeReg t 65 (s 58)) 66 (s 59)
  let w := emitPairInterval.eval u
  have hB : 95 ≤ B := by omega
  have hK := copyKeyProgram_correct_bounded B s ds hS hbase hlen hspan hD hDigits hRadix hPlane hP
  have ht58 : t 58 = s 58 := hK.1.2 _ (by decide)
  have ht59 : t 59 = s 59 := hK.1.2 _ (by decide)
  have eU : (Program.assign 66 (.reg 59)).eval ((Program.assign 65 (.reg 58)).eval t) = u := by
    simp [eval_assign,Expr.eval,writeReg_diff,ht58,ht59,u]
  have hu65 : u 65 = s 58 := by simp [u,writeReg_diff]
  have hu66 : u 66 = s 59 := by simp [u]
  have hu (r : ℕ) (h65 : r ≠ 65) (h66 : r ≠ 66) : u r = t r :=
    (writeReg_diff _ _ _ _ h66).trans (writeReg_diff _ _ _ _ h65)
  have hI := emitPairInterval_correct_bounded B u (by omega)
  have hMin : w 72 = m.lower := hI.1.1.trans (by rw [hu65,hu66])
  have hMax : w 73 = m.upper := hI.1.2.1.trans (by rw [hu65,hu66])
  have hF (r : ℕ) (hr : ClauseLimitsKeeps r) : w r = t r :=
    (hI.1.2.2 _ hr.2.2.2.1 hr.2.2.2.2).trans (hu _ hr.1 hr.2.1)
  have he : copyEndpointInterval.eval t = w := by simp only [copyEndpointInterval,eval_seq,eU,w]
  have hb : ProgramBoundedIn B t copyEndpointInterval := by
    simp only [copyEndpointInterval,programBoundedIn_seq_iff,eU]
    have h0 : ProgramBoundedIn B t (.assign 65 (.reg 58)) := ⟨by omega,show 58 ≤ B by omega⟩
    have h1 : ProgramBoundedIn B ((Program.assign 65 (.reg 58)).eval t) (.assign 66 (.reg 59)) :=
      ⟨by omega,show 59 ≤ B by omega⟩
    exact ⟨h0,h1,hI.2⟩
  have hw74 : w 74 = s 74 := (hF _ (by decide)).trans (hK.1.2 _ (by decide))
  have hw75 : w 75 = s 75 := (hF _ (by decide)).trans (hK.1.2 _ (by decide))
  have hw78 : w 78 = m.key := (hF _ (by decide)).trans hK.1.1
  have hW : NumericMarksAt w a xs := by
    intro i hi
    apply (hData i hi).frame
    intro j hj
    have hR : 95 < a+3*i+j := by omega
    exact (hF _ (by unfold ClauseLimitsKeeps; omega)).trans (hK.1.2 _ (by unfold CopyKeyKeeps; omega))
  have hc : w 74+3 ≤ B := hw74.symm ▸ hCap
  have hn : w 75+1 ≤ B := hw75.symm ▸ hCount
  have hOut := pushNumericMark_append (B := B) hW (hw74.trans hPtr) hA hc hn hw78 hMin hMax
  have hEval : copyEndpointInterval.eval (copyKeyProgram.eval s) = w := he
  simp only [writeCopyMark,eval_seq,programBoundedIn_seq_iff,hEval]
  refine ⟨⟨hOut.1.1,hOut.1.2.1,hOut.1.2.2.1.trans (congrArg (·+1) hw75),?_⟩,hK.2,hb,hOut.2⟩
  intro r hr hr'
  rcases hr with ⟨h1,h2,h3,h89,h90,h91⟩
  exact (hOut.1.2.2.2 r h3 h89 h90 h91 (hw74.symm ▸ hr')).trans ((hF r h2).trans (hK.1.2 r h1))

end ExplicitDivision.TheoremOne
