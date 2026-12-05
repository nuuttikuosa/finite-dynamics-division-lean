module

public import Mathlib
public import ExplicitDivision.OrderedNumericMarks

/-! Emit one ordered sign mark using the variable index in register 88.
The three digit words are assembled using the fixed pair of planes. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def signKeyExpr (j k d : Fin 3) : Expr :=
  if d = j then .add (.mul (.const 2) (.reg 88)) (.const 1)
  else if d = k then .mul (.const 2) (.reg 88)
  else .mul (.const 2) (.reg 2)

def loadSignKeys (j k : Fin 3) : Program :=
  .seq (.assign 89 (signKeyExpr j k 0))
    (.seq (.assign 90 (signKeyExpr j k 1)) (.assign 91 (signKeyExpr j k 2)))

theorem loadSignKeys_scanFree (j k : Fin 3) : ScanFree (loadSignKeys j k) :=
  ⟨trivial,trivial,trivial⟩

theorem SignMarkWriter_private_signKeyExpr_value (s : Store) (j k d : Fin 3) :
    (signKeyExpr j k d).eval s = signLiteralKey (s 2) (s 88) j.val k.val d.val := by
  simp only [signKeyExpr,signLiteralKey,Fin.val_inj]
  split <;> (try split) <;> rfl

theorem SignMarkWriter_private_signKeyExpr_bounded (B : ℕ) (s : Store) (j k d : Fin 3)
    (hB : 95 ≤ B) (hV : s 88 < s 2) (hN : 2*s 2+1 ≤ B) :
    ExprBoundedIn B s (signKeyExpr j k d) := by
  unfold signKeyExpr
  split <;> (try split) <;> (simp [ExprBoundedIn,Expr.eval]; omega)

theorem loadSignKeys_correct_bounded (B : ℕ) (s : Store) (j k : Fin 3)
    (hB : 95 ≤ B) (hV : s 88 < s 2) (hN : 2*s 2+1 ≤ B) :
    let t := (loadSignKeys j k).eval s
    (t 89 = (signKeys (s 2) (s 88) j.val k.val).1 ∧
      t 90 = (signKeys (s 2) (s 88) j.val k.val).2.1 ∧
      t 91 = (signKeys (s 2) (s 88) j.val k.val).2.2 ∧
      ∀ r, r ≠ 89 → r ≠ 90 → r ≠ 91 → t r = s r) ∧
    ProgramBoundedIn B s (loadSignKeys j k) := by
  let t := writeReg s 89 (signLiteralKey (s 2) (s 88) j.val k.val 0)
  let u := writeReg t 90 (signLiteralKey (s 2) (s 88) j.val k.val 1)
  let v := writeReg u 91 (signLiteralKey (s 2) (s 88) j.val k.val 2)
  have ht (r : ℕ) (hr : r ≠ 89) : t r = s r := writeReg_diff _ _ _ _ hr
  have hu (r : ℕ) (h1 : r ≠ 89) (h2 : r ≠ 90) : u r = s r :=
    (writeReg_diff _ _ _ _ h2).trans (ht _ h1)
  have he0 : (Program.assign 89 (signKeyExpr j k 0)).eval s = t := by
    rw [eval_assign,SignMarkWriter_private_signKeyExpr_value]; rfl
  have he1 : (Program.assign 90 (signKeyExpr j k 1)).eval t = u := by
    rw [eval_assign,SignMarkWriter_private_signKeyExpr_value,ht 2 (by decide),ht 88 (by decide)]
    rfl
  have he2 : (Program.assign 91 (signKeyExpr j k 2)).eval u = v := by
    rw [eval_assign,SignMarkWriter_private_signKeyExpr_value,hu 2 (by decide) (by decide),hu 88 (by decide) (by decide)]
    rfl
  have h0 := SignMarkWriter_private_signKeyExpr_bounded B s j k 0 hB hV hN
  have h1 := SignMarkWriter_private_signKeyExpr_bounded B t j k 1 hB
    (by rwa [ht 2 (by decide),ht 88 (by decide)]) (by rwa [ht 2 (by decide)])
  have h2 := SignMarkWriter_private_signKeyExpr_bounded B u j k 2 hB
    (by rwa [hu 2 (by decide) (by decide),hu 88 (by decide) (by decide)])
    (by rwa [hu 2 (by decide) (by decide)])
  simp only [loadSignKeys,eval_seq,programBoundedIn_seq_iff,he0,he1,he2]
  exact ⟨⟨by simp [v,u,t,signKeys,writeReg_diff],by simp [v,u,signKeys,writeReg_diff],
    by simp [v,signKeys],fun r h1 h2 h3 => (writeReg_diff _ _ _ _ h3).trans (hu r h1 h2)⟩,
    ⟨by omega,h0⟩,⟨by omega,h1⟩,⟨by omega,h2⟩⟩

def signPrimeProgram (j k : Fin 3) : Program :=
  .seq (.assign 65 (readPlanePrime (.const j.val)))
    (.seq (.assign 66 (readPlanePrime (.const k.val))) emitPairInterval)

theorem signPrimeProgram_scanFree (j k : Fin 3) : ScanFree (signPrimeProgram j k) :=
  ⟨trivial,trivial,emitPairInterval_scanFree⟩

theorem signPrimeProgram_correct_bounded (B : ℕ) (s : Store) (p : Fin 3 → ℕ) (j k : Fin 3)
    (hbase : 95 < s 83) (hU : 0 < s 84) (hspan : s 83+6*s 49*s 84+3 ≤ B)
    (hp : PlanePrimesAt s p) :
    let t := (signPrimeProgram j k).eval s
    (t 72 = min (p j) (p k) ∧ t 73 = max (p j) (p k) ∧
      ∀ r, ClauseLimitsKeeps r → t r = s r) ∧ ProgramBoundedIn B s (signPrimeProgram j k) := by
  let t := writeReg s 65 (p j)
  let u := writeReg t 66 (p k)
  have ht (r : ℕ) (hr : r ≠ 65) : t r = s r := writeReg_diff _ _ _ _ hr
  have hu (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 66) : u r = s r :=
    (writeReg_diff _ _ _ _ h2).trans (ht _ h1)
  have hB : 95 ≤ B := by omega
  have hread (w : Store) (hf : ∀ r, r ≠ 65 → w r = s r) (d : Fin 3) :
      (readPlanePrime (.const d.val)).eval w = p d ∧
        ExprBoundedIn B w (readPlanePrime (.const d.val)) := by
    have h83 := hf 83 (by decide)
    have h84 := hf 84 (by decide)
    have h49 := hf 49 (by decide)
    have hd := d.isLt
    refine ⟨?_,readPlanePrime_bounded B w (.const d.val) hB (by rwa [h84]) (by change d.val ≤ B; omega) ?_⟩
    · simp only [readPlanePrime,planePrimeAddress,Expr.eval,h83,h84,h49]
      exact (hf _ (by omega)).trans (hp d)
    · simp only [Expr.eval,h83,h49,h84]
      omega
  have hj := hread s (fun _ _ => rfl) j
  have hk := hread t ht k
  have h0 : (Program.assign 65 (readPlanePrime (.const j.val))).eval s = t := by
    rw [eval_assign,hj.1]
  have h1 : (Program.assign 66 (readPlanePrime (.const k.val))).eval t = u := by
    rw [eval_assign,hk.1]
  have u0 : u 65 = p j := by simp [u,t,writeReg_diff]
  have u1 : u 66 = p k := by simp [u]
  have hh := emitPairInterval_correct_bounded B u (by omega)
  have hmin := hh.1.1
  have hmax := hh.1.2.1
  rw [u0,u1] at hmin hmax
  have hb0 : ProgramBoundedIn B s (.assign 65 (readPlanePrime (.const j.val))) := ⟨by omega,hj.2⟩
  have hb1 : ProgramBoundedIn B t (.assign 66 (readPlanePrime (.const k.val))) := ⟨by omega,hk.2⟩
  simp only [signPrimeProgram,eval_seq,programBoundedIn_seq_iff,h0,h1]
  exact ⟨⟨hmin,hmax,fun r h => (hh.1.2.2 r h.2.2.2.1 h.2.2.2.2).trans (hu r h.1 h.2.1)⟩,
    hb0,hb1,hh.2⟩

def writeSignMark (j k : Fin 3) : Program :=
  .seq (loadSignKeys j k) (.seq planeMarkKeyProgram (.seq (signPrimeProgram j k) pushNumericMark))

theorem writeSignMark_scanFree (j k : Fin 3) : ScanFree (writeSignMark j k) :=
  ⟨loadSignKeys_scanFree j k,planeMarkKeyProgram_scanFree,signPrimeProgram_scanFree j k,pushNumericMark_scanFree⟩

def signRow (u g n v : ℕ) (p : Fin 3 → ℕ) (j k : Fin 3) : NumericMark :=
  ⟨planeLineKey u g (signKeys n v j.val k.val),min (p j) (p k),max (p j) (p k)⟩

set_option maxHeartbeats 1400000 in
theorem writeSignMark_correct_bounded (B a : ℕ) (s : Store) (xs : List NumericMark)
    (p : Fin 3 → ℕ) (j k : Fin 3)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 65) (hspan : s 65+s 49 ≤ B)
    (hbase : 95 < a) (hptr : s 74 = a+3*xs.length) (hcnt : s 75+1 ≤ B)
    (hmark : s 74+3 ≤ B) (hbefore : a+3*xs.length ≤ s 65 ∨ s 65+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSpan : s 83+6*s 49*s 84+3 ≤ B)
    (hpSep : s 65+s 49 ≤ s 83 ∨ s 83+6*s 49*s 84+3 ≤ s 65)
    (hp : PlanePrimesAt s p) (hV : s 88 < s 2) (hN : 2*s 2+1 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hdata : NumericMarksAt s a xs) :
    let m := signRow (s 84) (s 49) (s 2) (s 88) p j k
    let out := (writeSignMark j k).eval s
    (NumericMarksAt out a (xs++[m]) ∧ out 74 = a+3*(xs++[m]).length ∧ out 75 = s 75+1 ∧
      ∀ r, ClauseMarkKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) →
        (r < s 74 ∨ s 74+3 ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s (writeSignMark j k) := by
  let m := signRow (s 84) (s 49) (s 2) (s 88) p j k
  let v := (loadSignKeys j k).eval s
  let t := planeMarkKeyProgram.eval v
  let u := (signPrimeProgram j k).eval t
  have hB : 95 ≤ B := by omega
  have h0 := loadSignKeys_correct_bounded B s j k hB hV hN
  have hv (r : ℕ) (h89 : r ≠ 89) (h90 : r ≠ 90) (h91 : r ≠ 91) : v r = s r :=
    h0.1.2.2.2 r h89 h90 h91
  have hv65 := hv 65 (by decide) (by decide) (by decide)
  have hv49 := hv 49 (by decide) (by decide) (by decide)
  have hv84 := hv 84 (by decide) (by decide) (by decide)
  have hvS := program_eval_storeValuesLe s (loadSignKeys j k) (by omega) hS h0.2
    (loadSignKeys_scanFree j k)
  have h := planeMarkKeyProgram_correct_bounded B v hvS (by rwa [hv65])
    (by rwa [hv65,hv49]) (by rwa [hv84]) (by rwa [hv49]) (by rwa [hv84,hv49])
  have ht (r : ℕ) (hr : r ≤ 95) (hk : PlaneKeyKeeps r)
      (h89 : r ≠ 89) (h90 : r ≠ 90) (h91 : r ≠ 91) : t r = s r :=
    (h.1.2 r hk (Or.inl (by omega))).trans (hv r h89 h90 h91)
  have ht49 := ht 49 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht83 := ht 83 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht84 := ht 84 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpp : PlanePrimesAt t p := by
    intro d
    rw [ht83,ht49,ht84]
    have hd := d.isLt
    have hlo : 95 < s 83+6*s 49*s 84+d.val := by omega
    refine (h.1.2 _ (by unfold PlaneKeyKeeps PlaneWordKeeps StoreDigitRun; omega) ?_).trans
      ((hv _ (by omega) (by omega) (by omega)).trans (hp d))
    rw [hv65,hv49]
    rcases hpSep with hh|hh <;> omega
  have hL := signPrimeProgram_correct_bounded B t p j k (by rwa [ht83]) (by rw [ht84]; omega)
    (by rwa [ht83,ht49,ht84]) hpp
  have hu74 : u 74 = s 74 := (hL.1.2.2 _ (by decide)).trans
    (ht _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hu75 : u 75 = s 75 := (hL.1.2.2 _ (by decide)).trans
    (ht _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hM : NumericMarksAt u a xs := by
    intro i hi
    apply (hdata i hi).frame
    intro d hd
    have hd' : d < 3 := by simpa [NumericMark.words] using hd
    have hlo : 95 < a+3*i+d := by omega
    refine (hL.1.2.2 _ (by unfold ClauseLimitsKeeps; omega)).trans ((h.1.2 _
      (by unfold PlaneKeyKeeps PlaneWordKeeps StoreDigitRun; omega) ?_).trans
      (hv _ (by omega) (by omega) (by omega)))
    rw [hv65,hv49]
    rcases hbefore with hh|hh <;> omega
  have huKey : u 78 = m.key := by
    have h89 : v 89 = (signKeys (s 2) (s 88) j.val k.val).1 := h0.1.1
    have h90 : v 90 = (signKeys (s 2) (s 88) j.val k.val).2.1 := h0.1.2.1
    have h91 : v 91 = (signKeys (s 2) (s 88) j.val k.val).2.2 := h0.1.2.2.1
    have he : t 78 = planeLineKey (v 84) (v 49) (v 89,v 90,v 91) := h.1.1
    rw [hv84,hv49,h89,h90,h91] at he
    exact (hL.1.2.2 _ (by decide)).trans he
  have hW := pushNumericMark_append (B := B) hM (hu74.trans hptr) hbase
    (by rwa [hu74]) (by rwa [hu75]) huKey hL.1.1 hL.1.2.1
  simp only [writeSignMark,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨hW.1.1,hW.1.2.1,hW.1.2.2.1.trans (congrArg (·+1) hu75),?_⟩,
    h0.2,h.2,hL.2,hW.2⟩
  intro r hr hr' hzone
  obtain ⟨hkey,hLk,hP,h89,h90,h91⟩ := hr
  exact (hW.1.2.2.2 r hP h89 h90 h91 (by rwa [hu74])).trans
    ((hL.1.2.2 r hLk).trans ((h.1.2 r hkey (by rwa [hv65,hv49])).trans (hv r h89 h90 h91)))

end ExplicitDivision.TheoremOne
