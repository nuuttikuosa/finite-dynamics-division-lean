module

public import Mathlib
public import ExplicitDivision.PlaneMarkKey
public import ExplicitDivision.PushNumericMark
public import ExplicitDivision.PrimeIntervalsMachine
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Emit a clause's marked row from its three literal identifiers and the
last block of the computed prime palette. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def planePrimeAddress (j : Expr) : Expr :=
  .add (.add (.reg 83) (.mul (.mul (.const 6) (.reg 49)) (.reg 84))) j

def readPlanePrime (j : Expr) : Expr := .regInd (planePrimeAddress j)

def PlanePrimesAt (s : Store) (p : Fin 3 → ℕ) : Prop :=
  ∀ j : Fin 3, s (s 83+6*s 49*s 84+j.val) = p j

theorem readPlanePrime_bounded (B : ℕ) (s : Store) (e : Expr)
    (hB : 95 ≤ B) (hU : 0 < s 84) (h : ExprBoundedIn B s e)
    (haddr : s 83+6*s 49*s 84+e.eval s ≤ B) :
    ExprBoundedIn B s (readPlanePrime e) := by
  have hg : 6*s 49 ≤ B := by
    have h' : 6*s 49 ≤ 6*s 49*s 84 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (6*s 49) (show 1 ≤ s 84 by omega)
    exact h'.trans (by omega)
  exact ⟨⟨⟨show 83 ≤ B by omega,
    ⟨⟨show 6 ≤ B by omega,show 49 ≤ B by omega,hg⟩,show 84 ≤ B by omega,
      show 6*s 49*s 84 ≤ B by omega⟩,show s 83+6*s 49*s 84 ≤ B by omega⟩,h,haddr⟩,haddr⟩

def loadClausePrimes : Program :=
  .seq (.assign 65 (readPlanePrime (.const 0)))
    (.seq (.assign 66 (readPlanePrime (.const 1))) (.assign 67 (readPlanePrime (.const 2))))

def clausePrimeProgram : Program := .seq loadClausePrimes emitClauseInterval

theorem clausePrimeProgram_scanFree : ScanFree clausePrimeProgram :=
  ⟨⟨trivial,trivial,trivial⟩,emitClauseInterval_scanFree⟩

abbrev ClauseLimitsKeeps (r : ℕ) : Prop :=
  r ≠ 65 ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 72 ∧ r ≠ 73

theorem clausePrimeProgram_correct_bounded (B : ℕ) (s : Store) (p : Fin 3 → ℕ)
    (hbase : 95 < s 83) (hU : 0 < s 84) (hspan : s 83+6*s 49*s 84+3 ≤ B)
    (hp : PlanePrimesAt s p) (hval : p 0+p 1+p 2 ≤ B) :
    let t := clausePrimeProgram.eval s
    (t 72 = (clausePrimeLimits p).1 ∧ t 73 = (clausePrimeLimits p).2 ∧
      ∀ r, ClauseLimitsKeeps r → t r = s r) ∧ ProgramBoundedIn B s clausePrimeProgram := by
  let t := writeReg s 65 (p 0)
  let u := writeReg t 66 (p 1)
  let v := writeReg u 67 (p 2)
  have hB : 95 ≤ B := by omega
  have ht (r : ℕ) (hr : r ≠ 65) : t r = s r := writeReg_diff _ _ _ _ hr
  have hu (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 66) : u r = s r :=
    (writeReg_diff _ _ _ _ h2).trans (ht _ h1)
  have hv (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 66) (h3 : r ≠ 67) : v r = s r :=
    (writeReg_diff _ _ _ _ h3).trans (hu _ h1 h2)
  have hread (w : Store) (hf : ∀ r, r = 83 ∨ r = 84 ∨ r = 49 ∨ 95 < r → w r = s r)
      (j : Fin 3) : (readPlanePrime (.const j.val)).eval w = p j ∧
        ExprBoundedIn B w (readPlanePrime (.const j.val)) := by
    have h83 := hf 83 (by simp)
    have h84 := hf 84 (by simp)
    have h49 := hf 49 (by simp)
    have hr : 95 < s 83+6*s 49*s 84+j.val := by omega
    refine ⟨?_,?_⟩
    · simp only [readPlanePrime,planePrimeAddress,Expr.eval,h83,h84,h49]
      exact (hf _ (Or.inr (Or.inr (Or.inr hr)))).trans (hp j)
    · have hJ := j.isLt
      have hcap : w 83+6*w 49*w 84+j.val ≤ B := by rw [h83,h84,h49]; omega
      have hh : 6*w 49 ≤ 6*w 49*w 84 := by
        simpa [h84] using Nat.mul_le_mul_left (6*w 49) (show 1 ≤ w 84 by omega)
      exact ⟨⟨⟨show 83 ≤ B by omega,
        ⟨⟨show 6 ≤ B by omega,show 49 ≤ B by omega,hh.trans (by omega)⟩,show 84 ≤ B by omega,
          show 6*w 49*w 84 ≤ B by omega⟩,show w 83+6*w 49*w 84 ≤ B by omega⟩,
        show j.val ≤ B by omega,hcap⟩,hcap⟩
  have h0 := hread s (fun _ _ => rfl) 0
  have h1 := hread t (fun r hr => ht r (by rcases hr with h|h|h|h <;> omega)) 1
  have h2 := hread u (fun r hr => hu r (by rcases hr with h|h|h|h <;> omega)
    (by rcases hr with h|h|h|h <;> omega)) 2
  have he0 : (Program.assign 65 (readPlanePrime (.const 0))).eval s = t := by
    rw [eval_assign,show (readPlanePrime (.const 0)).eval s = p 0 from h0.1]
  have he1 : (Program.assign 66 (readPlanePrime (.const 1))).eval t = u := by
    rw [eval_assign,show (readPlanePrime (.const 1)).eval t = p 1 from h1.1]
  have he2 : (Program.assign 67 (readPlanePrime (.const 2))).eval u = v := by
    rw [eval_assign,show (readPlanePrime (.const 2)).eval u = p 2 from h2.1]
  have v0 : v 65 = p 0 := by simp [v,u,t,writeReg_diff]
  have v1 : v 66 = p 1 := by simp [v,u,writeReg_diff]
  have v2 : v 67 = p 2 := by simp [v]
  have hh := emitClauseInterval_correct_bounded B v (by omega) (by rwa [v0,v1,v2])
  have hb0 : ProgramBoundedIn B s (.assign 65 (readPlanePrime (.const 0))) := ⟨by omega,h0.2⟩
  have hb1 : ProgramBoundedIn B t (.assign 66 (readPlanePrime (.const 1))) := ⟨by omega,h1.2⟩
  have hb2 : ProgramBoundedIn B u (.assign 67 (readPlanePrime (.const 2))) := ⟨by omega,h2.2⟩
  simp only [clausePrimeProgram,loadClausePrimes,eval_seq,programBoundedIn_seq_iff,he0,he1,he2]
  have hl := hh.1.1
  have hr := hh.1.2.1
  rw [v0,v1,v2] at hl hr
  exact ⟨⟨hl,hr,fun r h => (hh.1.2.2 r h.2.2.2.1 h.2.2.2.2).trans
    (hv r h.1 h.2.1 h.2.2.1)⟩,
    ⟨hb0,hb1,hb2⟩,hh.2⟩

def clauseMarkOfKeys (u g : ℕ) (p : Fin 3 → ℕ) (ks : KeyTriple) : NumericMark :=
  ⟨planeLineKey u g ks,(clausePrimeLimits p).1,(clausePrimeLimits p).2⟩

def writeClauseMark : Program := .seq planeMarkKeyProgram (.seq clausePrimeProgram pushNumericMark)

theorem writeClauseMark_scanFree : ScanFree writeClauseMark :=
  ⟨planeMarkKeyProgram_scanFree,clausePrimeProgram_scanFree,pushNumericMark_scanFree⟩

abbrev ClauseMarkKeeps (r : ℕ) : Prop :=
  PlaneKeyKeeps r ∧ ClauseLimitsKeeps r ∧ TripleWriterKeeps r ∧ r ≠ 89 ∧ r ≠ 90 ∧ r ≠ 91

set_option maxHeartbeats 1400000 in
theorem writeClauseMark_correct_bounded (B a : ℕ) (s : Store) (xs : List NumericMark) (p : Fin 3 → ℕ)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 65) (hspan : s 65+s 49 ≤ B)
    (hbase : 95 < a) (hptr : s 74 = a+3*xs.length) (hcnt : s 75+1 ≤ B)
    (hmark : s 74+3 ≤ B) (hbefore : a+3*xs.length ≤ s 65 ∨ s 65+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSpan : s 83+6*s 49*s 84+3 ≤ B)
    (hpSep : s 65+s 49 ≤ s 83 ∨ s 83+6*s 49*s 84+3 ≤ s 65)
    (hp : PlanePrimesAt s p) (hval : p 0+p 1+p 2 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hdata : NumericMarksAt s a xs) :
    let m := clauseMarkOfKeys (s 84) (s 49) p (s 89,s 90,s 91)
    let t := writeClauseMark.eval s
    (NumericMarksAt t a (xs++[m]) ∧ t 74 = a+3*(xs++[m]).length ∧ t 75 = s 75+1 ∧
      ∀ r, ClauseMarkKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) →
        (r < s 74 ∨ s 74+3 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s writeClauseMark := by
  let m := clauseMarkOfKeys (s 84) (s 49) p (s 89,s 90,s 91)
  let t := planeMarkKeyProgram.eval s
  let u := clausePrimeProgram.eval t
  have h := planeMarkKeyProgram_correct_bounded B s hS hbuf hspan hu hg hpower
  have ht (r : ℕ) (hr : r ≤ 95) (hk : PlaneKeyKeeps r) : t r = s r :=
    h.1.2 r hk (Or.inl (by omega))
  have ht49 := ht 49 (by decide) (by decide)
  have ht83 := ht 83 (by decide) (by decide)
  have ht84 := ht 84 (by decide) (by decide)
  have hpp : PlanePrimesAt t p := by
    intro j
    rw [ht83,ht49,ht84]
    have hj := j.isLt
    have hlo : 95 < s 83+6*s 49*s 84+j.val := by omega
    refine (h.1.2 _ (by unfold PlaneKeyKeeps PlaneWordKeeps StoreDigitRun; omega) ?_).trans (hp j)
    rcases hpSep with hh|hh <;> omega
  have hL := clausePrimeProgram_correct_bounded B t p (by rwa [ht83]) (by rw [ht84]; omega)
    (by rwa [ht83,ht49,ht84]) hpp hval
  have hu74 : u 74 = s 74 := (hL.1.2.2 _ (by decide)).trans (ht _ (by decide) (by decide))
  have hu75 : u 75 = s 75 := (hL.1.2.2 _ (by decide)).trans (ht _ (by decide) (by decide))
  have hM : NumericMarksAt u a xs := by
    intro i hi
    apply (hdata i hi).frame
    intro j hj
    have hj' : j < 3 := by simpa [NumericMark.words] using hj
    have hlo : 95 < a+3*i+j := by omega
    refine (hL.1.2.2 _ (by unfold ClauseLimitsKeeps; omega)).trans (h.1.2 _
      (by unfold PlaneKeyKeeps PlaneWordKeeps StoreDigitRun; omega) ?_)
    rcases hbefore with hh|hh <;> omega
  have huKey : u 78 = m.key := (hL.1.2.2 _ (by decide)).trans h.1.1
  have hW := pushNumericMark_append (B := B) hM (hu74.trans hptr) hbase
    (by rwa [hu74]) (by rwa [hu75]) huKey hL.1.1 hL.1.2.1
  simp only [writeClauseMark,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨hW.1.1,hW.1.2.1,hW.1.2.2.1.trans (congrArg (·+1) hu75),?_⟩,h.2,hL.2,hW.2⟩
  intro r hr hr' hzone
  obtain ⟨hkey,hLk,hP,h89,h90,h91⟩ := hr
  exact (hW.1.2.2.2 r hP h89 h90 h91 (by rwa [hu74])).trans
    ((hL.1.2.2 r hLk).trans (h.1.2 r hkey hr'))

end ExplicitDivision.TheoremOne
