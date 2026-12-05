module

public import Mathlib
public import ExplicitDivision.ClauseMarkWriter

/-! Read the normalized triples in place and append their marks in order.
The output arena follows the digit scratch space and the input triples. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def storedClauseKey (j : ℕ) : Expr :=
  .regInd (.add (.add (.reg 71) (.mul (.const 3) (.reg 88))) (.const j))

def loadStoredClause : Program :=
  .seq (.assign 65 (.reg 42)) (.seq (.assign 89 (storedClauseKey 0))
    (.seq (.assign 90 (storedClauseKey 1)) (.assign 91 (storedClauseKey 2))))

def writeStoredClauseMark : Program := .seq loadStoredClause writeClauseMark

def appendClauseMarks : Program := forCnt 88 44 writeStoredClauseMark

theorem appendClauseMarks_scanFree : ScanFree appendClauseMarks :=
  ScanFree_forCnt ⟨⟨trivial,trivial,trivial,trivial⟩,writeClauseMark_scanFree⟩

theorem loadStoredClause_correct_bounded (B : ℕ) (s : Store) (ks : KeyTriple)
    (hbase : 95 < s 71) (hcap : s 71+3*s 88+3 ≤ B)
    (hd : NatWords s (s 71+3*s 88) ks.words) :
    let t := loadStoredClause.eval s
    (t 65 = s 42 ∧ t 89 = ks.1 ∧ t 90 = ks.2.1 ∧ t 91 = ks.2.2 ∧
      ∀ r, r ≠ 65 → r ≠ 89 → r ≠ 90 → r ≠ 91 → t r = s r) ∧
    ProgramBoundedIn B s loadStoredClause := by
  have hB : 95 ≤ B := by omega
  let t := writeReg s 65 (s 42)
  let u := writeReg t 89 ks.1
  let v := writeReg u 90 ks.2.1
  let w := writeReg v 91 ks.2.2
  have ht (r : ℕ) (hr : r ≠ 65) : t r = s r := writeReg_diff _ _ _ _ hr
  have hu (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 89) : u r = s r :=
    (writeReg_diff _ _ _ _ h2).trans (ht _ h1)
  have hv (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 89) (h3 : r ≠ 90) : v r = s r :=
    (writeReg_diff _ _ _ _ h3).trans (hu _ h1 h2)
  have hget (z : Store) (hf : ∀ r, r = 71 ∨ r = 88 ∨ 95 < r → z r = s r)
      (j : ℕ) (hj : j < 3) :
      (storedClauseKey j).eval z = ks.words[j]'(by simpa [KeyTriple.words]) ∧
      ExprBoundedIn B z (storedClauseKey j) := by
    have h71 := hf 71 (by simp)
    have h88 := hf 88 (by simp)
    have hroom : z 71+3*z 88+j ≤ B := by rw [h71,h88]; omega
    refine ⟨?_,⟨⟨⟨show 71 ≤ B by omega,⟨show 3 ≤ B by omega,show 88 ≤ B by omega,
        show 3*z 88 ≤ B by omega⟩,show z 71+3*z 88 ≤ B by omega⟩,show j ≤ B by omega,hroom⟩,hroom⟩⟩
    simp only [storedClauseKey,Expr.eval,h71,h88]
    exact (hf _ (Or.inr (Or.inr (by omega)))).trans (hd j (by simpa [KeyTriple.words]))
  have h0 := hget t (fun r hr => ht r (by rcases hr with h|h|h <;> omega)) 0 (by decide)
  have h1 := hget u (fun r hr => hu r (by rcases hr with h|h|h <;> omega)
    (by rcases hr with h|h|h <;> omega)) 1 (by decide)
  have h2 := hget v (fun r hr => hv r (by rcases hr with h|h|h <;> omega)
    (by rcases hr with h|h|h <;> omega) (by rcases hr with h|h|h <;> omega)) 2 (by decide)
  have e0 : (Program.assign 89 (storedClauseKey 0)).eval t = u := by rw [eval_assign,h0.1]; rfl
  have e1 : (Program.assign 90 (storedClauseKey 1)).eval u = v := by rw [eval_assign,h1.1]; rfl
  have e2 : (Program.assign 91 (storedClauseKey 2)).eval v = w := by rw [eval_assign,h2.1]; rfl
  have ebase : (Program.assign 65 (.reg 42)).eval s = t := by rw [eval_assign]; rfl
  simp only [loadStoredClause,eval_seq,programBoundedIn_seq_iff,ebase,e0,e1,e2]
  refine ⟨⟨by simp [w,v,u,t,writeReg_diff],by simp [w,v,u,writeReg_diff],
    by simp [w,v,writeReg_diff],by simp [w],?_⟩,
    ⟨show 65 ≤ B by omega,show 42 ≤ B by omega⟩,⟨show 89 ≤ B by omega,h0.2⟩,
    ⟨show 90 ≤ B by omega,h1.2⟩,⟨show 91 ≤ B by omega,h2.2⟩⟩
  intro r h65 h89 h90 h91
  exact (writeReg_diff _ _ _ _ h91).trans (hv r h65 h89 h90)

abbrev ClauseLoopKeeps (r : ℕ) : Prop := ClauseMarkKeeps r ∧ r ≠ 88

set_option maxHeartbeats 1500000 in
theorem appendClauseMarks_correct_bounded (B a : ℕ) (s : Store)
    (pref : List NumericMark) (ks : List KeyTriple) (p : Fin 3 → ℕ)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 42) (hbase : 95 < a)
    (hsrc : 95 < s 71) (hsrcSep : s 71+3*ks.length ≤ s 42)
    (hsep : s 42+s 49 ≤ a) (hpal : 95 < s 83) (hpSep : s 83+6*s 49*s 84+3 ≤ s 42)
    (hp : PlanePrimesAt s p) (hval : p 0+p 1+p 2 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hn : s 44 = ks.length) (hcount : s 75 = pref.length) (hptr : s 74 = a+3*pref.length)
    (hcap : a+3*(pref.length+ks.length) ≤ B)
    (hks : TripleRowsAt s (s 71) ks) (hms : NumericMarksAt s a pref) :
    let rows := pref++ks.map (clauseMarkOfKeys (s 84) (s 49) p)
    let t := appendClauseMarks.eval s
    (NumericMarksAt t a rows ∧ t 74 = a+3*rows.length ∧ t 75 = rows.length ∧
      ∀ r, ClauseLoopKeeps r → (r < s 42 ∨ s 42+s 49 ≤ r) →
        (r < a+3*pref.length ∨ a+3*(pref.length+ks.length) ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s appendClauseMarks := by
  let g := s 49
  let src := s 71
  let buf := s 42
  let n := ks.length
  let f := clauseMarkOfKeys (s 84) g p
  let rows (i : ℕ) := pref++(ks.take i).map f
  let Q (t : Store) := ∀ r, ClauseLoopKeeps r → (r < buf ∨ buf+g ≤ r) →
       (r < a+3*pref.length ∨ a+3*(pref.length+n) ≤ r) → t r = s r
  let P (i : ℕ) (t : Store) :=
    NumericMarksAt t a (rows i) ∧ t 74 = a+3*(rows i).length ∧ t 75 = (rows i).length
  have hB : 95 ≤ B := by omega
  have low (t : Store) (ht : Q t) (r : ℕ) (hr : r ≤ 95) (hk : ClauseLoopKeeps r) : t r = s r :=
    ht r hk (Or.inl (by omega)) (Or.inl (by omega))
  have count (t : Store) (ht : Q t) : t 44 = n := (low t ht _ (by decide) (by decide)).trans hn
  have step (i : ℕ) (hi : i < n) (t : Store) (ht : Q t)
      (h88 : t 88 = i) (hP : P i t) (htS : StoreValuesLe B t) :
      let out := writeStoredClauseMark.eval t
      Q out ∧ out 88 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t writeStoredClauseMark := by
    let v := loadStoredClause.eval t
    have ht71 := low t ht 71 (by decide) (by decide)
    have hdata : NatWords t (t 71+3*t 88) ks[i].words := by
      rw [ht71,h88]
      apply (hks i hi).frame
      intro j hj
      have hj' : j < 3 := by simpa [KeyTriple.words] using hj
      have hR : 95 < src+3*i+j := by dsimp [src]; omega
      exact ht _ (by
        unfold ClauseLoopKeeps ClauseMarkKeeps PlaneKeyKeeps PlaneWordKeeps StoreDigitRun
          ClauseLimitsKeeps TripleWriterKeeps
        omega) (Or.inl (by omega)) (Or.inl (by omega))
    have hL := loadStoredClause_correct_bounded B t ks[i] (by rwa [ht71])
      (by rw [ht71,h88]; omega) hdata
    have hV (r : ℕ) (h1 : r ≠ 65) (h2 : r ≠ 89) (h3 : r ≠ 90) (h4 : r ≠ 91) :
        v r = t r := hL.1.2.2.2.2 r h1 h2 h3 h4
    have keep (r : ℕ) (hk : ClauseLoopKeeps r) : v r = t r :=
      hV r hk.1.2.1.1 hk.1.2.2.2.1 hk.1.2.2.2.2.1 hk.1.2.2.2.2.2
    have vl (r : ℕ) (hr : r ≤ 95) (hk : ClauseLoopKeeps r) : v r = s r :=
      (keep r hk).trans (low t ht r hr hk)
    have hv42 := vl 42 (by decide) (by decide)
    have hv49 := vl 49 (by decide) (by decide)
    have hv83 := vl 83 (by decide) (by decide)
    have hv84 := vl 84 (by decide) (by decide)
    have hv65 : v 65 = buf := hL.1.1.trans (low t ht _ (by decide) (by decide))
    have hv74 : v 74 = a+3*(rows i).length :=
      (hV _ (by decide) (by decide) (by decide) (by decide)).trans hP.2.1
    have hv75 : v 75 = (rows i).length :=
      (hV _ (by decide) (by decide) (by decide) (by decide)).trans hP.2.2
    have hp' : PlanePrimesAt v p := by
      intro j
      rw [hv83,hv49,hv84]
      have hJ := j.isLt
      have hR : 95 < s 83+6*g*s 84+j.val := by omega
      exact (hV _ (by omega) (by omega) (by omega) (by omega)).trans
        ((ht _ (by
          unfold ClauseLoopKeeps ClauseMarkKeeps PlaneKeyKeeps PlaneWordKeeps StoreDigitRun
            ClauseLimitsKeeps TripleWriterKeeps
          omega) (Or.inl (by omega)) (Or.inl (by omega))).trans (hp j))
    have hvD : NumericMarksAt v a (rows i) := by
      intro j hj
      apply (hP.1 j hj).frame
      intro k hk
      exact hV _ (by omega) (by omega) (by omega) (by omega)
    have hvS := program_eval_storeValuesLe t loadStoredClause (by omega) htS hL.2
      (by exact ⟨trivial,trivial,trivial,trivial⟩)
    have hlen : (rows i).length = pref.length+i := by simp [rows,n,Nat.min_eq_left hi.le]
    have hy := writeClauseMark_correct_bounded B a v (rows i) p hvS (by rwa [hv65])
      (by rw [hv65,hv49]; omega) hbase hv74 (by rw [hv75,hlen]; omega)
      (by rw [hv74,hlen]; omega) (Or.inr (by rwa [hv65,hv49])) (by rwa [hv83])
      (by rw [hv83,hv49,hv84]; omega) (Or.inr (by rwa [hv83,hv49,hv84,hv65]))
      hp' hval (by rwa [hv84]) (by rwa [hv49]) (by rwa [hv84,hv49]) hvD
    have he : clauseMarkOfKeys (v 84) (v 49) p (v 89,v 90,v 91) = f ks[i] := by
      have e89 : v 89 = ks[i].1 := hL.1.2.1
      have e90 : v 90 = ks[i].2.1 := hL.1.2.2.1
      have e91 : v 91 = ks[i].2.2 := hL.1.2.2.2.1
      rw [hv84,hv49,e89,e90,e91]
    have hrow : rows (i+1) = rows i++[f ks[i]] := by
      dsimp only [rows]
      rw [List.take_succ_eq_append_getElem hi,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    let out := writeClauseMark.eval v
    have hfr (r : ℕ) (h : ClauseMarkKeeps r) (ht : r < buf ∨ buf+g ≤ r)
        (hm : r < v 74 ∨ v 74+3 ≤ r) : out r = v r :=
      hy.1.2.2.2 r h (by rwa [hv65,hv49]) hm
    simp only [writeStoredClauseMark,eval_seq,programBoundedIn_seq_iff]
    refine ⟨?_,?_,?_,hL.2,hy.2⟩
    · intro r hr hout hout'
      exact (hfr r hr.1 hout (by rw [hv74,hlen]; omega)).trans ((keep r hr).trans (ht r hr hout hout'))
    · exact (hfr 88 (by decide) (Or.inl (by omega)) (by rw [hv74]; omega)).trans
        ((hV _ (by decide) (by decide) (by decide) (by decide)).trans h88)
    · change NumericMarksAt out a (rows (i+1)) ∧ out 74 = _ ∧ out 75 = _
      rw [hrow]
      have h := hy.1.1
      have hh := hy.1.2.1
      rw [he] at h hh
      exact ⟨h,hh,hy.1.2.2.1.trans (by rw [hv75]; simp)⟩
  have hloop : CntStep 88 44 writeStoredClauseMark n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,⟨⟨trivial,trivial,trivial,trivial⟩,writeClauseMark_scanFree⟩,
      ?_,?_,count,?_,?_⟩
    · intro t j ht r hr hzone hout
      rw [writeReg_diff _ _ _ _ hr.2,ht _ hr hzone hout]
    · intro j t v ht
      exact ⟨fun i hi => (ht.1 i hi).frame (fun k hk => writeReg_diff _ _ _ _ (by omega)),
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.1,
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.2⟩
    · intro i hi t h88 ht hp hV
      have h := step i hi t ht h88 hp hV
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro i hi t h88 ht hp hV
      exact (step i hi t ht h88 hp hV).2.2.2
  have hQ : Q s := fun _ _ _ _ => rfl
  have hP : P 0 s := by simpa [P,rows] using And.intro hms (And.intro hptr hcount)
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hloop s hQ hP hS
  have hb := forCnt_bounded hloop s hQ hP hS
  have he : rows n = pref++ks.map f := by simp [rows,n]
  change NumericMarksAt (appendClauseMarks.eval s) a (rows n) ∧
    _ = a+3*(rows n).length ∧ _ = (rows n).length at hp
  rw [he] at hp
  exact ⟨⟨hp.1,hp.2.1,hp.2.2,hq⟩,hb⟩

end ExplicitDivision.TheoremOne
