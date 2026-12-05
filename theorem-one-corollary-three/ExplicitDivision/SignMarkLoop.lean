module

public import Mathlib
public import ExplicitDivision.SignMarkWriter
public import ExplicitDivision.ClauseMarkLoop

/-! Append the six ordered sign marks of each variable to an existing prefix. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def writeSignPair (j k : Fin 3) : Program :=
  .seq (writeSignMark j k) (.assign 65 (.reg 42))

def signPairsProgram : List (Fin 3 × Fin 3) → Program
  | [] => .skip
  | (j,k)::ps => .seq (writeSignPair j k) (signPairsProgram ps)

def appendSignMarks : Program := forCnt 88 2 (signPairsProgram orderedSignPairs)

theorem signPairsProgram_scanFree (ps : List (Fin 3 × Fin 3)) : ScanFree (signPairsProgram ps) := by
  induction ps with
  | nil => trivial
  | cons pair ps ih => exact ⟨⟨writeSignMark_scanFree pair.1 pair.2,trivial⟩,ih⟩

theorem appendSignMarks_scanFree : ScanFree appendSignMarks :=
  ScanFree_forCnt (signPairsProgram_scanFree orderedSignPairs)

theorem SignMarkLoop_private_writeSignPair_correct_bounded (B a : ℕ) (s : Store) (xs : List NumericMark)
    (p : Fin 3 → ℕ) (j k : Fin 3)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 65) (hbufptr : s 65 = s 42) (hspan : s 65+s 49 ≤ B)
    (hbase : 95 < a) (hptr : s 74 = a+3*xs.length) (hcnt : s 75+1 ≤ B)
    (hmark : s 74+3 ≤ B) (hbefore : s 65+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSpan : s 83+6*s 49*s 84+3 ≤ B)
    (hpSep : s 83+6*s 49*s 84+3 ≤ s 65)
    (hp : PlanePrimesAt s p) (hV : s 88 < s 2) (hN : 2*s 2+1 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hdata : NumericMarksAt s a xs) :
    let m := signRow (s 84) (s 49) (s 2) (s 88) p j k
    let out := (writeSignPair j k).eval s
    (NumericMarksAt out a (xs++[m]) ∧ out 74 = a+3*(xs++[m]).length ∧ out 75 = s 75+1 ∧
      out 65 = s 65 ∧
      ∀ r, ClauseMarkKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) →
        (r < s 74 ∨ s 74+3 ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s (writeSignPair j k) := by
  let m := signRow (s 84) (s 49) (s 2) (s 88) p j k
  let t := (writeSignMark j k).eval s
  have hw := writeSignMark_correct_bounded B a s xs p j k hS hbuf hspan hbase hptr hcnt hmark
    (Or.inr hbefore) hpal hpSpan (Or.inr hpSep) hp hV hN hu hg hpower hdata
  have ht42 : t 42 = s 42 := hw.1.2.2.2 42 (by decide) (Or.inl (by omega)) (Or.inl (by omega))
  simp only [writeSignPair,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hw.2,⟨show 65 ≤ B by omega,show 42 ≤ B by omega⟩⟩
  · intro i hi
    apply (hw.1.1 i hi).frame
    intro k hk
    exact writeReg_diff _ _ _ _ (by omega)
  · exact (writeReg_diff _ _ _ _ (by decide)).trans hw.1.2.1
  · exact (writeReg_diff _ _ _ _ (by decide)).trans hw.1.2.2.1
  · rw [writeReg_same]
    exact ht42.trans hbufptr.symm
  · intro r hr hout hm
    exact (writeReg_diff _ _ _ _ hr.2.1.1).trans (hw.1.2.2.2 r hr hout hm)

theorem SignMarkLoop_private_signPairsProgram_correct_bounded (B a : ℕ) (s : Store) (xs : List NumericMark)
    (p : Fin 3 → ℕ) (ps : List (Fin 3 × Fin 3))
    (hS : StoreValuesLe B s) (hbuf : 95 < s 65) (hbufptr : s 65 = s 42)
    (hbase : 95 < a) (hptr : s 74 = a+3*xs.length) (hcnt : s 75 = xs.length)
    (hcap : a+3*(xs.length+ps.length) ≤ B) (hbefore : s 65+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSep : s 83+6*s 49*s 84+3 ≤ s 65)
    (hp : PlanePrimesAt s p) (hV : s 88 < s 2) (hN : 2*s 2+1 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hdata : NumericMarksAt s a xs) :
    let ys := xs++ps.map (fun (j,k) => signRow (s 84) (s 49) (s 2) (s 88) p j k)
    let out := (signPairsProgram ps).eval s
    (NumericMarksAt out a ys ∧ out 74 = a+3*ys.length ∧ out 75 = ys.length ∧ out 65 = s 65 ∧
      ∀ r, ClauseMarkKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) →
        (r < s 74 ∨ s 74+3*ps.length ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s (signPairsProgram ps) := by
  induction ps generalizing s xs with
  | nil =>
    simp only [signPairsProgram,List.map_nil,List.append_nil,eval_skip]
    exact ⟨⟨hdata,hptr,hcnt,trivial,fun _ _ _ _ => trivial⟩,trivial⟩
  | cons pair ps ih =>
    let j := pair.1
    let k := pair.2
    let m := signRow (s 84) (s 49) (s 2) (s 88) p j k
    let t := (writeSignPair j k).eval s
    have hc : a+3*(xs.length+ps.length+1) ≤ B := by
      simpa only [List.length_cons,Nat.add_assoc] using hcap
    have h := SignMarkLoop_private_writeSignPair_correct_bounded B a s xs p j k hS hbuf hbufptr (by omega) hbase hptr
      (by omega) (by omega) hbefore hpal (by omega) hpSep hp hV hN hu hg hpower hdata
    have ht65 : t 65 = s 65 := h.1.2.2.2.1
    have ht74 : t 74 = a+3*(xs++[m]).length := h.1.2.1
    have hlo (r : ℕ) (hr : r ≤ 95) (hk : ClauseMarkKeeps r) : t r = s r :=
      h.1.2.2.2.2 r hk (Or.inl (by omega)) (Or.inl (by omega))
    have ht42 := hlo 42 (by decide) (by decide)
    have ht49 := hlo 49 (by decide) (by decide)
    have ht83 := hlo 83 (by decide) (by decide)
    have ht84 := hlo 84 (by decide) (by decide)
    have ht88 := hlo 88 (by decide) (by decide)
    have ht2 := hlo 2 (by decide) (by decide)
    have hf : PlanePrimesAt t p := by
      intro i
      rw [ht83,ht49,ht84]
      have hi := i.isLt
      have hb : 95 < s 83+6*s 49*s 84+i.val := by omega
      refine (h.1.2.2.2.2 _ ?_ (Or.inl (by omega)) (Or.inl (by omega))).trans (hp i)
      unfold ClauseMarkKeeps PlaneKeyKeeps PlaneWordKeeps StoreDigitRun ClauseLimitsKeeps TripleWriterKeeps
      omega
    have htS := program_eval_storeValuesLe s (writeSignPair j k) (by omega) hS h.2
      (by exact ⟨writeSignMark_scanFree j k,trivial⟩)
    have hnext := ih t (xs++[m]) htS (by rwa [ht65]) (by rwa [ht65,ht42]) ht74
      (h.1.2.2.1.trans (by simp [hcnt])) (by simp; omega) (by rwa [ht65,ht49])
      (by rwa [ht83]) (by rwa [ht83,ht49,ht84,ht65]) hf (by rwa [ht88,ht2])
      (by rwa [ht2]) (by rwa [ht84]) (by rwa [ht49]) (by rwa [ht84,ht49]) h.1.1
    let out := (signPairsProgram ps).eval t
    let f := fun (x : Fin 3 × Fin 3) => signRow (s 84) (s 49) (s 2) (s 88) p x.1 x.2
    have he : (xs++[m])++ps.map
        (fun (j,k) => signRow (t 84) (t 49) (t 2) (t 88) p j k) = xs++(pair::ps).map f := by
      rw [ht84,ht49,ht2,ht88]
      simp [f,m,j,k,List.append_assoc]
    have hrows := hnext.1.1
    have hptr' := hnext.1.2.1
    have hcnt' := hnext.1.2.2.1
    rw [he] at hrows hptr' hcnt'
    have hrun : (signPairsProgram (pair::ps)).eval s = out := by
      cases pair
      simp only [signPairsProgram,eval_seq,out,t,j,k]
    have hrunBound : ProgramBoundedIn B s (signPairsProgram (pair::ps)) := by
      change ProgramBoundedIn B s (.seq (writeSignPair j k) (signPairsProgram ps))
      exact (programBoundedIn_seq_iff _ _ _ _).mpr ⟨h.2,hnext.2⟩
    rw [hrun]
    refine ⟨⟨hrows,hptr',hcnt',hnext.1.2.2.2.1.trans ht65,?_⟩,hrunBound⟩
    intro r hr hzone hout
    exact (hnext.1.2.2.2.2 r hr (by rwa [ht65,ht49])
      (by rw [ht74,List.length_append,List.length_singleton,List.length_cons] at *; omega)).trans
      (h.1.2.2.2.2 r hr hzone (by simp only [List.length_cons] at hout; omega))

set_option maxHeartbeats 1500000 in
theorem appendSignMarks_correct_bounded (B a : ℕ) (s : Store)
    (pref : List NumericMark) (p : Fin 3 → ℕ)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 65) (hbufptr : s 65 = s 42)
    (hbase : 95 < a) (hptr : s 74 = a+3*pref.length) (hcnt : s 75 = pref.length)
    (hcap : a+3*(pref.length+6*s 2) ≤ B) (hbefore : s 65+s 49 ≤ a)
    (hpal : 95 < s 83) (hpSep : s 83+6*s 49*s 84+3 ≤ s 65)
    (hp : PlanePrimesAt s p) (hN : 2*s 2+1 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B)
    (hdata : NumericMarksAt s a pref) :
    let signs := (List.range (s 2)).flatMap fun v =>
      orderedSignPairs.map (fun (j,k) => signRow (s 84) (s 49) (s 2) v p j k)
    let out := appendSignMarks.eval s
    (NumericMarksAt out a (pref++signs) ∧ out 74 = a+3*(pref++signs).length ∧
      out 75 = (pref++signs).length ∧ out 65 = s 65 ∧
      ∀ r, ClauseLoopKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) →
        (r < a+3*pref.length ∨ a+3*(pref.length+6*s 2) ≤ r) → out r = s r) ∧
    ProgramBoundedIn B s appendSignMarks := by
  let n := s 2
  let buf := s 65
  let g := s 49
  let f (v : ℕ) := orderedSignPairs.map (fun (j,k) => signRow (s 84) g n v p j k)
  let rows (i : ℕ) := pref++(List.range i).flatMap f
  let Q (t : Store) := t 65 = buf ∧
    ∀ r, ClauseLoopKeeps r → (r < buf ∨ buf+g ≤ r) →
      (r < a+3*pref.length ∨ a+3*(pref.length+6*n) ≤ r) → t r = s r
  let P (i : ℕ) (t : Store) :=
    NumericMarksAt t a (rows i) ∧ t 74 = a+3*(rows i).length ∧ t 75 = (rows i).length
  have hB : 95 ≤ B := by omega
  have hlen (i : ℕ) : (rows i).length = pref.length+6*i := by
    induction i with
    | zero => simp [rows]
    | succ i ih =>
      have he : rows (i+1) = rows i++f i := by
        simp [rows,List.range_succ,List.append_assoc]
      rw [he,List.length_append,ih]
      simp [f,orderedSignPairs]
      omega
  have low (t : Store) (ht : Q t) (r : ℕ) (hr : r ≤ 95) (hk : ClauseLoopKeeps r) : t r = s r :=
    ht.2 r hk (Or.inl (by omega)) (Or.inl (by omega))
  have count (t : Store) (ht : Q t) : t 2 = n := low t ht _ (by decide) (by decide)
  have step (i : ℕ) (hi : i < n) (t : Store) (ht : Q t)
      (h88 : t 88 = i) (hP : P i t) (htS : StoreValuesLe B t) :
      let out := (signPairsProgram orderedSignPairs).eval t
      Q out ∧ out 88 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t (signPairsProgram orderedSignPairs) := by
    have ht65 : t 65 = buf := ht.1
    have ht42 := low t ht 42 (by decide) (by decide)
    have ht49 := low t ht 49 (by decide) (by decide)
    have ht83 := low t ht 83 (by decide) (by decide)
    have ht84 := low t ht 84 (by decide) (by decide)
    have ht2 := count t ht
    have hp' : PlanePrimesAt t p := by
      intro j
      rw [ht83,ht49,ht84]
      have hJ := j.isLt
      have hR : 95 < s 83+6*g*s 84+j.val := by omega
      exact (ht.2 _ (by
        unfold ClauseLoopKeeps ClauseMarkKeeps PlaneKeyKeeps PlaneWordKeeps StoreDigitRun
          ClauseLimitsKeeps TripleWriterKeeps
        omega) (Or.inl (by omega)) (Or.inl (by omega))).trans (hp j)
    have h := SignMarkLoop_private_signPairsProgram_correct_bounded B a t (rows i) p orderedSignPairs htS
      (by rwa [ht65]) (by rwa [ht65,ht42]) hbase hP.2.1 hP.2.2
      (by rw [hlen]; simp [orderedSignPairs]; omega) (by rwa [ht65,ht49]) (by rwa [ht83])
      (by rwa [ht83,ht49,ht84,ht65]) hp' (by rwa [h88,ht2]) (by rwa [ht2]) (by rwa [ht84])
      (by rwa [ht49]) (by rwa [ht84,ht49]) hP.1
    let out := (signPairsProgram orderedSignPairs).eval t
    have he : (rows i)++orderedSignPairs.map
        (fun (j,k) => signRow (t 84) (t 49) (t 2) (t 88) p j k) = rows (i+1) := by
      rw [ht84,ht49,ht2,h88]
      simp [rows,f,g,List.range_succ,List.append_assoc]
    have hr := h.1.1
    have hptr' := h.1.2.1
    have hcnt' := h.1.2.2.1
    rw [he] at hr hptr' hcnt'
    have hframe (r : ℕ) (hk : ClauseMarkKeeps r) (hz : r < buf ∨ buf+g ≤ r)
        (hp : r < t 74 ∨ t 74+3*orderedSignPairs.length ≤ r) : out r = t r :=
      h.1.2.2.2.2 r hk (by rwa [ht65,ht49]) hp
    refine ⟨⟨h.1.2.2.2.1.trans ht65,?_⟩,?_,⟨hr,hptr',hcnt'⟩,h.2⟩
    · intro r hr hout hout'
      exact (hframe r hr.1 hout (by rw [hP.2.1,hlen]; simp [orderedSignPairs]; omega)).trans
        (ht.2 r hr hout hout')
    · exact (hframe 88 (by decide) (Or.inl (by omega)) (Or.inl (by rw [hP.2.1]; omega))).trans h88
  have hloop : CntStep 88 2 (signPairsProgram orderedSignPairs) n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,signPairsProgram_scanFree _,?_,?_,count,?_,?_⟩
    · intro t j ht
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans ht.1,?_⟩
      intro r hr hzone hout
      rw [writeReg_diff _ _ _ _ hr.2,ht.2 _ hr hzone hout]
    · intro j t v ht
      exact ⟨fun i hi => (ht.1 i hi).frame (fun k hk => writeReg_diff _ _ _ _ (by omega)),
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.1,
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2.2⟩
    · intro i hi t h88 ht hp hV
      have h := step i hi t ht h88 hp hV
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro i hi t h88 ht hp hV
      exact (step i hi t ht h88 hp hV).2.2.2
  have hQ : Q s := ⟨rfl,fun _ _ _ _ => rfl⟩
  have hP : P 0 s := by simpa [P,rows] using And.intro hdata (And.intro hptr hcnt)
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hloop s hQ hP hS
  have hb := forCnt_bounded hloop s hQ hP hS
  exact ⟨⟨hp.1,hp.2.1,hp.2.2,hq.1,hq.2⟩,hb⟩

end ExplicitDivision.TheoremOne
