module

public import Mathlib
public import ExplicitDivision.WriteFaceTerm

/-! Read one face's period, free-axis parity and interval, then append
its term for the current tag. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

structure FaceRow where
  period : ℕ
  free : ℕ
  lower : ℕ
  upper : ℕ

def FaceRow.term (tag : Bool) (x : FaceRow) : SignedCycleTerm :=
  faceTerm x.period x.free x.lower x.upper tag

def FaceRow.words (x : FaceRow) : List ℕ := [x.period,x.free % 2,x.lower,x.upper]

def FaceRowData (s : Store) (p : ℕ) (rows : List FaceRow) : Prop :=
  ∀ i (hi : i < rows.length), NatWords s (p+4*i) rows[i].words

def readFaceWord (j : ℕ) : Expr :=
  .regInd (.add (.add (.reg 92) (.mul (.const 4) (.reg 93))) (.const j))

def loadFaceRow : Program :=
  .seq (.assign 69 (readFaceWord 0))
    (.seq (.assign 70 (readFaceWord 1))
      (.seq (.assign 72 (readFaceWord 2)) (.assign 73 (readFaceWord 3))))

def emitFaceRow : Program := .seq loadFaceRow emitFaceTerm

def emitFaceRows : Program := forCnt 93 94 emitFaceRow

theorem loadFaceRow_scanFree : ScanFree loadFaceRow := ⟨trivial,trivial,trivial,trivial⟩

theorem emitFaceRow_scanFree : ScanFree emitFaceRow :=
  ⟨loadFaceRow_scanFree,emitFaceTerm_scanFree⟩

theorem emitFaceRows_scanFree : ScanFree emitFaceRows := ScanFree_forCnt emitFaceRow_scanFree

abbrev FaceLoadKeeps (r : ℕ) : Prop := r ≠ 69 ∧ r ≠ 70 ∧ r ≠ 72 ∧ r ≠ 73
abbrev FaceRowKeeps (r : ℕ) : Prop := FaceLoadKeeps r ∧ EmitFaceTermKeeps r

theorem loadFaceRow_correct_bounded (B : ℕ) (s : Store) (x : FaceRow)
    (hbase : planScratchEnd < s 92) (hcap : s 92+4*s 93+4 ≤ B)
    (hdata : NatWords s (s 92+4*s 93) x.words) :
    let t := loadFaceRow.eval s
    (t 69 = x.period ∧ t 70 = x.free % 2 ∧ t 72 = x.lower ∧ t 73 = x.upper ∧
      ∀ r, FaceLoadKeeps r → t r = s r) ∧ ProgramBoundedIn B s loadFaceRow := by
  have hl : 95 < s 92 := hbase
  have hB : 95 ≤ B := by omega
  have he (j : ℕ) (hj : j < 4) : (readFaceWord j).eval s = x.words[j]'(by simpa [FaceRow.words]) :=
    hdata j (by simpa [FaceRow.words])
  have h0 : (readFaceWord 0).eval s = x.period := he 0 (by decide)
  have h1 : (readFaceWord 1).eval s = x.free%2 := he 1 (by decide)
  have h2 : (readFaceWord 2).eval s = x.lower := he 2 (by decide)
  have h3 : (readFaceWord 3).eval s = x.upper := he 3 (by decide)
  let t := writeReg s 69 x.period
  let u := writeReg t 70 (x.free%2)
  let v := writeReg u 72 x.lower
  have ht (r : ℕ) (h : r ≠ 69) : t r = s r := writeReg_diff _ _ _ _ h
  have hu (r : ℕ) (h : r ≠ 69) (h' : r ≠ 70) : u r = s r :=
    (writeReg_diff _ _ _ _ h').trans (ht _ h)
  have hv (r : ℕ) (h : r ≠ 69) (h' : r ≠ 70) (h'' : r ≠ 72) : v r = s r :=
    (writeReg_diff _ _ _ _ h'').trans (hu _ h h')
  have load_facts (q : Store) (hq : ∀ r, r = 92 ∨ r = 93 ∨ 95 < r → q r = s r)
      (j : ℕ) (hj : j < 4) :
      (readFaceWord j).eval q = (readFaceWord j).eval s ∧ ExprBoundedIn B q (readFaceWord j) := by
    have h92 := hq 92 (by simp)
    have h93 := hq 93 (by simp)
    have hAddr : q 92+4*q 93+j ≤ B := by rw [h92,h93]; omega
    refine ⟨?_,⟨⟨⟨show 92 ≤ B by omega,⟨show 4 ≤ B by omega, show 93 ≤ B by omega,
        show 4*q 93 ≤ B by omega⟩,show q 92+4*q 93 ≤ B by omega⟩,show j ≤ B by omega,hAddr⟩,hAddr⟩⟩
    simp only [readFaceWord, Expr.eval, h92,h93]
    exact hq _ (Or.inr (Or.inr (by omega)))
  have htF := load_facts t (fun r hr => ht r (by rcases hr with h|h|h <;> omega)) 1 (by decide)
  have huF := load_facts u (fun r hr => hu r (by rcases hr with h|h|h <;> omega)
    (by rcases hr with h|h|h <;> omega)) 2 (by decide)
  have hvF := load_facts v (fun r hr => hv r (by rcases hr with h|h|h <;> omega)
    (by rcases hr with h|h|h <;> omega) (by rcases hr with h|h|h <;> omega)) 3 (by decide)
  have ha : (Program.assign 69 (readFaceWord 0)).eval s = t := by rw [eval_assign,h0]
  have hb : (Program.assign 70 (readFaceWord 1)).eval t = u := by rw [eval_assign,htF.1,h1]
  have hc : (Program.assign 72 (readFaceWord 2)).eval u = v := by rw [eval_assign,huF.1,h2]
  have hd : (Program.assign 73 (readFaceWord 3)).eval v = writeReg v 73 x.upper := by
    rw [eval_assign,hvF.1,h3]
  simp only [loadFaceRow, eval_seq, programBoundedIn_seq_iff, ha,hb,hc,hd]
  refine ⟨⟨?_,?_,?_,writeReg_same _ _ _,?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [v,u,t,writeReg_diff]
  · simp [v,u,writeReg_diff]
  · simp [v,writeReg_diff]
  · intro r hr
    exact (writeReg_diff _ _ _ _ hr.2.2.2).trans (hv r hr.1 hr.2.1 hr.2.2.1)
  · exact ⟨show 69 ≤ B by omega,(load_facts s (by intros; rfl) 0 (by decide)).2⟩
  · exact ⟨show 70 ≤ B by omega,htF.2⟩
  · exact ⟨show 72 ≤ B by omega,huF.2⟩
  · exact ⟨show 73 ≤ B by omega,hvF.2⟩

theorem emitFaceRow_correct_bounded (B : ℕ) (s : Store) (x : FaceRow) (tag : Bool)
    (hbase : planScratchEnd < s 92) (hcap : s 92+4*s 93+4 ≤ B)
    (hdata : NatWords s (s 92+4*s 93) x.words)
    (htag : s 71 = tag.toNat) (hdst : planScratchEnd < s 74) (hdst' : s 74+3 ≤ B)
    (hp : 2*x.period ≤ B) (hl : 2*x.lower ≤ B) (hh : 2*x.upper ≤ B) :
    let t := emitFaceRow.eval s
    let y := x.term tag
    (t 74 = s 74+3 ∧ t (s 74) = y.period ∧ t (s 74+1) = y.sign ∧ t (s 74+2) = y.magnitude ∧
      ∀ r, FaceRowKeeps r → r ≠ s 74 → r ≠ s 74+1 → r ≠ s 74+2 → t r = s r) ∧
    ProgramBoundedIn B s emitFaceRow := by
  let t := loadFaceRow.eval s
  obtain ⟨⟨h69,h70,h72,h73,hF⟩,hB⟩ := loadFaceRow_correct_bounded B s x hbase hcap hdata
  have h71 : t 71 = s 71 := hF _ (by decide)
  have h74 : t 74 = s 74 := hF _ (by decide)
  change t 69 = x.period at h69
  change t 70 = x.free % 2 at h70
  change t 72 = x.lower at h72
  change t 73 = x.upper at h73
  obtain ⟨⟨hAddr,hp',hs',hm',hf⟩,hE⟩ := emitFaceTerm_correct_bounded B t x.free tag
    (by rw [h70, Nat.even_iff]) (h71.trans htag) (by rwa [h74]) (by rwa [h74])
    (by rwa [h69]) (by rwa [h72]) (by rwa [h73])
  simp only [emitFaceRow,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hB,hE⟩
  · simpa only [h74] using hAddr
  · simpa only [h74,h69,h72,h73,FaceRow.term] using hp'
  · simpa only [h74,h69,h72,h73,FaceRow.term] using hs'
  · simpa only [h74,h69,h72,h73,FaceRow.term] using hm'
  · intro r hr h0 h1 h2
    exact (hf r hr.2 (by rwa [h74]) (by rwa [h74]) (by rwa [h74])).trans (hF r hr.1)

theorem emitFaceRows_correct_bounded (B : ℕ) (s : Store) (xs : List FaceRow) (tag : Bool)
    (hS : StoreValuesLe B s) (hbase : planScratchEnd < s 92)
    (hsep : s 92+4*xs.length ≤ s 74) (hcap : s 74+3*xs.length ≤ B)
    (hdata : FaceRowData s (s 92) xs) (htag : s 71 = tag.toNat) (hn : s 94 = xs.length)
    (hvals : ∀ x ∈ xs, 2*x.period ≤ B ∧ 2*x.lower ≤ B ∧ 2*x.upper ≤ B) :
    let t := emitFaceRows.eval s
    (t 74 = s 74+3*xs.length ∧ TermData t (s 74) (xs.map (FaceRow.term tag)) ∧
      ∀ r, FaceRowKeeps r → r ≠ 93 → r < s 74 ∨ s 74+3*xs.length ≤ r → t r = s r) ∧
    ProgramBoundedIn B s emitFaceRows := by
  let a := s 74
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, FaceRowKeeps r → r ≠ 93 → r < a ∨ a+3*n ≤ r → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 74 = a+3*k ∧
    ∀ i (hi : i < n), i < k →
      t (a+3*i) = (xs[i].term tag).period ∧ t (a+3*i+1) = (xs[i].term tag).sign ∧
        t (a+3*i+2) = (xs[i].term tag).magnitude
  have hbase' : 95 < s 92 := hbase
  have ha : 95 < a := by omega
  have hB : 95 ≤ B := by omega
  have ht92 {t : Store} (ht : Q t) : t 92 = s 92 := ht _ (by decide) (by decide) (Or.inl (by omega))
  have ht71 {t : Store} (ht : Q t) : t 71 = tag.toNat :=
    (ht _ (by decide) (by decide) (Or.inl (by omega))).trans htag
  have ht94 {t : Store} (ht : Q t) : t 94 = n :=
    (ht _ (by decide) (by decide) (Or.inl (by omega))).trans hn
  have hf (r : ℕ) (hr : 95 < r) : FaceRowKeeps r :=
    ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
  have major (i : ℕ) (hi : i < n) (t : Store) (hi' : t 93 = i) (ht : Q t) (hp : P i t) :
      let u := emitFaceRow.eval t
      (u 74 = a+3*i+3 ∧ u (a+3*i) = (xs[i].term tag).period ∧
        u (a+3*i+1) = (xs[i].term tag).sign ∧ u (a+3*i+2) = (xs[i].term tag).magnitude ∧
        ∀ r, FaceRowKeeps r → r ≠ a+3*i → r ≠ a+3*i+1 → r ≠ a+3*i+2 → u r = t r) ∧
        ProgramBoundedIn B t emitFaceRow := by
    have hRows : NatWords t (t 92+4*t 93) xs[i].words := by
      rw [ht92 ht,hi']
      apply (hdata i hi).frame
      intro j hj
      have hj' : j < 4 := by simpa [FaceRow.words] using hj
      have hloc : 95 < s 92+4*i+j := by omega
      exact ht _ (hf _ hloc) (by omega) (Or.inl (by omega))
    have h74 : t 74 = a+3*i := hp.1
    obtain ⟨h0,h1,h2⟩ := hvals _ (List.getElem_mem hi)
    have h := emitFaceRow_correct_bounded B t xs[i] tag (by rwa [ht92 ht])
      (by rw [ht92 ht,hi']; omega) hRows (ht71 ht) (by change 95 < t 74; omega)
      (by omega) h0 h1 h2
    simpa only [h74] using h
  have hLoop : CntStep 93 94 emitFaceRow n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,emitFaceRow_scanFree,?_,?_,
      fun _ => ht94,?_, fun i hi t h93 ht hp _ => (major i hi t h93 ht hp).2⟩
    · intro t v ht r hr hr' hloc
      rw [writeReg_diff _ _ _ _ hr',ht _ hr hr' hloc]
    · intro i t v hp
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans hp.1,?_⟩
      intro j hj hj'
      obtain ⟨h0,h1,h2⟩ := hp.2 j hj hj'
      exact ⟨(writeReg_diff _ _ _ _ (by omega)).trans h0,
        (writeReg_diff _ _ _ _ (by omega)).trans h1,(writeReg_diff _ _ _ _ (by omega)).trans h2⟩
    · intro i hi t h93 ht hp _
      obtain ⟨⟨h74,h0,h1,h2,hframe⟩,_⟩ := major i hi t h93 ht hp
      refine ⟨?_,?_,⟨by simpa only [Nat.mul_succ,Nat.add_assoc] using h74,?_⟩⟩
      · intro r hr hr' hloc
        have he (j : ℕ) (hj : j ≤ 2) : r ≠ a+3*i+j := by rcases hloc with h|h <;> omega
        exact (hframe _ hr (by simpa using he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide))).trans
          (ht _ hr hr' hloc)
      · exact (hframe _ (by decide) (by omega) (by omega) (by omega)).trans h93
      · intro j hj hj'
        by_cases he : j = i
        · subst j
          exact ⟨h0,h1,h2⟩
        · obtain ⟨hA,hB,hC⟩ := hp.2 j hj (by omega)
          exact ⟨(hframe _ (hf _ (by omega)) (by omega) (by omega) (by omega)).trans hA,
            (hframe _ (hf _ (by omega)) (by omega) (by omega) (by omega)).trans hB,
            (hframe _ (hf _ (by omega)) (by omega) (by omega) (by omega)).trans hC⟩
  have hQ : Q s := fun _ _ _ _ => rfl
  have hP : P 0 s := ⟨by simp [a],fun _ _ h => by omega⟩
  have h := forCnt_eval hLoop s hQ hP hS
  have hb := forCnt_bounded hLoop s hQ hP hS
  refine ⟨⟨h.2.1.1,?_,h.1⟩,hb⟩
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  simpa only [emitFaceRows,List.getElem_map,a] using h.2.1.2 i hi' hi'

end ExplicitDivision.TheoremOne
