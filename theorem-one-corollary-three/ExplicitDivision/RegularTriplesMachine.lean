module

public import Mathlib
public import ExplicitDivision.StoreTriples
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Copy the original triples, then append one tautology for each unused
variable in increasing order. The original decoded clauses stay intact. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.SAT

def initRegularTriples : Program :=
  .seq (.assign 74 (.reg 71)) (.assign 75 (.const 0))

def emitDecodedTriple : Program := .seq loadClauseKeys pushKeyTriple

def loadTautologyKeys : Program :=
  .seq (.assign 90 (.mul (.const 2) (.reg 86)))
    (.seq (.assign 89 (.add (.reg 90) (.const 1))) (.assign 91 (.reg 89)))

def emitUnusedTriple : Program :=
  .seq scanVariable (.ifNZ (.reg 87) .skip (.seq loadTautologyKeys pushKeyTriple))

def buildRegularTriples : Program :=
  .seq initRegularTriples
    (.seq (forCnt 88 3 emitDecodedTriple) (forCnt 86 2 emitUnusedTriple))

theorem buildRegularTriples_scanFree : ScanFree buildRegularTriples :=
  ⟨⟨trivial,trivial⟩,ScanFree_forCnt ⟨loadClauseKeys_scanFree,pushKeyTriple_scanFree⟩,
    ScanFree_forCnt ⟨scanVariable_scanFree,trivial,⟨trivial,trivial,trivial⟩,pushKeyTriple_scanFree⟩⟩

theorem RegularTriplesMachine_private_loadTautologyKeys_facts (B : ℕ) (s : Store)
    (hB : 95 ≤ B) (hV : 2*s 86+1 ≤ B) :
    let t := loadTautologyKeys.eval s
    (t 89 = (tautologyKeys (s 86)).1 ∧ t 90 = (tautologyKeys (s 86)).2.1 ∧
      t 91 = (tautologyKeys (s 86)).2.2 ∧
      ∀ r, r ≠ 89 → r ≠ 90 → r ≠ 91 → t r = s r) ∧
    ProgramBoundedIn B s loadTautologyKeys := by
  have hFrame (r : ℕ) (h1 : r ≠ 89) (h2 : r ≠ 90) (h3 : r ≠ 91) :
      loadTautologyKeys.eval s r = s r := by
    simp [loadTautologyKeys,eval_seq,eval_assign,Expr.eval,writeReg_diff,h1,h2,h3]
  have hb : ProgramBoundedIn B s loadTautologyKeys := by
    bounded_simp [loadTautologyKeys]
    omega
  refine ⟨⟨?_,?_,?_,hFrame⟩,hb⟩ <;>
    simp [loadTautologyKeys,tautologyKeys,eval_seq,eval_assign,Expr.eval,writeReg_diff]

abbrev RegularTriplesKeeps (r : ℕ) : Prop :=
  r ≠ 74 ∧ r ≠ 75 ∧ r ≠ 86 ∧ r ≠ 87 ∧ r ≠ 88 ∧ r ≠ 89 ∧ r ≠ 90 ∧ r ≠ 91

theorem buildRegularTriples_correct_bounded (B : ℕ) (s : Store) (f : ValidThreeCNF)
    (hS : StoreValuesLe B s) (hvars : s 2 = f.val.numVars) (hcls : s 3 = f.val.clauses.length)
    (hsource : 95 < s 85) (hsep : s 85+6*f.val.clauses.length ≤ s 71)
    (hspan : s 71+3*(f.val.clauses.length+f.val.numVars) ≤ B)
    (hkey : 2*f.val.numVars ≤ B)
    (hdata : ∀ i (hi : i < f.val.clauses.length), ThreeClauseAt s (s 85) i f.val.clauses[i]) :
    let t := buildRegularTriples.eval s
    (TripleRowsAt t (s 71) (regularKeyTriples f) ∧
      t 74 = s 71+3*(regularKeyTriples f).length ∧ t 75 = (regularKeyTriples f).length ∧
      ∀ r, RegularTriplesKeeps r →
        (r < s 71 ∨ s 71+3*(f.val.clauses.length+f.val.numVars) ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s buildRegularTriples := by
  let a := s 71
  let b := s 85
  let cs := f.val.clauses
  let m := cs.length
  let n := f.val.numVars
  let Q (t : Store) : Prop := ∀ r, RegularTriplesKeeps r →
    (r < a ∨ a+3*(m+n) ≤ r) → t r = s r
  let P (xs : List KeyTriple) (t : Store) : Prop :=
    TripleRowsAt t a xs ∧ t 74 = a+3*xs.length ∧ t 75 = xs.length
  have ha : 95 < a := by omega
  have hB : 95 ≤ B := by omega
  have hBN : 1 ≤ B := by omega
  have hm : m < B := by dsimp [m,cs]; omega
  have hn : n < B := by dsimp [n]; omega
  have hspan' : a+3*(m+n) ≤ B := hspan
  have hsep' : b+6*m ≤ a := hsep
  have h85 {t : Store} (ht : Q t) : t 85 = b :=
    ht _ (by decide) (Or.inl (by omega))
  have h3 {t : Store} (ht : Q t) : t 3 = m :=
    (ht _ (by decide) (Or.inl (by omega))).trans hcls
  have h2 {t : Store} (ht : Q t) : t 2 = n :=
    (ht _ (by decide) (Or.inl (by omega))).trans hvars
  have transfer {t u : Store} (ht : Q t) (hp : ∀ r, RegularTriplesKeeps r →
      (r < a ∨ a+3*(m+n) ≤ r) → u r = t r) : Q u :=
    fun r hr hr' => (hp r hr hr').trans (ht r hr hr')
  have dataAt (t : Store) (ht : Q t) (i : ℕ) (hi : i < m) :
      ThreeClauseAt t (t 85) i cs[i] := by
    rw [h85 ht]
    have hword (r : ℕ) (hr : b ≤ r) (hr' : r < b+6*m) : t r = s r :=
      ht r (by unfold RegularTriplesKeeps; omega) (Or.inl (by omega))
    have hLit (j : ℕ) (hj : j < 3) (l : Literal) (hl : LiteralAt s b i j l) :
        LiteralAt t b i j l := by
      cases l <;>
        exact ⟨(hword _ (by simp only [literalPolCell,clauseCell_eq,literalStride,clauseStride]; omega)
          (by simp only [literalPolCell,clauseCell_eq,literalStride,clauseStride]; omega)).trans hl.1,
          (hword _ (by simp only [literalVarCell,clauseCell_eq,literalStride,clauseStride]; omega)
          (by simp only [literalVarCell,clauseCell_eq,literalStride,clauseStride]; omega)).trans hl.2⟩
    exact ⟨hLit 0 (by decide) _ (hdata i hi).1,
      hLit 1 (by decide) _ (hdata i hi).2.1,hLit 2 (by decide) _ (hdata i hi).2.2⟩
  have pLowFrame {t u : Store} {xs : List KeyTriple} (h : P xs t)
      (hf : ∀ r, 95 < r → u r = t r) (h74 : u 74 = t 74) (h75 : u 75 = t 75) :
      P xs u := by
    refine ⟨fun i hi => (h.1 i hi).frame (fun j hj => hf _ (by omega)),h74.trans h.2.1,h75.trans h.2.2⟩
  have appendRow (t : Store) (xs : List KeyTriple) (x : KeyTriple)
      (ht : Q t) (hp : P xs t) (hl : xs.length < m+n)
      (h89 : t 89 = x.1) (h90 : t 90 = x.2.1) (h91 : t 91 = x.2.2) :
      let u := pushKeyTriple.eval t
      Q u ∧ P (xs++[x]) u ∧
        (∀ r, r < 74 ∨ (75 < r ∧ r ≤ 95) → u r = t r) ∧
        ProgramBoundedIn B t pushKeyTriple := by
    have hh := pushKeyTriple_append (B := B) hp.1 hp.2.1 ha
      (by rw [hp.2.1]; omega) (by rw [hp.2.2]; omega) h89 h90 h91
    have hframe (r : ℕ) (hr : TripleWriterKeeps r)
        (hout : r < a ∨ a+3*(m+n) ≤ r) : pushKeyTriple.eval t r = t r :=
      hh.2.2.2.1 r hr (by rw [hp.2.1]; omega)
    refine ⟨transfer ht (fun r hr hout => hframe r ⟨hr.1,hr.2.1⟩ hout),
      ⟨hh.1,hh.2.1,?_⟩,?_,hh.2.2.2.2⟩
    · rw [hh.2.2.1,hp.2.2]
      simp
    · intro r hr
      exact hframe r ⟨by omega,by omega⟩ (Or.inl (by omega))
  let orig (i : ℕ) := (cs.take i).map clauseKeys
  let pad (i : ℕ) := cs.map clauseKeys ++ paddingKeys cs i
  have originalStep (t : Store) (i : ℕ) (hi : i < m) (ht : Q t)
      (h88 : t 88 = i) (hp : P (orig i) t) :
      let u := emitDecodedTriple.eval t
      Q u ∧ P (orig (i+1)) u ∧ u 88 = i ∧ ProgramBoundedIn B t emitDecodedTriple := by
    let c := cs[i]
    have hrow : ThreeClauseAt t (t 85) (t 88) c := by rw [h88]; exact dataAt t ht i hi
    have hk := clauseKeys_bound f c (List.getElem_mem hi)
    have hL := loadClauseKeys_correct_bounded B t c hrow (by rw [h85 ht]; omega)
      (by rw [h85 ht,h88]; omega)
      (le_trans (hk _ (by simp [clauseKeys,KeyTriple.words])).le hkey)
      (le_trans (hk _ (by simp [clauseKeys,KeyTriple.words])).le hkey)
      (le_trans (hk _ (by simp [clauseKeys,KeyTriple.words])).le hkey)
    let v := loadClauseKeys.eval t
    have hv (r : ℕ) (h1 : r ≠ 89) (h2 : r ≠ 90) (h3 : r ≠ 91) : v r = t r :=
      hL.1.2.2.2 r h1 h2 h3
    have hvQ : Q v := transfer ht (fun r hr _ => hv r hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2)
    have hvP : P (orig i) v := pLowFrame hp (fun r hr => hv r (by omega) (by omega) (by omega))
      (hv _ (by decide) (by decide) (by decide)) (hv _ (by decide) (by decide) (by decide))
    have hlen : (orig i).length < m+n := by simp [orig, List.length_take,Nat.min_eq_left hi.le]; omega
    have hP' := appendRow v (orig i) (clauseKeys c) hvQ hvP hlen hL.1.1 hL.1.2.1 hL.1.2.2.1
    have he : orig (i+1) = orig i++[clauseKeys c] := by
      simp only [orig,List.take_succ_eq_append_getElem hi,List.map_append,List.map_cons,List.map_nil,c]
    simp only [emitDecodedTriple,eval_seq,programBoundedIn_seq_iff,he]
    exact ⟨hP'.1,hP'.2.1,(hP'.2.2.1 _ (by decide)).trans ((hv _ (by decide) (by decide) (by decide)).trans h88),
      hL.2,hP'.2.2.2⟩
  have unusedStep (t : Store) (i : ℕ) (hi : i < n) (ht : Q t) (h86 : t 86 = i)
      (hp : P (pad i) t) (htS : StoreValuesLe B t) :
      let u := emitUnusedTriple.eval t
      Q u ∧ P (pad (i+1)) u ∧ u 86 = i ∧ ProgramBoundedIn B t emitUnusedTriple := by
    have hscan := scanVariable_correct_bounded B t cs htS (by rw [h85 ht]; omega)
      (by rw [h85 ht]; omega) (h3 ht) (dataAt t ht)
    let v := scanVariable.eval t
    have hv (r : ℕ) (h1 : r ≠ 87) (h2 : r ≠ 88) : v r = t r := hscan.1.2.2 r h1 h2
    have hvQ : Q v := transfer ht (fun r hr _ => hv r hr.2.2.2.1 hr.2.2.2.2.1)
    have hvP : P (pad i) v := pLowFrame hp (fun r hr => hv r (by omega) (by omega))
      (hv _ (by decide) (by decide)) (hv _ (by decide) (by decide))
    have hv86 : v 86 = i := (hv _ (by decide) (by decide)).trans h86
    have hkey' : 2*v 86+1 ≤ B := by rw [hv86]; change i < f.val.numVars at hi; omega
    have hK := RegularTriplesMachine_private_loadTautologyKeys_facts B v hB hkey'
    let w := loadTautologyKeys.eval v
    have hw (r : ℕ) (h1 : r ≠ 89) (h2 : r ≠ 90) (h3 : r ≠ 91) : w r = v r :=
      hK.1.2.2.2 r h1 h2 h3
    have hwQ : Q w := transfer hvQ (fun r hr _ => hw r hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2)
    have hwP : P (pad i) w := pLowFrame hvP (fun r hr => hw r (by omega) (by omega) (by omega))
      (hw _ (by decide) (by decide) (by decide)) (hw _ (by decide) (by decide) (by decide))
    have hlen : (pad i).length < m+n := by
      have hh := paddingKeys_length_le cs i
      simp only [pad,List.length_append,List.length_map]
      omega
    have haa := appendRow w (pad i) (tautologyKeys (v 86)) hwQ hwP hlen hK.1.1 hK.1.2.1 hK.1.2.2.1
    have hp' : pad (i+1) = pad i ++
        (if variableInDecodedFormula i cs then [] else [tautologyKeys i]) := by
      simp [pad,paddingKeys_succ,List.append_assoc]
    have hvUsed : v 87 = 1 ↔ variableInDecodedFormula i cs := by
      simpa only [h86] using hscan.1.2.1
    have hvBit : v 87 ≤ 1 := hscan.1.1
    have hb : ProgramBoundedIn B t emitUnusedTriple :=
      ⟨hscan.2,show 87 ≤ B by omega,trivial,hK.2,haa.2.2.2⟩
    by_cases h : variableInDecodedFormula i cs
    · have hset : v 87 ≠ 0 := by rw [hvUsed.mpr h]; decide
      have he : emitUnusedTriple.eval t = v := by
        simp only [emitUnusedTriple,eval_seq,Program.eval,Expr.eval,v,if_pos hset]
      rw [he,hp',if_pos h,List.append_nil]
      exact ⟨hvQ,hvP,hv86,hb⟩
    · have hset : ¬v 87 ≠ 0 := by
        have hh : v 87 ≠ 1 := mt hvUsed.mp h
        omega
      have he : emitUnusedTriple.eval t = pushKeyTriple.eval w := by
        simp only [emitUnusedTriple,eval_seq,Program.eval,Expr.eval,v,w,if_neg hset]
      rw [he,hp',if_neg h]
      have hadd := haa.2.1
      rw [hv86] at hadd
      exact ⟨haa.1,hadd,(haa.2.2.1 _ (by decide)).trans
        ((hw _ (by decide) (by decide) (by decide)).trans hv86),hb⟩
  have hInv (r : ℕ) (h : r = 86 ∨ r = 88) (xs : List KeyTriple) (t : Store) (i : ℕ)
      (hp : P xs t) : P xs (writeReg t r i) := by
    rcases h with rfl | rfl <;>
      exact pLowFrame hp (fun j hj => writeReg_diff _ _ _ _ (by omega))
        (writeReg_diff _ _ _ _ (by decide)) (writeReg_diff _ _ _ _ (by decide))
  have hL1 : CntStep 88 3 emitDecodedTriple m B Q (fun i => P (orig i)) := by
    refine ⟨by decide,by omega,hm,by omega,⟨loadClauseKeys_scanFree,pushKeyTriple_scanFree⟩,
      ?_,fun k t j hp => hInv 88 (Or.inr rfl) _ _ _ hp,fun _ => h3,?_,?_⟩
    · intro t j ht r hr ha
      rw [writeReg_diff _ _ _ _ hr.2.2.2.2.1,ht _ hr ha]
    · intro i hi t h88 ht hp _
      have h := originalStep t i hi ht h88 hp
      exact ⟨h.1,h.2.2.1,h.2.1⟩
    · intro i hi t h88 ht hp _
      exact (originalStep t i hi ht h88 hp).2.2.2
  have hL2 : CntStep 86 2 emitUnusedTriple n B Q (fun i => P (pad i)) := by
    refine ⟨by decide,by omega,hn,by omega,⟨scanVariable_scanFree,trivial,
      ⟨trivial,trivial,trivial⟩,pushKeyTriple_scanFree⟩,
      ?_,fun k t j hp => hInv 86 (Or.inl rfl) _ _ _ hp,fun _ => h2,?_,?_⟩
    · intro t j ht r hr ha
      rw [writeReg_diff _ _ _ _ hr.2.2.1,ht _ hr ha]
    · intro i hi t h86 ht hp hv
      have h := unusedStep t i hi ht h86 hp hv
      exact ⟨h.1,h.2.2.1,h.2.1⟩
    · intro i hi t h86 ht hp hv
      exact (unusedStep t i hi ht h86 hp hv).2.2.2
  let t := initRegularTriples.eval s
  have htB : ProgramBoundedIn B s initRegularTriples :=
    ⟨⟨show 74 ≤ B by omega,show 71 ≤ B by omega⟩,show 75 ≤ B by omega,Nat.zero_le B⟩
  have htS : StoreValuesLe B t := program_eval_storeValuesLe s initRegularTriples hBN hS htB ⟨trivial,trivial⟩
  have htQ : Q t := by
    intro r hr hdom
    simp [t,initRegularTriples,eval_seq,eval_assign,Expr.eval,writeReg_diff,hr.1,hr.2.1]
  have htP : P (orig 0) t := by
    simp [t,P,orig,TripleRowsAt,initRegularTriples,eval_seq,eval_assign,Expr.eval,a,writeReg_diff]
  obtain ⟨huQ,huP,_,huS⟩ := forCnt_eval hL1 t htQ htP htS
  have huB := forCnt_bounded hL1 t htQ htP htS
  let u := (forCnt 88 3 emitDecodedTriple).eval t
  have huP' : P (pad 0) u := by
    have he : orig m = pad 0 := by
      change (cs.take cs.length).map clauseKeys = _
      simp [pad,paddingKeys]
    rw [← he]
    exact huP
  obtain ⟨hvQ,hvP,_,_⟩ := forCnt_eval hL2 u huQ huP' huS
  have hvB := forCnt_bounded hL2 u huQ huP' huS
  change P (regularKeyTriples f) _ at hvP
  simp only [buildRegularTriples,eval_seq,programBoundedIn_seq_iff]
  exact ⟨⟨hvP.1,hvP.2.1,hvP.2.2,hvQ⟩,htB,huB,hvB⟩

end ExplicitDivision.TheoremOne
