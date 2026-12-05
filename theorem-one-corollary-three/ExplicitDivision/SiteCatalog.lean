module

public import Mathlib
public import ExplicitDivision.BuildSiteRecord
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Enumerate the site arena in the order of the mathematical compiler.
Each iteration writes its own record. The two temporary arrays may overlap. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33 Compiler

def SiteCatalogAt (n : ℕ) (s : Store) (a : ℕ)
    (vs : List (Node (alphabetSize n) (digitCount n))) : Prop :=
  ∀ i (hi : i < vs.length),
    NatWords s (a+i*(6*digitCount n+2)) ((canonicalSiteActive n vs[i]).toNat::siteCode vs[i])

def SiteCatalogAtRadix {radix g : ℕ} (flag : Node radix g → Bool) (s : Store) (a : ℕ)
    (vs : List (Node radix g)) : Prop :=
  ∀ i (hi : i < vs.length),
    NatWords s (a+i*(6*g+2)) ((flag vs[i]).toNat::siteCode vs[i])

def siteRecordInputs : Program :=
  .seq (.assign 6 (.const 3))
    (.seq (.assign 7 (.reg 88)) (.seq (.assign 47 (.reg 42))
      (.seq (.assign 55 (.reg 84))
        (.assign 65 (.add (.add (.reg 80) (.mul (.reg 88) (.add (.reg 49) (.const 2)))) (.const 1))))))

def siteRecordStep : Program := .seq siteRecordInputs buildSiteRecord

def buildSiteCatalog : Program := forCnt 88 81 siteRecordStep

theorem buildSiteCatalog_scanFree : ScanFree buildSiteCatalog :=
  ScanFree_forCnt ⟨⟨trivial,trivial,trivial,trivial,trivial⟩,buildSiteRecord_scanFree⟩

abbrev SiteCatalogKeeps (r : ℕ) : Prop :=
  BuildSiteRecordKeeps r ∧ r ≠ 55 ∧ r ≠ 65 ∧ r ≠ 88

theorem SiteCatalog_private_siteCodeAt_decodeOrdinal (radix g i : ℕ) (hu : 0 < radix)
    (hi : i < (nodeEnumeration radix g).values.length) :
    decodeOrdinal radix 3 (6*g) i =
      siteCode (nodeEnumeration radix g).values[i] := by
  have h := canonicallyDecodedSites radix g hu
  have hlen := congrArg List.length h
  simp only [List.length_map] at hlen
  have hi' : i < (List.range (axisRadices radix g 0).prod).length :=
    hlen.symm ▸ hi
  have hh := congrArg (fun xs : List (List ℕ) => xs[i]?) h
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.map_some,Option.some.injEq,List.getElem_range] using hh

set_option maxHeartbeats 1500000 in
theorem buildSiteCatalog_polyradix (B n radix g : ℕ) (flag : Node radix g → Bool) (s : Store)
    (hS : StoreValuesLe B s) (h2 : s 2 = n) (h49 : s 49 = 6*g)
    (h69 : s 69 = 3*g) (h70 : s 70 = g)
    (h84 : s 84 = radix)
    (hbuf : 95 < s 42) (hpbase : 95 < s 72) (hbase : 96 < s 80)
    (hsep : s 42+6*g+1 ≤ s 80) (hpsep : s 72+9*g ≤ s 80)
    (hN : s 81 = (nodeEnumeration radix g).values.length)
    (hspan : s 80+s 81*(6*g+2) ≤ B)
    (hpos : 0 < g) (hradix : 0 < radix) (hkeys : 2*n ≤ B) (halphabet : radix ≤ B)
    (hflag : ∀ v, flag v = true ↔ (∀ x ∈ packedSitePairs v, pairAdmissible v.1.val x) ∧
      encodeDigits radix (literalDigits v.1.val (packedSitePairs v)) < 2*n)
    (hhorner : ∀ (v : Node radix g) (i : ℕ) (hi : i < (packedSitePairs v).length),
      (packedSitePairs v)[i].2.1 + radix *
        encodeDigits radix (literalDigits v.1.val ((packedSitePairs v).drop (i+1))) ≤ B) :
    let vs := (nodeEnumeration radix (g)).values
    let t := buildSiteCatalog.eval s
    (SiteCatalogAtRadix flag t (s 80) vs ∧
      ∀ r, SiteCatalogKeeps r →
        (r < s 42 ∨ s 42+6*g+1 ≤ r) →
        (r < s 72 ∨ s 72+9*g ≤ r) →
        (r < s 80 ∨ s 80+s 81*(6*g+2) ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s buildSiteCatalog := by
  let vs := (nodeEnumeration radix g).values
  let k := vs.length
  let a := s 80
  let d := 6*g+2
  let reverseBase := s 42
  let pairBase := s 72
  let Q (t : Store) := ∀ r, SiteCatalogKeeps r →
    (r < reverseBase ∨ reverseBase+6*g+1 ≤ r) →
    (r < pairBase ∨ pairBase+9*g ≤ r) →
    (r < a ∨ a+k*d ≤ r) → t r = s r
  let P (i : ℕ) (t : Store) := SiteCatalogAtRadix flag t a (vs.take i)
  change s 81 = k at hN
  have hB : 95 ≤ B := by omega
  have hBspan : a+k*d ≤ B := by rw [← hN]; exact hspan
  have hb₀ : 95 < reverseBase := hbuf
  have hb₁ : 95 < pairBase := hpbase
  have hb₂ : 96 < a := hbase
  have hk : k < B := by
    have hmul : k ≤ k*d := by
      conv_lhs => rw [← Nat.mul_one k]
      exact Nat.mul_le_mul_left _ (by dsimp [d]; omega)
    omega
  have qLow (t : Store) (ht : Q t) (r : ℕ) (h : r ≤ 95) (hr : SiteCatalogKeeps r) : t r = s r :=
    ht r hr (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hs81 (t : Store) (ht : Q t) : t 81 = k :=
    (qLow t ht _ (by decide) (by decide)).trans hN
  have hstep (i : ℕ) (hi : i < k) (t : Store) (h88 : t 88 = i) (ht : Q t)
      (hp : P i t) (htS : StoreValuesLe B t) :
      let out := siteRecordStep.eval t
      Q out ∧ out 88 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t siteRecordStep := by
    let u := siteRecordInputs.eval t
    let v := vs[i]
    let p := a+i*d
    have hpend : p+d ≤ a+k*d := by
      have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at h
      dsimp [p]; omega
    have hpB : p+d ≤ B := hpend.trans hBspan
    have ht49 : t 49 = 6*g := (qLow t ht _ (by decide) (by decide)).trans h49
    have ht80 : t 80 = a := qLow t ht _ (by decide) (by decide)
    have huF (r : ℕ) (h6 : r ≠ 6) (h7 : r ≠ 7) (h47 : r ≠ 47)
        (h55 : r ≠ 55) (h65 : r ≠ 65) : u r = t r := by
      simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,h6,h7,h47,h55,h65]
    have ht42 : t 42 = reverseBase := qLow t ht _ (by decide) (by decide)
    have ht84 : t 84 = radix := (qLow t ht _ (by decide) (by decide)).trans h84
    have hUbound : ProgramBoundedIn B t siteRecordInputs := by
      have hd : d ≤ B := by dsimp [p] at hpB; omega
      bounded_simp [siteRecordInputs]
      all_goals try rw [h88,ht49,ht80]
      all_goals dsimp [p,d] at hpB hd
      all_goals omega
    have huS := program_eval_storeValuesLe _ _ (by omega) htS hUbound
      (by exact ⟨trivial,trivial,trivial,trivial,trivial⟩)
    have hu6 : u 6 = 3 := by simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff]
    have hu7 : u 7 = i := by simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,h88]
    have hu47 : u 47 = reverseBase := by
      simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,ht42]
    have hu55 : u 55 = radix := by
      simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,ht84]
    have hu65 : u 65 = p+1 := by
      simp [u,siteRecordInputs,eval_seq,eval_assign,Expr.eval,writeReg_diff,h88,ht49,ht80,p,d]
    have huLow (r : ℕ) (h : r ≤ 95) (hr : SiteCatalogKeeps r) : u r = s r :=
      (huF r hr.1.2.1 hr.1.1.1 hr.1.1.2.2.2.2 hr.2.1 hr.2.2.1).trans (qLow t ht r h hr)
    have hu72 : u 72 = pairBase := huLow _ (by decide) (by decide)
    have hu49 : u 49 = 6*g := (huLow _ (by decide) (by decide)).trans h49
    have hu69 : u 69 = 3*g := (huLow _ (by decide) (by decide)).trans h69
    have hu70 : u 70 = g := (huLow _ (by decide) (by decide)).trans h70
    have hu2 : u 2 = n := (huLow _ (by decide) (by decide)).trans h2
    have hu84 : u 84 = radix := (huLow _ (by decide) (by decide)).trans h84
    have hv := buildSiteRecord_polyradix B n radix g u v (flag v) huS (by rwa [hu47])
      (by rw [hu65]; dsimp [p]; omega) (by rwa [hu72])
      (by left; rw [hu47,hu65]; dsimp [p]; omega)
      (by right; rw [hu72,hu65]; dsimp [p]; omega)
      (by rw [hu47,hu65,max_eq_right (by dsimp [p]; omega)]; dsimp [d] at hpB; omega)
      (by
        rw [hu65,hu72]
        apply max_le
        · change p+1+6*g+1 ≤ B
          dsimp [d] at hpB
          omega
        · change pairBase+9*g ≤ B
          exact hpsep.trans (by omega))
      hu6 hu55 hu49 hu70 hu69 hu2 hu84 hpos hradix hkeys halphabet (hflag v) (hhorner v)
      (by rw [hu7]; exact SiteCatalog_private_siteCodeAt_decodeOrdinal radix g i hradix hi)
    let out := buildSiteRecord.eval u
    have hvD : NatWords out p ((flag v).toNat::siteCode v) := by
      have hh := hv.1.1
      rw [hu65,Nat.add_sub_cancel] at hh
      exact hh
    have hvF (r : ℕ) (hr : BuildSiteRecordKeeps r)
        (hrev : r < reverseBase ∨ reverseBase+6*g+1 ≤ r)
        (hpair : r < pairBase ∨ pairBase+9*g ≤ r)
        (hrow : r < p ∨ p+d ≤ r) : out r = u r := by
      apply hv.1.2 r hr (by rwa [hu47]) _ (by rwa [hu72])
      rw [hu65,Nat.add_sub_cancel]
      dsimp [d] at hrow
      omega
    simp only [siteRecordStep,eval_seq,programBoundedIn_seq_iff]
    refine ⟨?_,?_,?_,hUbound,hv.2⟩
    · intro r hr hr' hr'' hdom
      exact (hvF r hr.1 hr' hr'' (by dsimp [p]; omega)).trans
        ((huF r hr.1.2.1 hr.1.1.1 hr.1.1.2.2.2.2 hr.2.1 hr.2.2.1).trans
          (ht _ hr hr' hr'' hdom))
    · exact (hvF _ (by decide) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by dsimp [p]; omega))).trans
        ((huF _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h88)
    · change SiteCatalogAtRadix flag out a (vs.take (i+1))
      rw [List.take_succ_eq_append_getElem hi]
      intro j hj
      by_cases he : j < (vs.take i).length
      · rw [List.getElem_append_left he]
        apply (hp j he).frame
        intro k hk'
        have hLT : k < d := by
          simp only [List.length_cons,siteCode_length] at hk'
          change k < 6*g+2
          omega
        have hJ : j < i := by simp only [List.length_take] at he; omega
        have hmul : j*d+d ≤ i*d := by
          have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hJ)
          simpa [Nat.succ_mul] using h
        have hcell := hvF (a+j*d+k) (by unfold BuildSiteRecordKeeps StoreDigitRun ActiveRecordKeeps PackPairsKeeps; omega)
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by dsimp [p]; omega))
        exact hcell.trans (huF _ (by omega) (by omega) (by omega) (by omega) (by omega))
      · have hj' : j = i := by
          have hs : (vs.take i).length = i := by simp [Nat.min_eq_left hi.le,k]
          simp only [List.length_append,List.length_cons,List.length_nil,hs] at hj
          omega
        subst j
        have hs : (vs.take i).length = i := by simp [Nat.min_eq_left hi.le,k]
        have he : (vs.take i).length ≤ i := hs.le
        have hlast : (vs.take i++[vs[i]])[i] = vs[i] := by
          simp only [List.getElem_append_right he,hs,Nat.sub_self,List.getElem_cons_zero]
        rw [hlast]
        exact hvD
  have hloop : CntStep 88 81 siteRecordStep k B Q P := by
    refine ⟨by decide,by omega,hk,by omega,⟨⟨trivial,trivial,trivial,trivial,trivial⟩,buildSiteRecord_scanFree⟩,
      ?_,?_,hs81,?_,?_⟩
    · intro t j ht r hr h1 h2 h3
      rw [writeReg_diff _ _ _ _ hr.2.2.2,ht _ hr h1 h2 h3]
    · intro k t j hp i hi
      exact (hp i hi).frame (fun l hl => writeReg_diff _ _ _ _ (by omega))
    · intro i hi t h88 ht hp hV
      have h := hstep i hi t h88 ht hp hV
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro i hi t h88 ht hp hV
      exact (hstep i hi t h88 ht hp hV).2.2.2
  have hQ : Q s := fun _ _ _ _ _ => rfl
  have hP : P 0 s := by simp [P,SiteCatalogAtRadix]
  obtain ⟨hQ',hP',_,_⟩ := forCnt_eval hloop s hQ hP hS
  have hb := forCnt_bounded hloop s hQ hP hS
  change SiteCatalogAtRadix flag (buildSiteCatalog.eval s) a (vs.take vs.length) at hP'
  rw [List.take_length] at hP'
  exact ⟨⟨hP',fun r hr h1 h2 h3 => hQ' r hr h1 h2 (by rw [← hN]; exact h3)⟩,hb⟩

set_option maxHeartbeats 1500000 in
theorem buildSiteCatalog_correct_bounded (B n : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (h2 : s 2 = n) (h49 : s 49 = 6*digitCount n)
    (h69 : s 69 = 3*digitCount n) (h70 : s 70 = digitCount n)
    (h84 : s 84 = alphabetSize n)
    (hbuf : 95 < s 42) (hpbase : 95 < s 72) (hbase : 96 < s 80)
    (hsep : s 42+6*digitCount n+1 ≤ s 80) (hpsep : s 72+9*digitCount n ≤ s 80)
    (hN : s 81 = (nodeEnumeration (alphabetSize n) (digitCount n)).values.length)
    (hspan : s 80+s 81*(6*digitCount n+2) ≤ B)
    (hsize : scale n^4 ≤ B) (hkeys : 2*n ≤ B) (halphabet : alphabetSize n ≤ B) :
    let vs := (nodeEnumeration (alphabetSize n) (digitCount n)).values
    let t := buildSiteCatalog.eval s
    (SiteCatalogAt n t (s 80) vs ∧
      ∀ r, SiteCatalogKeeps r →
        (r < s 42 ∨ s 42+6*digitCount n+1 ≤ r) →
        (r < s 72 ∨ s 72+9*digitCount n ≤ r) →
        (r < s 80 ∨ s 80+s 81*(6*digitCount n+2) ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s buildSiteCatalog :=
  buildSiteCatalog_polyradix B n (alphabetSize n) (digitCount n) (canonicalSiteActive n) s
    hS h2 h49 h69 h70 h84 hbuf hpbase hbase hsep hpsep hN hspan (digitCount_spec n).1
    (by have := (alphabetSize_spec n).1; omega) hkeys halphabet
    (fun v => (canonicalSiteActive_iff n v).trans (packedSitePairs_active_iff n v))
    (fun v i hi => (bitsOfSite_horner v i hi).trans hsize)

end ExplicitDivision.TheoremOne
