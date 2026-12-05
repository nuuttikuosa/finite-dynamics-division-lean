module

public import Mathlib
public import ExplicitDivision.SiteCatalogLayout
public import ExplicitDivision.StoreTriples
public import ExplicitDivision.QuotientSize
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Copy successive pairs out of a site vector. The quotient of the
pair index by the number of digits is its plane number. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3

def loadPairWords : Program :=
  .seq (.assign 89 (.reg 8))
    (.seq (.assign 90 (.regInd (.add (.reg 65) (.mul (.const 2) (.reg 68)))))
      (.assign 91 (.regInd (.add (.add (.reg 65) (.mul (.const 2) (.reg 68))) (.const 1)))))

def packPairStep : Program :=
  .seq (.assign 7 (.reg 68)) (.seq quotientSize (.seq loadPairWords pushKeyTriple))

def packSitePairs : Program :=
  .seq (.assign 74 (.reg 66)) (.seq (.assign 75 (.const 0)) (forCnt 68 69 packPairStep))

theorem PackSitePairs_private_packPairStep_scanFree : ScanFree packPairStep :=
  ⟨trivial,quotientSize_scanFree,⟨trivial,trivial,trivial⟩,pushKeyTriple_scanFree⟩

theorem packSitePairs_scanFree : ScanFree packSitePairs :=
  ⟨trivial,trivial,ScanFree_forCnt PackSitePairs_private_packPairStep_scanFree⟩

abbrev PackPairsKeeps (r : ℕ) : Prop :=
  r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 23 ∧ r ≠ 68 ∧ r ≠ 74 ∧ r ≠ 75 ∧ r ≠ 89 ∧ r ≠ 90 ∧ r ≠ 91

theorem packSitePairs_correct_bounded (B : ℕ) (s : Store) {u g : ℕ} (v : Node u g)
    (hS : StoreValuesLe B s) (hsrc : 95 < s 65) (hdst : 95 < s 66)
    (hg : 0 < g) (hradix : s 6 = g) (hn : s 69 = 3*g)
    (hmem : NatWords s (s 65) (siteCode v))
    (hsep : s 65+6*g+1 ≤ s 66 ∨ s 66+9*g ≤ s 65)
    (hcap : max (s 65+6*g+1) (s 66+9*g) ≤ B) :
    let t := packSitePairs.eval s
    (TripleRowsAt t (s 66) (packedSitePairs v) ∧
      ∀ r, PackPairsKeeps r → (r < s 66 ∨ s 66+9*g ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s packSitePairs := by
  let xs := packedSitePairs v
  let a := s 66
  let b := s 65
  let n := xs.length
  have hN : n = 3*g := packedSitePairs_length v
  have h3n : 3*n = 9*g := by rw [hN]; omega
  have hsrc' : 95 < b := hsrc
  have hdst' : 95 < a := hdst
  have capd : a+3*n ≤ B := by rw [h3n]; exact (le_max_right _ _).trans hcap
  have caps : b+6*g+1 ≤ B := (le_max_left _ _).trans hcap
  have hB : 95 ≤ B := by omega
  let Q (t : Store) := ∀ r, PackPairsKeeps r → (r < a ∨ a+3*n ≤ r) → t r = s r
  let P (i : ℕ) (t : Store) :=
    t 74 = a+3*i ∧ t 75 = i ∧ TripleRowsAt t a (xs.take i)
  have h69 (t : Store) (ht : Q t) : t 69 = n :=
    (ht _ (by decide) (Or.inl (by omega))).trans (hn.trans hN.symm)
  have hstep (i : ℕ) (hi : i < n) (t : Store) (h68 : t 68 = i) (ht : Q t)
      (hp : P i t) :
      let out := packPairStep.eval t
      Q out ∧ out 68 = i ∧ P (i+1) out ∧ ProgramBoundedIn B t packPairStep := by
    let x := xs[i]
    let t₁ := writeReg t 7 (t 68)
    let q := quotientSize.eval t₁
    let w := loadPairWords.eval q
    have hq (r : ℕ) (h7 : r ≠ 7) (h8 : r ≠ 8) (h23 : r ≠ 23) : q r = t r :=
      (quotientSize_frame _ r h8 h23).trans (writeReg_diff _ _ _ _ h7)
    have hq65 : q 65 = b := (hq _ (by decide) (by decide) (by decide)).trans
      (ht _ (by decide) (Or.inl (by omega)))
    have hq68 : q 68 = i := (hq _ (by decide) (by decide) (by decide)).trans h68
    have hq6 : t₁ 6 = g := (writeReg_diff _ _ _ _ (by decide)).trans
      ((ht _ (by decide) (Or.inl (by omega))).trans hradix)
    have hq7 : t₁ 7 = i := (writeReg_same _ _ _).trans h68
    have hx : q 8 = x.1 := by
      rw [show q 8 = t₁ 7/t₁ 6 from quotientSize_correct t₁ (by omega),hq7,hq6]
      exact (packedSitePairs_owner v hg i hi).symm
    have hm (j : ℕ) (hj : j ≤ 1) : q (b+2*i+j) = s (b+2*i+j) := by
      rw [hq _ (by omega) (by omega) (by omega)]
      have hfr : b+2*i+j < a ∨ a+3*n ≤ b+2*i+j := by
        rcases hsep with hf|hf <;> dsimp [a,b] at * <;> omega
      exact ht _ (by unfold PackPairsKeeps; omega) hfr
    obtain ⟨hx0,hx1⟩ := packedSitePairs_coordinates v i hi
    have hm0 : q (b+2*i) = x.2.1 := by
      rw [← Nat.add_zero (b+2*i),hm 0 (by decide),Nat.add_zero]
      exact (hmem _ _).trans hx0
    have hm1 : q (b+2*i+1) = x.2.2 := (hm 1 (by decide)).trans ((hmem _ _).trans hx1)
    have hw (r : ℕ) (h89 : r ≠ 89) (h90 : r ≠ 90) (h91 : r ≠ 91) : w r = q r := by
      simp [w,loadPairWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,h89,h90,h91]
    have hw89 : w 89 = x.1 := by
      simp [w,loadPairWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx]
    have hw90 : w 90 = x.2.1 := by
      simp [w,loadPairWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,hq65,hq68,hm0,
        show b+2*i ≠ 89 by omega]
    have hw91 : w 91 = x.2.2 := by
      simp [w,loadPairWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,hq65,hq68,hm1,
        show b+2*i+1 ≠ 89 by omega,show b+2*i+1 ≠ 90 by omega]
    have hwQ (r : ℕ) (hr : PackPairsKeeps r) : w r = t r :=
      (hw r hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2).trans
        (hq r hr.1 hr.2.1 hr.2.2.1)
    have hwP : TripleRowsAt w a (xs.take i) := by
      intro k hk
      apply (hp.2.2 k hk).frame
      intro j hj
      apply hwQ
      unfold PackPairsKeeps
      omega
    have h74 : w 74 = a+3*i := (hw 74 (by decide) (by decide) (by decide)).trans
      ((hq 74 (by decide) (by decide) (by decide)).trans hp.1)
    have h75 : w 75 = i := (hw 75 (by decide) (by decide) (by decide)).trans
      ((hq 75 (by decide) (by decide) (by decide)).trans hp.2.1)
    have hi' : (xs.take i).length = i := by simp [Nat.min_eq_left hi.le,n]
    have hp' := pushKeyTriple_append (B := B) hwP (by rw [hi']; exact h74) hdst'
      (by rw [h74]; omega) (by rw [h75]; omega) hw89 hw90 hw91
    have he : xs.take (i+1) = xs.take i ++ [x] := List.take_succ_eq_append_getElem hi
    have hload : ProgramBoundedIn B q loadPairWords := by
      bounded_simp [loadPairWords]
      all_goals try rw [hq65,hq68]
      all_goals omega
    have hqB : ProgramBoundedIn B t₁ quotientSize :=
      quotientSize_bounded _ _ (by omega) (by rw [hq7]; omega)
    simp only [packPairStep,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
    change _ ∧ _ ∧ _ ∧ (ProgramBoundedIn B t (.assign 7 (.reg 68)) ∧
      ProgramBoundedIn B t₁ quotientSize ∧ ProgramBoundedIn B q loadPairWords ∧
      ProgramBoundedIn B w pushKeyTriple)
    refine ⟨?_,?_,?_,⟨show 7 ≤ B by omega,show 68 ≤ B by omega⟩,hqB,hload,hp'.2.2.2.2⟩
    · intro r hr hf
      exact (hp'.2.2.2.1 r ⟨hr.2.2.2.2.1,hr.2.2.2.2.2.1⟩ (by rw [h74]; omega)).trans
        ((hwQ r hr).trans (ht r hr hf))
    · exact (hp'.2.2.2.1 _ (by decide) (by rw [h74]; omega)).trans
        ((hw _ (by decide) (by decide) (by decide)).trans hq68)
    · change P (i+1) (pushKeyTriple.eval w)
      refine ⟨?_,hp'.2.2.1.trans (by rw [h75]),?_⟩
      · rw [hp'.2.1,List.length_append,hi']
        rfl
      · rw [he]
        exact hp'.1
  have hloop : CntStep 68 69 packPairStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,PackSitePairs_private_packPairStep_scanFree,?_,?_,h69,?_,?_⟩
    · intro t j ht r hr ha
      rw [writeReg_diff _ _ _ _ hr.2.2.2.1,ht _ hr ha]
    · intro k t j hp
      exact ⟨(writeReg_diff _ _ _ _ (by decide)).trans hp.1,
        (writeReg_diff _ _ _ _ (by decide)).trans hp.2.1,
        fun i hi => (hp.2.2 i hi).frame (fun r hr => writeReg_diff _ _ _ _ (by omega))⟩
    · intro i hi t h68 ht hp _
      exact ⟨(hstep i hi t h68 ht hp).1,(hstep i hi t h68 ht hp).2.1,(hstep i hi t h68 ht hp).2.2.1⟩
    · intro i hi t h68 ht hp _
      exact (hstep i hi t h68 ht hp).2.2.2
  let t := writeReg (writeReg s 74 a) 75 0
  have htS : StoreValuesLe B t :=
    storeValuesLe_writeReg (storeValuesLe_writeReg hS _ (hS 66)) _ (Nat.zero_le B)
  have htQ : Q t := fun r hr _ =>
    (writeReg_diff _ _ _ _ hr.2.2.2.2.2.1).trans (writeReg_diff _ _ _ _ hr.2.2.2.2.1)
  have htP : P 0 t := by simp [P,t,TripleRowsAt,writeReg_diff]
  obtain ⟨hQ,hP,_,_⟩ := forCnt_eval hloop t htQ htP htS
  have hb := forCnt_bounded hloop t htQ htP htS
  simp only [packSitePairs,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  have hD := hP.2.2
  change TripleRowsAt _ a (xs.take xs.length) at hD
  rw [List.take_length] at hD
  refine ⟨⟨hD,?_⟩,⟨show 74 ≤ B by omega,show 66 ≤ B by omega⟩,
    ⟨show 75 ≤ B by omega,Nat.zero_le B⟩,hb⟩
  intro r hr hdom
  exact hQ r hr (by rw [h3n]; exact hdom)

end ExplicitDivision.TheoremOne
