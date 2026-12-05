module

public import Mathlib
public import ExplicitDivision.DirectFaceWeight
public import ExplicitDivision.CanonicalOrder

/-! Sum the weights of active sites. The active flag is the first
word of a site record, followed by its numeric coordinate vector. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section3 Compiler

def siteRecordAddr : Expr :=
  .add (.reg 80) (.mul (.reg 82) (.add (.reg 94) (.const 1)))

def accumulateFaceWeight : Program :=
  .ifNZ (.regInd siteRecordAddr)
    (.seq (.assign 91 (.add siteRecordAddr (.const 1)))
      (.seq directFaceWeight (.assign 73 (.add (.reg 73) (.reg 58)))))
    .skip

def defaultFaceUpper : Program :=
  .seq (.assign 73 (.const 0)) (forCnt 82 81 accumulateFaceWeight)

theorem defaultFaceUpper_scanFree : ScanFree defaultFaceUpper :=
  ⟨trivial,ScanFree_forCnt ⟨⟨trivial,directFaceWeight_scanFree,trivial⟩,trivial⟩⟩

def activeWeight : Bool × List CopySlot → ℕ
  | (active, xs) => if active then (xs.map coordinateWeight).prod else 0

def SiteWeightsAt (s : Store) (base width : ℕ) (rows : List (Bool × List CopySlot)) : Prop :=
  ∀ i (hi : i < rows.length),
    let a := base+i*(width+1)
    s a = (if rows[i].1 then 1 else 0) ∧ rows[i].2.length = width ∧
      NatWords s (a+1) (rows[i].2.map fun x => x.2.1-1)

theorem defaultFaceUpper_correct_bounded (B : ℕ) (s : Store) (rows : List (Bool × List CopySlot))
    (hS : StoreValuesLe B s) (hbase : 95 < s 80) (hface : 95 < s 92) (hpalette : 95 < s 83)
    (hn : s 81 = rows.length) (hwidth : s 94+1 ≤ B)
    (hspan : s 80+rows.length*(s 94+1) ≤ B) (hfspan : s 92+s 94 ≤ B)
    (hdata : SiteWeightsAt s (s 80) (s 94) rows)
    (hfaceData : ∀ i (hi : i < rows.length),
      NatWords s (s 92) (rows[i].2.map Prod.fst))
    (hsitePos : ∀ i (hi : i < rows.length), ∀ x ∈ rows[i].2, 0 < x.2.1)
    (hprimes : ∀ i (hi : i < rows.length) j (hj : j < rows[i].2.length),
      let a := s 83+s 84*j+(rows[i].2[j].2.1-1)
      a ≤ B ∧ s a = rows[i].2[j].2.2)
    (hprod : ∀ i (hi : i < rows.length) j (hj : j < rows[i].2.length),
      (((rows[i].2.take j).map coordinateWeight).prod)*rows[i].2[j].2.2 ≤ B)
    (hreserve : ∀ i (hi : i < rows.length),
      ((rows.take i).map activeWeight).sum + (rows[i].2.map coordinateWeight).prod ≤ B) :
    let t := defaultFaceUpper.eval s
    (t 73 = (rows.map activeWeight).sum ∧
      ∀ r, r ≠ 58 → r ≠ 73 → r ≠ 82 → r ≠ 91 → r ≠ 93 → t r = s r) ∧
    ProgramBoundedIn B s defaultFaceUpper := by
  let n := rows.length
  let Q (t : Store) : Prop :=
    ∀ r, r ≠ 58 → r ≠ 73 → r ≠ 82 → r ≠ 91 → r ≠ 93 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 73 = ((rows.take k).map activeWeight).sum
  have hB : 95 ≤ B := by omega
  change s 80+n*(s 94+1) ≤ B at hspan
  have h81 {t : Store} (ht : Q t) : t 81 = n := (ht _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
  have hMem {t : Store} (ht : Q t) (r : ℕ) (hr : 95 < r) : t r = s r :=
    ht _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h80 {t : Store} (ht : Q t) : t 80 = s 80 := ht _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h94 {t : Store} (ht : Q t) : t 94 = s 94 := ht _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcount : n < B := by
    have h : n ≤ n*(s 94+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.succ_le_succ (Nat.zero_le (s 94)))
    omega
  have hstep (i : ℕ) (hi : i < n) (t : Store) (h82 : t 82 = i) (ht : Q t)
      (hp : P i t) (htS : StoreValuesLe B t) :
      let u := accumulateFaceWeight.eval t
      Q u ∧ u 82 = i ∧ P (i+1) u ∧ ProgramBoundedIn B t accumulateFaceWeight := by
    let a := s 80+i*(s 94+1)
    let x := rows[i]
    have ha : siteRecordAddr.eval t = a := by
      simp [siteRecordAddr,Expr.eval,h80 ht,h94 ht,h82,a]
    have ha₀ : 95 < a := by dsimp [a]; omega
    obtain ⟨hflag,hlen,hcoord⟩ := hdata i hi
    have hflag' : (Expr.regInd siteRecordAddr).eval t = if x.1 then 1 else 0 := by
      change t (siteRecordAddr.eval t) = _
      rw [ha,hMem ht _ ha₀]
      exact hflag
    have hlim : a+1+s 94 ≤ B := by
      have h := Nat.mul_le_mul_right (s 94+1) (Nat.succ_le_of_lt hi)
      change (i+1)*(s 94+1) ≤ n*(s 94+1) at h
      rw [Nat.succ_mul] at h
      dsimp [a]
      omega
    have hA : ExprBoundedIn B t siteRecordAddr := by
      change (80 ≤ B ∧ (82 ≤ B ∧ (94 ≤ B ∧ 1 ≤ B ∧ t 94+1 ≤ B) ∧
        t 82*(t 94+1) ≤ B) ∧ t 80+t 82*(t 94+1) ≤ B)
      rw [h80 ht,h94 ht,h82]
      dsimp [a] at hlim
      omega
    let v := writeReg t 91 (a+1)
    have hv (r : ℕ) (hr : r ≠ 91) : v r = t r := writeReg_diff _ _ _ _ hr
    have hvQ : Q v := fun r h1 h2 h3 h4 h5 => (hv r h4).trans (ht r h1 h2 h3 h4 h5)
    have hv91 : v 91 = a+1 := writeReg_same _ _ _
    have hv83 : v 83 = s 83 := hvQ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hv84 : v 84 = s 84 := hvQ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hv92 : v 92 = s 92 := hvQ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hvS : StoreValuesLe B v := storeValuesLe_writeReg htS _ (by omega)
    have hvFace : NatWords v (v 92) (x.2.map Prod.fst) := by
      rw [hv92]
      apply (hfaceData i hi).frame
      intro j hj
      exact hMem hvQ _ (by omega)
    have hvSite : NatWords v (v 91) (x.2.map fun y => y.2.1-1) := by
      rw [hv91]
      apply hcoord.frame
      intro j hj
      exact hMem hvQ _ (by omega)
    have hw := directFaceWeight_correct_bounded B v x.2 hvS
      (by rwa [hv92]) (by rw [hv91]; omega) (by rwa [hv83])
      ((h94 hvQ).trans hlen.symm) (by rw [hv91,hv92,hlen,← max_add_add_right]; exact max_le hlim hfspan)
      hvFace hvSite
      (hsitePos i hi)
      (by intro j hj; dsimp only; rw [hv83,hv84]; have hh := hprimes i hi j hj
          exact ⟨hh.1,(hMem hvQ _ (by omega)).trans hh.2⟩)
      (hprod i hi)
    let w := directFaceWeight.eval v
    have hw73 : w 73 = t 73 := (hw.1.2 _ (by decide) (by decide)).trans (hv _ (by decide))
    have hw58 : w 58 = (x.2.map coordinateWeight).prod := hw.1.1
    have hp73 : t 73 = ((rows.take i).map activeWeight).sum := hp
    have hsum : ((rows.take (i+1)).map activeWeight).sum =
        ((rows.take i).map activeWeight).sum + activeWeight x := by
      rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append]
      simp [x]
    have hva : (Program.assign 91 (.add siteRecordAddr (.const 1))).eval t = v := by
      simp [v,eval_assign,Expr.eval,ha]
    have haB : siteRecordAddr.eval t+1 ≤ B := by rw [ha]; omega
    have hbt : ProgramBoundedIn B t accumulateFaceWeight := by
      refine ⟨⟨hA,by rw [ha]; omega⟩,⟨?_,?_⟩,trivial⟩
      · exact ⟨show 91 ≤ B by omega,hA,show 1 ≤ B by omega,haB⟩
      · rw [hva]
        refine ⟨hw.2,show 73 ≤ B by omega,show 73 ≤ B by omega,show 58 ≤ B by omega,?_⟩
        change w 73+w 58 ≤ B
        rw [hw73,hw58,hp73]
        exact hreserve i hi
    by_cases hx : x.1
    · have he : accumulateFaceWeight.eval t = writeReg w 73 (w 73+w 58) := by
        have hf : t a = 1 := by
          change t (siteRecordAddr.eval t) = _ at hflag'
          rwa [ha,if_pos hx] at hflag'
        simp only [accumulateFaceWeight,Program.eval,Expr.eval,ha,hf,
          if_pos (by decide : (1 : ℕ) ≠ 0)]
        rfl
      rw [he]
      have hf (r : ℕ) (hr : r ≠ 58) (hr' : r ≠ 73) (hr'' : r ≠ 91) (hr''' : r ≠ 93) :
          writeReg w 73 (w 73+w 58) r = t r :=
        (writeReg_diff _ _ _ _ hr').trans ((hw.1.2 _ hr''' hr).trans (hv _ hr''))
      exact ⟨fun r h1 h2 h3 h4 h5 => (hf r h1 h2 h4 h5).trans (ht r h1 h2 h3 h4 h5),
        (hf _ (by decide) (by decide) (by decide) (by decide)).trans h82,
        by change writeReg w 73 (w 73+w 58) 73 = _
           rw [writeReg_same,hw73,hw58,hsum,hp73]
           simp [activeWeight,hx],
        hbt⟩
    · have he : accumulateFaceWeight.eval t = t := by simp [accumulateFaceWeight,Program.eval,hflag',hx]
      rw [he]
      exact ⟨ht,h82,by change t 73 = _; rw [hsum]; simpa [activeWeight,hx] using hp73,hbt⟩
  have hLoop : CntStep 82 81 accumulateFaceWeight n B Q P := by
    refine ⟨by decide,by omega,hcount,by omega,?_,
      ?_,?_,fun _ => h81,?_,?_⟩
    · exact ⟨⟨trivial,directFaceWeight_scanFree,trivial⟩,trivial⟩
    · intro t j ht r h1 h2 h3 h4 h5
      rw [writeReg_diff _ _ _ _ h3,ht _ h1 h2 h3 h4 h5]
    · intro j t v ht
      change writeReg t 82 v 73 = _
      rwa [writeReg_diff _ _ _ _ (by decide : (73 : ℕ) ≠ 82)]
    · intro i hi t h82 ht hp hvalues
      exact ⟨(hstep i hi t h82 ht hp hvalues).1,(hstep i hi t h82 ht hp hvalues).2.1,
        (hstep i hi t h82 ht hp hvalues).2.2.1⟩
    · intro i hi t h82 ht hp hvalues
      exact (hstep i hi t h82 ht hp hvalues).2.2.2
  let t := writeReg s 73 0
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (Nat.zero_le B)
  have htQ : Q t := fun _ _ h _ _ _ => writeReg_diff _ _ _ _ h
  have htP : P 0 t := by simp [P,t]
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hLoop t htQ htP htS
  have hb := forCnt_bounded hLoop t htQ htP htS
  change _ = ((rows.take n).map activeWeight).sum at hp
  simp only [n,List.take_length] at hp
  simp only [defaultFaceUpper,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  exact ⟨⟨hp,hq⟩,⟨show 73 ≤ B by omega,Nat.zero_le B⟩,hb⟩

end ExplicitDivision.TheoremOne
