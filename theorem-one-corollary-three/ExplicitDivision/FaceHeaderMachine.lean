module

public import Mathlib
public import ExplicitDivision.PaletteDivisor
public import ExplicitDivision.FaceRowsMachine

/-! Compute the period and free-axis parity from a face's coordinate
codes and the shared prime palette. A zero code is the free-axis marker. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def faceAxisCode : Expr := .regInd (.add (.reg 92) (.reg 93))

def faceAxisPrimeAddr : Expr :=
  .add (.add (.reg 83) (.mul (.reg 84) (.reg 93))) (.sub faceAxisCode (.const 1))

def faceHeaderStep : Program :=
  .ifNZ faceAxisCode
    (.assign 69 (.mul (.reg 69) (.regInd faceAxisPrimeAddr)))
    (.assign 70 (.sub (.const 1) (.reg 70)))

def faceHeader : Program :=
  .seq (.assign 69 (.const 1)) (.seq (.assign 70 (.const 0)) (forCnt 93 94 faceHeaderStep))

theorem faceHeader_scanFree : ScanFree faceHeader :=
  ⟨trivial,trivial,ScanFree_forCnt ⟨trivial,trivial⟩⟩

abbrev FaceAxisEntry := ℕ × ℕ

def FaceAxisEntry.factor (x : FaceAxisEntry) : ℕ := if x.1 = 0 then 1 else x.2

def countFreeAxes (xs : List FaceAxisEntry) : ℕ := (xs.map Prod.fst).count 0

theorem FaceHeaderMachine_private_productWithFree_le (xs : List FaceAxisEntry) (hpos : ∀ x ∈ xs, 0 < x.2) :
    (xs.map FaceAxisEntry.factor).prod ≤ (xs.map Prod.snd).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : 0 < x.2 := hpos x (by simp)
    have hx : x.factor ≤ x.2 := by unfold FaceAxisEntry.factor; split <;> omega
    exact Nat.mul_le_mul hx (ih fun y hy => hpos y (by simp [hy]))

theorem faceHeader_correct_bounded (B : ℕ) (s : Store) (xs : List FaceAxisEntry)
    (hS : StoreValuesLe B s) (hbase : planScratchEnd < s 92) (hpbase : planScratchEnd < s 83)
    (hn : s 94 = xs.length) (hspan : s 92+xs.length ≤ B)
    (hc : NatWords s (s 92) (xs.map Prod.fst))
    (hp : ∀ i (hi : i < xs.length),
      let a := s 83+s 84*i+(xs[i].1-1)
      a ≤ B ∧ s a = xs[i].2)
    (hpos : ∀ x ∈ xs, 0 < x.2) (hprod : (xs.map Prod.snd).prod ≤ B) :
    let t := faceHeader.eval s
    (t 69 = (xs.map FaceAxisEntry.factor).prod ∧ t 70 = countFreeAxes xs % 2 ∧
      ∀ r, r ≠ 69 → r ≠ 70 → r ≠ 93 → t r = s r) ∧ ProgramBoundedIn B s faceHeader := by
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 69 → r ≠ 70 → r ≠ 93 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 69 = ((xs.take k).map FaceAxisEntry.factor).prod ∧
    t 70 = countFreeAxes (xs.take k) % 2
  have hbase' : 95 < s 92 := hbase
  have hpbase' : 95 < s 83 := hpbase
  have hB : 95 ≤ B := by omega
  have h92 {t : Store} (ht : Q t) : t 92 = s 92 := ht _ (by decide) (by decide) (by decide)
  have h83 {t : Store} (ht : Q t) : t 83 = s 83 := ht _ (by decide) (by decide) (by decide)
  have h84 {t : Store} (ht : Q t) : t 84 = s 84 := ht _ (by decide) (by decide) (by decide)
  have h94 {t : Store} (ht : Q t) : t 94 = n := (ht _ (by decide) (by decide) (by decide)).trans hn
  have hWords (i : ℕ) (hi : i < n) (t : Store) (ht : Q t) (h93 : t 93 = i) :
      faceAxisCode.eval t = xs[i].1 ∧
        faceAxisPrimeAddr.eval t = s 83+s 84*i+(xs[i].1-1) ∧
        t (faceAxisPrimeAddr.eval t) = xs[i].2 := by
    have hcode : faceAxisCode.eval t = xs[i].1 := by
      simp only [faceAxisCode,Expr.eval,h92 ht,h93]
      rw [ht _ (by omega) (by omega) (by omega)]
      have hi' : i < (xs.map Prod.fst).length := by simpa only [List.length_map] using hi
      have h := hc i hi'
      change s (s 92+i) = (xs.map Prod.fst)[i]'hi' at h
      simpa only [List.getElem_map] using h
    have ha : faceAxisPrimeAddr.eval t = s 83+s 84*i+(xs[i].1-1) := by
      simp only [faceAxisPrimeAddr,Expr.eval,h83 ht,h84 ht,h93,hcode]
    refine ⟨hcode,ha,?_⟩
    rw [ha,ht _ (by omega) (by omega) (by omega)]
    exact (hp i hi).2
  have hproduct (i : ℕ) (hi : i < n) :
      ((xs.take i).map FaceAxisEntry.factor).prod * xs[i].2 ≤ B := by
    have hfirst := FaceHeaderMachine_private_productWithFree_le (xs.take i) (fun x hx => hpos x (List.mem_of_mem_take hx))
    have hsecond : ((xs.take i).map Prod.snd).prod * xs[i].2 =
        ((xs.map Prod.snd).take (i+1)).prod := by
      rw [← List.map_take,List.take_succ_eq_append_getElem hi,List.map_append,List.prod_append]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact (Nat.mul_le_mul_right _ hfirst).trans (hsecond.trans_le
      ((product_prefix_le _ (by intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact hpos y hy) _).trans hprod))
  have step : CntStep 93 94 faceHeaderStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,⟨trivial,trivial⟩,?_,?_,fun _ => h94,?_,?_⟩
    · intro t v ht r hr hr' hr''
      rw [writeReg_diff _ _ _ _ hr'',ht _ hr hr' hr'']
    · intro k t v hp
      exact ⟨(writeReg_diff _ _ _ _ (by decide)).trans hp.1,
        (writeReg_diff _ _ _ _ (by decide)).trans hp.2⟩
    · intro i hi t h93 ht hP _
      obtain ⟨hc',ha,hp'⟩ := hWords i hi t ht h93
      have hnext : (xs.take (i+1)) = xs.take i ++ [xs[i]] := List.take_succ_eq_append_getElem hi
      have hp70 : t 70 = countFreeAxes (xs.take i) % 2 := hP.2
      have hp69 : t 69 = ((xs.take i).map FaceAxisEntry.factor).prod := hP.1
      by_cases h : xs[i].1 = 0
      · have he : faceHeaderStep.eval t = writeReg t 70 (1-t 70) := by
          simp [faceHeaderStep,hc',h,eval_assign,Expr.eval]
        rw [he]
        refine ⟨fun r h69 h70 h93 => (writeReg_diff _ _ _ _ h70).trans (ht _ h69 h70 h93),
          (writeReg_diff _ _ _ _ (by decide)).trans h93,?_⟩
        change (writeReg t 70 (1-t 70)) 69 = ((xs.take (i+1)).map FaceAxisEntry.factor).prod ∧
          (writeReg t 70 (1-t 70)) 70 = countFreeAxes (xs.take (i+1)) % 2
        have hcnt : countFreeAxes (xs.take i ++ [xs[i]]) = countFreeAxes (xs.take i)+1 := by
          simp only [countFreeAxes,List.map_append,List.map_cons,List.map_nil,List.count_append,h,
            List.count_cons_self,List.count_nil,Nat.zero_add]
        rw [writeReg_diff _ _ _ _ (by decide : (69 : ℕ) ≠ 70),writeReg_same,hp69,hp70,hnext]
        simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
          FaceAxisEntry.factor,ite_eq_left h,mul_one,hcnt,true_and]
        omega
      · have he : faceHeaderStep.eval t = writeReg t 69 (t 69*xs[i].2) := by
          simp [faceHeaderStep,hc',h,eval_assign,Expr.eval,hp']
        rw [he]
        refine ⟨fun r h69 h70 h93 => (writeReg_diff _ _ _ _ h69).trans (ht _ h69 h70 h93),
          (writeReg_diff _ _ _ _ (by decide)).trans h93,?_⟩
        change (writeReg t 69 (t 69*xs[i].2)) 69 = ((xs.take (i+1)).map FaceAxisEntry.factor).prod ∧
          (writeReg t 69 (t 69*xs[i].2)) 70 = countFreeAxes (xs.take (i+1)) % 2
        rw [writeReg_same,writeReg_diff _ _ _ _ (by decide : (70 : ℕ) ≠ 69),hp69,hp70,hnext]
        simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
          FaceAxisEntry.factor,ite_eq_right h,mul_one,countFreeAxes,List.count_append]
        simp [List.count_cons,h]
    · intro i hi t h93 ht hP hValues
      obtain ⟨hc',ha,hp'⟩ := hWords i hi t ht h93
      have haddr : faceAxisPrimeAddr.eval t ≤ B := ha.trans_le (hp i hi).1
      have hm : t 69*t (faceAxisPrimeAddr.eval t) ≤ B := by
        rw [hP.1,hp']; exact hproduct i hi
      have hd : t 92+t 93 ≤ B := by rw [h92 ht,h93]; omega
      have hw : t 83+t 84*t 93+(faceAxisCode.eval t-1) ≤ B := haddr
      have hcode : ExprBoundedIn B t faceAxisCode :=
        ⟨⟨show 92 ≤ B by omega,show 93 ≤ B by omega,hd⟩,hd⟩
      have hval : faceAxisCode.eval t ≤ B := hValues _
      have hPrime : ExprBoundedIn B t (.regInd faceAxisPrimeAddr) :=
        ⟨⟨⟨show 83 ≤ B by omega,⟨show 84 ≤ B by omega,show 93 ≤ B by omega,
              show t 84*t 93 ≤ B by omega⟩,show t 83+t 84*t 93 ≤ B by omega⟩,
            ⟨hcode,show 1 ≤ B by omega,hval⟩,hw⟩,haddr⟩
      exact ⟨hcode,⟨show 69 ≤ B by omega,show 69 ≤ B by omega,hPrime,hm⟩,
        ⟨show 70 ≤ B by omega,show 1 ≤ B by omega,show 70 ≤ B by omega,show 1 ≤ B by omega⟩⟩
  let t := writeReg (writeReg s 69 1) 70 0
  have htS : StoreValuesLe B t := storeValuesLe_writeReg (storeValuesLe_writeReg hS 69 (by omega)) 70 (by omega)
  have htQ : Q t := fun _ h h' _ => (writeReg_diff _ _ _ _ h').trans (writeReg_diff _ _ _ _ h)
  have htP : P 0 t := by simp [P,t,countFreeAxes,n,writeReg_diff]
  have h := forCnt_eval step t htQ htP htS
  have b := forCnt_bounded step t htQ htP htS
  have h' := h.2.1
  change _ = ((xs.take n).map FaceAxisEntry.factor).prod ∧ _ = countFreeAxes (xs.take n)%2 at h'
  simp only [n,List.take_length] at h'
  simp only [faceHeader,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  exact ⟨⟨h'.1,h'.2,h.1⟩,⟨show 69 ≤ B by omega,show 1 ≤ B by omega⟩,
    ⟨show 70 ≤ B by omega,show 0 ≤ B by omega⟩,b⟩

end ExplicitDivision.TheoremOne
