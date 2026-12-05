module

public import Mathlib
public import ExplicitDivision.FaceWeightMachine
public import ExplicitDivision.FaceHeaderMachine

/-! Compute a weight directly from two numeric coordinate vectors and
the prime palette, using a constant number of scratch registers. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def siteAxisDigit : Expr := .regInd (.add (.reg 91) (.reg 93))

def siteAxisPrimeAddr : Expr :=
  .add (.add (.reg 83) (.mul (.reg 84) (.reg 93))) siteAxisDigit

def directWeightStep : Program :=
  .ifNZ faceAxisCode
    (.ifNZ (.eq faceAxisCode (.add siteAxisDigit (.const 1))) .skip (.assign 58 (.const 0)))
    (.assign 58 (.mul (.reg 58) (.regInd siteAxisPrimeAddr)))

def directFaceWeight : Program :=
  .seq (.assign 58 (.const 1)) (forCnt 93 94 directWeightStep)

theorem directFaceWeight_scanFree : ScanFree directFaceWeight :=
  ⟨trivial,ScanFree_forCnt ⟨⟨trivial,trivial⟩,trivial⟩⟩

theorem directFaceWeight_correct_bounded (B : ℕ) (s : Store) (xs : List CopySlot)
    (hS : StoreValuesLe B s) (hbase : 95 < s 92) (hsite : 95 < s 91)
    (hpalette : 95 < s 83) (hlen : s 94 = xs.length)
    (hcap : max (s 91) (s 92)+xs.length ≤ B)
    (hf : NatWords s (s 92) (xs.map Prod.fst))
    (hv : NatWords s (s 91) (xs.map fun x => x.2.1-1))
    (hpos : ∀ x ∈ xs, 0 < x.2.1)
    (hp : ∀ i (hi : i < xs.length),
      let a := s 83+s 84*i+(xs[i].2.1-1)
      a ≤ B ∧ s a = xs[i].2.2)
    (hprod : ∀ i (hi : i < xs.length),
      (((xs.take i).map coordinateWeight).prod)*xs[i].2.2 ≤ B) :
    let t := directFaceWeight.eval s
    (t 58 = (xs.map coordinateWeight).prod ∧
      ∀ r, r ≠ 93 → r ≠ 58 → t r = s r) ∧ ProgramBoundedIn B s directFaceWeight := by
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 93 → r ≠ 58 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 58 = ((xs.take k).map coordinateWeight).prod
  have hB : 95 ≤ B := by omega
  have hn : n < B := by omega
  have h94 {t : Store} (ht : Q t) : t 94 = n := (ht _ (by decide) (by decide)).trans hlen
  have hRead {t : Store} {i : ℕ} (hi : i < xs.length) (ht : Q t) (h93 : t 93 = i) :
      faceAxisCode.eval t = xs[i].1 ∧ siteAxisDigit.eval t+1 = xs[i].2.1 ∧
        siteAxisPrimeAddr.eval t = s 83+s 84*i+(xs[i].2.1-1) ∧
        t (siteAxisPrimeAddr.eval t) = xs[i].2.2 := by
    have hc : faceAxisCode.eval t = xs[i].1 := by
      simp only [faceAxisCode,Expr.eval,ht 92 (by decide) (by decide),h93]
      rw [ht _ (by omega) (by omega)]
      have h := hf i (by simpa using hi)
      change s (s 92+i) = (xs.map Prod.fst)[i]'(by simpa using hi) at h
      rwa [List.getElem_map] at h
    have hd : siteAxisDigit.eval t = xs[i].2.1-1 := by
      simp only [siteAxisDigit,Expr.eval,ht 91 (by decide) (by decide),h93]
      rw [ht _ (by omega) (by omega)]
      have h := hv i (by simpa using hi)
      change s (s 91+i) = (xs.map fun x => x.2.1-1)[i]'(by simpa using hi) at h
      rwa [List.getElem_map] at h
    have hpos' := hpos xs[i] (List.getElem_mem hi)
    have ha : siteAxisPrimeAddr.eval t = s 83+s 84*i+(xs[i].2.1-1) := by
      simp only [siteAxisPrimeAddr,Expr.eval,ht 83 (by decide) (by decide),
        ht 84 (by decide) (by decide),h93,hd]
    refine ⟨hc,by omega,ha,?_⟩
    rw [ha,ht _ (by omega) (by omega)]
    exact (hp i hi).2
  have hstep : CntStep 93 94 directWeightStep n B Q P := by
    refine ⟨by decide, by omega, hn, by omega, ⟨⟨trivial,trivial⟩,trivial⟩,
      ?_, ?_, fun _ => h94, ?_, ?_⟩
    · intro t v ht r hr hr'
      rw [writeReg_diff _ _ _ _ hr, ht _ hr hr']
    · intro k t v ht
      change (writeReg t 93 v) 58 = _
      rw [writeReg_diff _ _ _ _ (by decide : (58 : ℕ) ≠ 93)]
      exact ht
    · intro i hi t h93 ht hP _
      obtain ⟨h₀,h₁',_,h₂⟩ := hRead hi ht h93
      have hFrame (r : ℕ) (hr : r ≠ 58) : directWeightStep.eval t r = t r := by
        by_cases hf : xs[i].1 = 0
        · simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hf,writeReg_diff,hr]
        · by_cases he : xs[i].1 = xs[i].2.1
          · simp only [he] at hf
            simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hf,he,writeReg_diff,hr]
          · simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hf,he,writeReg_diff,hr]
      have hVal : directWeightStep.eval t 58 = t 58*coordinateWeight xs[i] := by
        by_cases hf : xs[i].1 = 0
        · simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hf,coordinateWeight]
        · by_cases he : xs[i].1 = xs[i].2.1
          · have hh : xs[i].2.1 ≠ 0 := he ▸ hf
            simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hh,hf,he,coordinateWeight]
          · simp [directWeightStep, Expr.eval, eval_assign, h₀,h₁',h₂,hf,he,coordinateWeight]
      refine ⟨fun r hr hr' => (hFrame _ hr').trans (ht _ hr hr'),
        (hFrame _ (by decide)).trans h93, ?_⟩
      change directWeightStep.eval t 58 = ((xs.take (i+1)).map coordinateWeight).prod
      change t 58 = ((xs.take i).map coordinateWeight).prod at hP
      rw [hVal, hP, List.take_succ_eq_append_getElem hi]
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
    · intro i hi t h93 ht hP hValues
      obtain ⟨hc,hd,ha,hp'⟩ := hRead hi ht h93
      have hb₁ : t 92+t 93 ≤ B := by rw [ht _ (by decide) (by decide),h93]; omega
      have hb₂ : t 91+t 93 ≤ B := by rw [ht _ (by decide) (by decide),h93]; omega
      have hb₃ : siteAxisPrimeAddr.eval t ≤ B := ha.trans_le (hp i hi).1
      have h1 : siteAxisDigit.eval t+1 ≤ B := by
        have h := (hp i hi).1
        rw [hd]
        omega
      have hb₄ : t 83+t 84*t 93+siteAxisDigit.eval t ≤ B := hb₃
      have Hf : ExprBoundedIn B t faceAxisCode :=
        ⟨⟨show 92 ≤ B by omega,show 93 ≤ B by omega,hb₁⟩,hb₁⟩
      have Hs : ExprBoundedIn B t siteAxisDigit :=
        ⟨⟨show 91 ≤ B by omega,show 93 ≤ B by omega,hb₂⟩,hb₂⟩
      have Hp : ExprBoundedIn B t (.regInd siteAxisPrimeAddr) :=
        ⟨⟨⟨show 83 ≤ B by omega,⟨show 84 ≤ B by omega,show 93 ≤ B by omega,
            show t 84*t 93 ≤ B by omega⟩,show t 83+t 84*t 93 ≤ B by omega⟩,Hs,hb₄⟩,hb₃⟩
      have Hm : t 58*t (siteAxisPrimeAddr.eval t) ≤ B := by
        change t 58 = ((xs.take i).map coordinateWeight).prod at hP
        rw [hP,hp']; exact hprod i hi
      exact ⟨Hf,⟨⟨Hf,⟨Hs,show 1 ≤ B by omega,h1⟩⟩,trivial,
        ⟨show 58 ≤ B by omega,show 0 ≤ B by omega⟩⟩,
        ⟨show 58 ≤ B by omega,show 58 ≤ B by omega,Hp,Hm⟩⟩
  let t := writeReg s 58 1
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (by omega)
  have htQ : Q t := fun _ _ hr => writeReg_diff _ _ _ _ hr
  have htP : P 0 t := by simp [P,t]
  have hv := forCnt_eval hstep t htQ htP htS
  have hb := forCnt_bounded hstep t htQ htP htS
  have hh := hv.2.1
  change _ = ((xs.take xs.length).map coordinateWeight).prod at hh
  rw [List.take_length] at hh
  simp only [directFaceWeight, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  exact ⟨⟨hh, hv.1⟩,
    ⟨show 58 ≤ B by omega, show 1 ≤ B by omega⟩, hb⟩

end ExplicitDivision.TheoremOne

