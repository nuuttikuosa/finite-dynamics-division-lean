module

public import Mathlib
public import ExplicitDivision.CopySiteSpec
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Address the two endpoint labels in the original prime palette. This
stage reads the packed slot and touches only register scratch. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Compiler

def copySlotCell (j : ℕ) : Expr :=
  .regInd (.add (.add (.reg 53) (.mul (.const 3) (.reg 57))) (.const j))

def copyAxisExpr : Expr :=
  .add (.mul (.const 2) (.reg 57)) (.sub (.const 1) (.eq (copySlotCell 1) (copySlotCell 2)))

def copyPrimeExpr (d : Expr) : Expr :=
  .regInd (.add (.add (.reg 83) (.mul (.reg 84) (.reg 64))) d)

def readCopyPrimes : Program :=
  .seq (.assign 64 copyAxisExpr)
    (.seq (.assign 58 (copyPrimeExpr (copySlotCell 2)))
      (.assign 59 (copyPrimeExpr (.sub (copySlotCell 2) (.const 1)))))

theorem readCopyPrimes_scanFree : ScanFree readCopyPrimes := ⟨trivial,trivial,trivial⟩

abbrev ReadCopyPrimesKeeps (r : ℕ) : Prop := r ≠ 64 ∧ r ≠ 58 ∧ r ≠ 59

def AxisPaletteAt (s : Store) (u g : ℕ) : Prop :=
  ∀ j : Fin (Dimension g), NatWords s (s 83+s 84*j.val) (axisPrimeBlock u g j)

theorem AxisPaletteAt.read {s : Store} {u g : ℕ} (h : AxisPaletteAt s u g)
    (j : Axis g) (d : Fin (arity u j)) :
    s (s 83+s 84*(axisNumber g j).val+d.val) = primeAt (primeTable u g) j d := by
  have H := h (axisNumber g j)
  have he : axisPrimeBlock u g (axisNumber g j) =
      (List.finRange (arity u j)).map (primeAt (primeTable u g) j) := by
    exact congrArg (fun a : Axis g => (List.finRange (arity u a)).map (primeAt (primeTable u g) a))
      ((axisNumber g).symm_apply_apply j)
  rw [he] at H
  have hd : d.val < ((List.finRange (arity u j)).map (primeAt (primeTable u g) j)).length := by simp
  have H' := H d.val hd
  rw [List.getElem_map,List.getElem_finRange] at H'
  exact H'.trans (congrArg (primeAt (primeTable u g) j) (Fin.ext rfl))

set_option maxHeartbeats 1300000 in
theorem readCopyPrimes_correct_bounded (B : ℕ) (s : Store) {u g : ℕ} (v : Node u g)
    (hS : StoreValuesLe B s) (hBase : 95 < s 53) (hRoom : s 53+3*(s 57+1) ≤ B)
    (hPal : 95 < s 83) (hPalRoom : s 83+6*g*u+3 ≤ B)
    (hU : s 84 = u) (hp : AxisPaletteAt s u g)
    (hData : SlotData s (s 53) (packedSitePairs v)) (hIdx : s 57 < (places g).length)
    (d : Place g) (hPlace : (places g)[s 57] = d) :
    let j : Axis g := some (d, !(decide ((v.2 d).1 = (v.2 d).2)))
    let z := (v.2 d).2.val
    let x := primeAt (primeTable u g) j ⟨z, (v.2 d).2.isLt⟩
    let y := primeAt (primeTable u g) j ⟨z-1, (Nat.sub_le ..).trans_lt (v.2 d).2.isLt⟩
    let t := readCopyPrimes.eval s
    (t 64 = (axisNumber g j).val ∧ t 58 = x ∧ t 59 = y ∧
      ∀ r, ReadCopyPrimesKeeps r → t r = s r) ∧ ProgramBoundedIn B s readCopyPrimes := by
  intro j z x y
  let k := (axisNumber g j).val
  let t := writeReg s 64 k
  let w := writeReg t 58 x
  let out := writeReg w 59 y
  have hB : 95 ≤ B := by omega
  have hxD : s 57 < (packedSitePairs v).length := by simpa [packedSitePairs] using hIdx
  have hRead := hData (s 57) hxD
  have hLow : (copySlotCell 1).eval s = (v.2 d).1.val := by
    simpa [copySlotCell,Expr.eval,packedSitePairs,hPlace] using congrArg (Prod.fst ∘ Prod.snd) hRead
  have hHigh : (copySlotCell 2).eval s = z := by
    simpa [copySlotCell,Expr.eval,packedSitePairs,z,hPlace] using congrArg (Prod.snd ∘ Prod.snd) hRead
  have hk : k = 2*s 57+(!(decide ((v.2 d).1 = (v.2 d).2))).toNat :=
    by simpa only [hPlace,j,k] using (packedCopyAxis_number (s 57) hIdx
      (!(decide ((v.2 d).1 = (v.2 d).2))))
  have hk' : (copyAxisExpr.eval s) = k := by
    rw [hk]
    simp only [copyAxisExpr,Expr.eval]
    change 2*s 57+(1-(if (copySlotCell 1).eval s = (copySlotCell 2).eval s then 1 else 0)) = _
    rw [hLow,hHigh]
    by_cases h : (v.2 d).1 = (v.2 d).2
    · simp [z,h]
    · have h' : (v.2 d).1.val ≠ z := fun e => h (Fin.ext e)
      simp [h,h']
  have htF (r : ℕ) (hn : r ≠ 64) : t r = s r := writeReg_diff _ _ _ _ hn
  have hwF (r : ℕ) (h58 : r ≠ 58) (h64 : r ≠ 64) : w r = s r :=
    (writeReg_diff _ _ _ _ h58).trans (htF _ h64)
  have hBit : (!(decide ((v.2 d).1 = (v.2 d).2))).toNat ≤ 1 := by
    cases (decide ((v.2 d).1 = (v.2 d).2)) <;> decide
  have hidx : k < 6*g := by
    have H := hIdx
    rw [places_length] at H
    rw [hk]
    omega
  have hUPos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) (v.2 d).2.isLt
  have hPalAt : s 83+u*k+z ≤ B := by
    have hProd := Nat.mul_le_mul_left u (show k+1 ≤ 6*g from hidx)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm u (6*g)] at hProd
    have hz : z < u := (v.2 d).2.isLt
    omega
  have hCell (q : Store) (hf : ∀ r, r = 53 ∨ r = 57 ∨ 95 < r → q r = s r)
      (j : ℕ) (hj : j ≤ 2) :
      (copySlotCell j).eval q = (copySlotCell j).eval s ∧ ExprBoundedIn B q (copySlotCell j) := by
    have H53 := hf 53 (by simp)
    have H57 := hf 57 (by simp)
    refine ⟨?_,?_⟩
    · simp only [copySlotCell,Expr.eval,H53,H57]
      exact hf _ (Or.inr (Or.inr (by omega)))
    · change ((53 ≤ B ∧ (3 ≤ B ∧ 57 ≤ B ∧ 3*q 57 ≤ B) ∧ q 53+3*q 57 ≤ B) ∧
        j ≤ B ∧ q 53+3*q 57+j ≤ B) ∧ q 53+3*q 57+j ≤ B
      rw [H53,H57]
      omega
  have h1 := (hCell s (fun _ _ => rfl) 1 (by decide)).2
  have h2 := (hCell s (fun _ _ => rfl) 2 (by decide)).2
  have hA : ExprBoundedIn B s copyAxisExpr := by
    have hK : copyAxisExpr.eval s ≤ B := by
      rw [hk',hk]
      omega
    exact ⟨⟨show 2 ≤ B by omega,show 57 ≤ B by omega,show 2*s 57 ≤ B by omega⟩,
      ⟨show 1 ≤ B by omega,⟨h1,h2⟩,show 1 ≤ B by omega⟩,hK⟩
  have hT := hCell t (fun r hr => htF r (by rcases hr with h|h|h <;> omega)) 2 (by decide)
  have hW := hCell w (fun r hr => hwF r (by rcases hr with h|h|h <;> omega)
    (by rcases hr with h|h|h <;> omega)) 2 (by decide)
  have ht64 : t 64 = k := writeReg_same _ _ _
  have hw64 : w 64 = k := (writeReg_diff _ _ _ _ (by decide)).trans ht64
  have hLoad (q : Store) (hd : Expr) (b : Fin (arity u j))
      (hsV : hd.eval q = b.val) (hb : ExprBoundedIn B q hd) (hval : b.val ≤ z)
      (h64 : q 64 = k)
      (hf : ∀ r, r = 83 ∨ r = 84 ∨ 95 < r → q r = s r) :
      (copyPrimeExpr hd).eval q = primeAt (primeTable u g) j b ∧
        ExprBoundedIn B q (copyPrimeExpr hd) := by
    have h83 := hf 83 (by simp)
    have h84 := hf 84 (by simp)
    have H : q 83+q 84*q 64+hd.eval q ≤ B := by rw [h83,h84,hU,h64,hsV]; omega
    refine ⟨?_,⟨⟨⟨show 83 ≤ B by omega,⟨show 84 ≤ B by omega,show 64 ≤ B by omega,
      show q 84*q 64 ≤ B by omega⟩,show q 83+q 84*q 64 ≤ B by omega⟩,hb,H⟩,H⟩⟩
    simp only [copyPrimeExpr,Expr.eval,h83,h84,h64,hsV]
    exact (hf _ (Or.inr (Or.inr (by omega)))).trans (hp.read j b)
  have hX := hLoad t (copySlotCell 2) ⟨z,(v.2 d).2.isLt⟩
    (hT.1.trans hHigh) hT.2 (show z ≤ z from le_rfl) ht64
    (fun r hr => htF r (by rcases hr with h|h|h <;> omega))
  have hWX : (copySlotCell 2).eval w = z := hW.1.trans hHigh
  have hzB : z ≤ B := by omega
  have hY := hLoad w (.sub (copySlotCell 2) (.const 1))
    ⟨z-1,(Nat.sub_le ..).trans_lt (v.2 d).2.isLt⟩
    (by simp [Expr.eval,hWX]) ⟨hW.2,show 1 ≤ B by omega,by rw [hWX]; exact hzB⟩
    (Nat.sub_le ..) hw64
    (fun r hr => hwF r (by rcases hr with h|h|h <;> omega) (by rcases hr with h|h|h <;> omega))
  have e0 : (Program.assign 64 copyAxisExpr).eval s = t := by rw [eval_assign,hk']
  have e1 : (Program.assign 58 (copyPrimeExpr (copySlotCell 2))).eval t = w := by rw [eval_assign,hX.1]
  have e2 : (Program.assign 59 (copyPrimeExpr (.sub (copySlotCell 2) (.const 1)))).eval w = out := by
    rw [eval_assign,hY.1]
  simp only [readCopyPrimes,eval_seq,programBoundedIn_seq_iff,e0,e1,e2]
  exact ⟨⟨(writeReg_diff _ _ _ _ (by decide)).trans hw64,
    (writeReg_diff _ _ _ _ (by decide)).trans (writeReg_same _ _ _),writeReg_same _ _ _,
    fun r hr => (writeReg_diff _ _ _ _ hr.2.2).trans (hwF r hr.2.1 hr.1)⟩,
    ⟨show 64 ≤ B by omega,hA⟩,⟨show 58 ≤ B by omega,hX.2⟩,⟨show 59 ≤ B by omega,hY.2⟩⟩

end ExplicitDivision.TheoremOne
