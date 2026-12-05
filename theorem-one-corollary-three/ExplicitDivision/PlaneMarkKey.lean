module

public import Mathlib
public import ExplicitDivision.MarkRankArithmetic
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Compute the plane-line key directly from three literal keys.
Only one word of digits is kept in scratch space at a time. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def planeWordProgram (input : ℕ) : Program :=
  .seq (.assign 7 (.reg input))
    (.seq (.assign 47 (.reg 65)) (.seq storeDigits foldMarkProgram))

theorem planeWordProgram_scanFree (input : ℕ) : ScanFree (planeWordProgram input) :=
  ⟨trivial,trivial,storeDigits_scanFree,foldMarkProgram_scanFree⟩

abbrev PlaneWordKeeps (r : ℕ) : Prop := StoreDigitRun r ∧ r ≠ 68 ∧ r ≠ 69

set_option maxHeartbeats 1000000 in
theorem planeWordProgram_correct_bounded (B : ℕ) (s : Store) (input e : ℕ)
    (hS : StoreValuesLe B s) (hinput : input ≤ B) (hbase : 95 < s 65)
    (hspan : s 65+s 49 ≤ B) (hU : 0 < s 6)
    (h64 : s 64 = s 49) (h66 : s 66 = s 49)
    (h67 : s 67 = (s 6+1)*(s 6+1)) (h70 : s 70 = s 6+2)
    (hseed : s 69 < (s 6+1)^e) (hpower : (s 6+1)^(e+2*s 49) ≤ B) :
    let t := (planeWordProgram input).eval s
    (t 69 = planeWordFold (s 6) (s 49) (s 69) (s input) ∧
      ∀ r, PlaneWordKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s (planeWordProgram input) := by
  let t := writeReg s 7 (s input)
  let u := writeReg t 47 (t 65)
  let v := storeDigits.eval u
  let ds := fixedRadixDigits (s 6) (s input) (s 49)
  have hB : 95 ≤ B := by omega
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (hS _)
  have huS : StoreValuesLe B u := storeValuesLe_writeReg htS _ (htS _)
  have huF (r : ℕ) (hr : r ≠ 7) (h' : r ≠ 47) : u r = s r :=
    (writeReg_diff _ _ _ _ h').trans (writeReg_diff _ _ _ _ hr)
  have hu47 : u 47 = s 65 :=
    (writeReg_same _ _ _).trans (writeReg_diff _ _ _ _ (by decide))
  have hu7 : u 7 = s input :=
    (writeReg_diff _ _ _ _ (by decide)).trans (writeReg_same _ _ _)
  have hu6 : u 6 = s 6 := huF _ (by decide) (by decide)
  have hu49 : u 49 = s 49 := huF _ (by decide) (by decide)
  have hD := storeDigits_correct_bounded B u huS (by rwa [hu6]) (by rw [hu47]; omega)
    (by rwa [hu47,hu49])
  have hvS := program_eval_storeValuesLe u storeDigits (by omega) huS hD.2 storeDigits_scanFree
  have hvF (r : ℕ) (hr : StoreDigitRun r) (ha : r < s 65 ∨ s 65+s 49 ≤ r) :
      v r = s r := (hD.1.2.2 r hr (by rwa [hu47,hu49])).trans (huF r hr.1 hr.2.2.2.2)
  have hlow (r : ℕ) (hr : r ≤ 95) (hk : StoreDigitRun r) : v r = s r :=
    hvF r hk (Or.inl (by omega))
  have hv65 : v 65 = s 65 := hlow _ (by decide) (by decide)
  have hv64 : v 64 = ds.length := (hlow _ (by decide) (by decide)).trans (by simpa [ds] using h64)
  have hv66 : v 66 = ds.length := (hlow _ (by decide) (by decide)).trans (by simpa [ds] using h66)
  have hv67 : v 67 = (s 6+1)*(s 6+1) := (hlow _ (by decide) (by decide)).trans h67
  have hv69 : v 69 = s 69 := hlow _ (by decide) (by decide)
  have hv70 : v 70 = s 6+2 := (hlow _ (by decide) (by decide)).trans h70
  have hdata : NatWords v (v 65) ds := by
    rw [hv65]
    intro i hi
    have h := hD.1.2.1 i (by simpa [ds,hu49] using hi)
    simpa only [hu47,hu6,hu7,hu49,ds] using h
  have hd : ∀ d ∈ ds, d < s 6 := fixedRadixDigits_lt_radix _ _ _ hU
  have hfit (i : ℕ) (hi : i < ds.length) :
      v 67 * foldMarkDigits (v 67) (v 70) (v 69) ((markDigits ds (v 64)).take i)
        + v 70*(ds[i]+1) ≤ B := by
    rw [hv67,hv70,hv69,hv64,markDigits_noFree,← List.map_take]
    have h := doubledMarkWord_lt (s 6) (s 69) e (ds.take (i+1)) hseed
      (fun x hx => hd x (List.mem_of_mem_take hx))
    have hexp : e+2*(ds.take (i+1)).length ≤ e+2*s 49 := by simp [ds]
    have hlim := h.le.trans ((Nat.pow_le_pow_right (by omega) hexp).trans hpower)
    rw [List.take_succ_eq_append_getElem hi,List.map_append,foldMarkDigits_append] at hlim
    exact hlim
  have h := foldMarkProgram_correct_bounded B v ds hvS (by rwa [hv65]) hv66
    (by rw [hv65]; simpa [ds] using hspan) hdata hfit (fun x hx => (Nat.succ_le_of_lt (hd x hx)).trans (hS _))
  simp only [planeWordProgram,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_⟩,⟨show 7 ≤ B by omega,hinput⟩,⟨show 47 ≤ B by omega,show 65 ≤ B by omega⟩,hD.2,h.2⟩
  · have hh := h.1.1
    rw [hv64,markDigits_noFree,hv67,hv70,hv69] at hh
    exact hh
  · intro r hr hout
    exact (h.1.2 r hr.2.1 hr.2.2).trans (hvF r hr.1 hout)

def planeKeyInit : Program :=
  let b := Expr.add (.reg 84) (.const 1)
  .seq (.assign 6 (.reg 84))
    (.seq (.assign 64 (.reg 49)) (.seq (.assign 66 (.reg 49))
      (.seq (.assign 67 (.mul b b))
        (.seq (.assign 70 (.add (.reg 84) (.const 2))) (.assign 69 (.const 0))))))

def planeMarkKeyProgram : Program :=
  .seq planeKeyInit
    (.seq (planeWordProgram 89) (.seq (planeWordProgram 90)
      (.seq (planeWordProgram 91) (.assign 78 (.mul (.const 4) (.reg 69))))))

theorem planeMarkKeyProgram_scanFree : ScanFree planeMarkKeyProgram :=
  ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,planeWordProgram_scanFree _,
    planeWordProgram_scanFree _,planeWordProgram_scanFree _,trivial⟩

abbrev PlaneKeyKeeps (r : ℕ) : Prop :=
  PlaneWordKeeps r ∧ r ≠ 6 ∧ r ≠ 64 ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 70 ∧ r ≠ 78

set_option maxHeartbeats 1400000 in
theorem planeMarkKeyProgram_correct_bounded_radix (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hbase : 95 < s 65) (hspan : s 65+s 49 ≤ B)
    (hu : 2 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B) :
    let t := planeMarkKeyProgram.eval s
    (t 78 = planeLineKey (s 84) (s 49) (s 89,s 90,s 91) ∧
      ∀ r, PlaneKeyKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s planeMarkKeyProgram := by
  let u := s 84
  let g := s 49
  let b := u+1
  let t := planeKeyInit.eval s
  let t₁ := (planeWordProgram 89).eval t
  let t₂ := (planeWordProgram 90).eval t₁
  let t₃ := (planeWordProgram 91).eval t₂
  let key₁ := planeWordFold u g 0 (s 89)
  let key₂ := planeWordFold u g key₁ (s 90)
  let key₃ := planeWordFold u g key₂ (s 91)
  have hB : 95 ≤ B := by omega
  have hraw : b^(6*g) ≤ B := by
    have hp : 4*b^(6*g) ≤ B := hpower
    omega
  have hbb : b*b ≤ B := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 6*g)).trans hraw
  have hmul : b ≤ b*b := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (by omega : 1 ≤ b)
  have hsc : u+2 ≤ b*b := by
    have h := Nat.mul_le_mul_left b (by omega : 2 ≤ b)
    omega
  have hI : ProgramBoundedIn B s planeKeyInit := by
    change (s 84+1)*(s 84+1) ≤ B at hbb
    have hb1 : s 84+1 ≤ B := hmul.trans hbb
    have hb2 : s 84+2 ≤ B := hsc.trans hbb
    bounded_simp [planeKeyInit]
    omega
  have hIS := program_eval_storeValuesLe s planeKeyInit (by omega) hS hI
    (by exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩)
  have htF (r : ℕ) (h6 : r ≠ 6) (h64 : r ≠ 64) (h66 : r ≠ 66)
      (h67 : r ≠ 67) (h69 : r ≠ 69) (h70 : r ≠ 70) : t r = s r := by
    simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,h6,h64,h66,h67,h69,h70]
  have ht6 : t 6 = u := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,u]
  have ht64 : t 64 = g := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,g]
  have ht66 : t 66 = g := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,g]
  have ht67 : t 67 = b*b := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,b,u]
  have ht70 : t 70 = u+2 := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff,u]
  have ht69 : t 69 = 0 := by simp [t,planeKeyInit,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  let Q (z : Store) := ∀ r, PlaneWordKeeps r → (r < s 65 ∨ s 65+g ≤ r) → z r = t r
  have hLow (z : Store) (hz : Q z) (r : ℕ) (hr : r ≤ 95) (hk : PlaneWordKeeps r) : z r = t r :=
    hz r hk (Or.inl (by omega))
  have hlow (r : ℕ) (hk : PlaneKeyKeeps r) : t r = s r :=
    htF r hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.1.2.2 hk.2.2.2.2.2.1
  have h69₁ : key₁ < b^(2*g) := by
    simpa using planeWordFold_bound u g 0 (s 89) 0 (by omega) (by simp)
  have h69₂ : key₂ < b^(4*g) := by
    have h := planeWordFold_bound u g key₁ (s 90) (2*g) (by omega) h69₁
    rwa [show 2*g+2*g = 4*g by omega] at h
  have h69₃ : key₃ < b^(6*g) := by
    have h := planeWordFold_bound u g key₂ (s 91) (4*g) (by omega) h69₂
    rwa [show 4*g+2*g = 6*g by omega] at h
  have hstep (z : Store) (c e a : ℕ) (hz : Q z) (hzS : StoreValuesLe B z)
      (hc : c ≤ 95) (hck : PlaneKeyKeeps c) (hacc : z 69 = a)
      (ha : a < b^e) (he : e+2*g ≤ 6*g) :
      let out := (planeWordProgram c).eval z
      (out 69 = planeWordFold u g a (s c) ∧ Q out ∧ StoreValuesLe B out) ∧
        ProgramBoundedIn B z (planeWordProgram c) := by
    have hz6 : z 6 = u := (hLow z hz _ (by decide) (by decide)).trans ht6
    have hz49 : z 49 = g := (hLow z hz _ (by decide) (by decide)).trans (hlow _ (by decide))
    have hz65 : z 65 = s 65 := (hLow z hz _ (by decide) (by decide)).trans (hlow _ (by decide))
    have hz64 := (hLow z hz 64 (by decide) (by decide)).trans ht64
    have hz66 := (hLow z hz 66 (by decide) (by decide)).trans ht66
    have hz67 := (hLow z hz 67 (by decide) (by decide)).trans ht67
    have hz70 := (hLow z hz 70 (by decide) (by decide)).trans ht70
    have h := planeWordProgram_correct_bounded B z c e hzS (by omega)
      (by rwa [hz65]) (by rwa [hz65,hz49]) (by rw [hz6]; omega)
      (hz64.trans hz49.symm) (hz66.trans hz49.symm) (by rwa [hz6,hz67])
      (by rwa [hz6,hz70]) (by rwa [hacc,hz6])
      (by rw [hz6,hz49]; exact (Nat.pow_le_pow_right (by omega) he).trans hraw)
    have hcode : z c = s c := (hLow z hz _ hc hck.1).trans (hlow _ hck)
    have hinv := program_eval_storeValuesLe _ _ (by omega) hzS h.2 (planeWordProgram_scanFree _)
    have h' := h.1.1
    rw [hz6,hz49,hacc,hcode] at h'
    exact ⟨⟨h',fun r hr hzone => (h.1.2 r hr (by rwa [hz65,hz49])).trans (hz r hr hzone),hinv⟩,h.2⟩
  have hx := hstep t 89 0 0 (fun _ _ _ => rfl) hIS (by decide) (by decide) ht69 (by simp) (by omega)
  have hy := hstep t₁ 90 (2*g) key₁ hx.1.2.1 hx.1.2.2 (by decide) (by decide) hx.1.1 h69₁ (by omega)
  have hz := hstep t₂ 91 (4*g) key₂ hy.1.2.1 hy.1.2.2 (by decide) (by decide) hy.1.1 h69₂ (by omega)
  have hval : t₃ 69 = key₃ := hz.1.1
  simp only [planeMarkKeyProgram,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_⟩,hI,hx.2,hy.2,hz.2,
    ⟨show 78 ≤ B by omega,show 4 ≤ B by omega,show 69 ≤ B by omega,?_⟩⟩
  · change writeReg t₃ 78 (4*t₃ 69) 78 = _
    rw [writeReg_same,hval,planeLineKey_fold]
  · intro r hr hout
    exact (writeReg_diff _ _ _ _ hr.2.2.2.2.2.2).trans ((hz.1.2.1 r hr.1 hout).trans (hlow r hr))
  · change 4*t₃ 69 ≤ B
    rw [hval]
    exact (Nat.mul_le_mul_left _ h69₃.le).trans hpower

theorem planeMarkKeyProgram_correct_bounded (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hbase : 95 < s 65) (hspan : s 65+s 49 ≤ B)
    (hu : 3 ≤ s 84) (hg : 1 ≤ s 49) (hpower : 4*(s 84+1)^(6*s 49) ≤ B) :
    let t := planeMarkKeyProgram.eval s
    (t 78 = planeLineKey (s 84) (s 49) (s 89,s 90,s 91) ∧
      ∀ r, PlaneKeyKeeps r → (r < s 65 ∨ s 65+s 49 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s planeMarkKeyProgram :=
  planeMarkKeyProgram_correct_bounded_radix B s hS hbase hspan (by omega) hg hpower

end ExplicitDivision.TheoremOne
