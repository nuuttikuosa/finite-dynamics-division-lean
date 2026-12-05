module

public import Mathlib
public import ExplicitDivision.CanonicalDecode
public import ExplicitDivision.PaletteProduct

/-! Decode a mixed-radix face or site rank, then reverse the digits so
their memory order is exactly the compiler's axis order. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def storeMixedDigits : Program := .seq storeDigit (.seq (.assign 6 (.reg 55)) storeDigits)

theorem storeMixedDigits_scanFree : ScanFree storeMixedDigits :=
  ⟨storeDigit_scanFree,trivial,storeDigits_scanFree⟩

theorem storeMixedDigits_correct_bounded (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hbase : 95 < s 47) (hspan : s 47+s 49+1 ≤ B)
    (hp : 0 < s 6) (hb : 0 < s 55) :
    let t := storeMixedDigits.eval s
    (NatWords t (s 47) (s 7%s 6 :: fixedRadixDigits (s 55) (s 7/s 6) (s 49)) ∧
      ∀ r, StoreDigitRun r → r ≠ 6 → (r < s 47 ∨ s 47+s 49+1 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s storeMixedDigits := by
  let t := storeDigit.eval s
  let u := writeReg t 6 (t 55)
  let v := storeDigits.eval u
  obtain ⟨⟨ht47,htMem,ht7,htF⟩,htB⟩ := storeDigit_correct_bounded B s hS hp (by omega) (by omega)
  have htS : StoreValuesLe B t :=
    program_eval_storeValuesLe _ _ (by omega) hS htB storeDigit_scanFree
  have huS : StoreValuesLe B u := storeValuesLe_writeReg htS _ (htS 55)
  have hu6 : u 6 = s 55 :=
    (writeReg_same _ _ _).trans (htF 55 (by decide) (by omega))
  have hu47 : u 47 = s 47+1 := (writeReg_diff _ _ _ _ (by decide)).trans ht47
  have hu49 : u 49 = s 49 := (writeReg_diff _ _ _ _ (by decide)).trans (htF _ (by decide) (by omega))
  have hu7 : u 7 = s 7/s 6 := (writeReg_diff _ _ _ _ (by decide)).trans ht7
  obtain ⟨⟨hv47,hvData,hvF⟩,hvB⟩ := storeDigits_correct_bounded B u huS (by omega)
    (by omega) (by omega)
  simp only [storeMixedDigits,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_⟩,htB,⟨show 6 ≤ B by omega,show 55 ≤ B by omega⟩,hvB⟩
  · intro j hj
    change storeDigits.eval u (s 47+j) = _
    cases j with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [hvF (s 47) (by unfold StoreDigitRun; omega) (Or.inl (by omega))]
      exact (writeReg_diff _ _ _ _ (by omega : s 47 ≠ 6)).trans htMem
    | succ i =>
      have hi : i < u 49 := by simp only [List.length_cons,fixedRadixDigits_length] at hj; omega
      have he : s 47+(i+1) = u 47+i := by omega
      rw [he,hvData i hi]
      simp only [List.getElem_cons_succ,hu6,hu7,hu49]
  · intro r hr hr' ha
    have hreg : r ≠ s 47 := by omega
    have hcut : r < u 47 ∨ u 47+u 49 ≤ r := by omega
    exact (hvF r hr hcut).trans ((writeReg_diff _ _ _ _ hr').trans (htF r hr hreg))

def reverseSource : Expr :=
  .regInd (.add (.reg 66) (.sub (.sub (.reg 67) (.const 1)) (.reg 68)))

def reverseStep : Program := .assignInd (.add (.reg 65) (.reg 68)) reverseSource

def reverseArena : Program := forCnt 68 67 reverseStep

theorem reverseArena_scanFree : ScanFree reverseArena := ScanFree_forCnt trivial

theorem reverseArena_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hS : StoreValuesLe B s) (hs : 95 < s 66) (hd : 95 < s 65)
    (hsep : s 66+xs.length ≤ s 65 ∨ s 65+xs.length ≤ s 66)
    (hn : s 67 = xs.length) (hcap : max (s 65) (s 66)+xs.length ≤ B)
    (hdata : NatWords s (s 66) xs) :
    let t := reverseArena.eval s
    (NatWords t (s 65) xs.reverse ∧
      ∀ r, r ≠ 68 → (r < s 65 ∨ s 65+xs.length ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s reverseArena := by
  let n := xs.length
  let a := s 65
  let b := s 66
  let Q (t : Store) : Prop := ∀ r, r ≠ 68 → (r < a ∨ a+n ≤ r) → t r = s r
  let P (k : ℕ) (t : Store) : Prop := NatWords t a (xs.reverse.take k)
  have hB : 95 ≤ B := by omega
  have hcap' : a+n ≤ B ∧ b+n ≤ B :=
    ⟨(Nat.add_le_add_right (le_max_left _ _) _).trans hcap,
      (Nat.add_le_add_right (le_max_right _ _) _).trans hcap⟩
  have h65 {t : Store} (ht : Q t) : t 65 = a := ht _ (by decide) (Or.inl (by omega))
  have h66 {t : Store} (ht : Q t) : t 66 = b := ht _ (by decide) (Or.inl (by omega))
  have h67 {t : Store} (ht : Q t) : t 67 = n := (ht _ (by decide) (Or.inl (by omega))).trans hn
  have hloop : CntStep 68 67 reverseStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,trivial,?_,?_,fun _ => h67,?_,?_⟩
    · intro t j ht r hr hfr
      rw [writeReg_diff _ _ _ _ hr,ht _ hr hfr]
    · intro k t j hp
      exact hp.frame (fun r hr => writeReg_diff _ _ _ _ (by omega))
    · intro i hi t h68 ht hp _
      let j := n-1-i
      have hj : j < n := by omega
      have hfr : b+j < a ∨ a+n ≤ b+j := by rcases hsep with h|h <;> omega
      have hval : reverseSource.eval t = xs[j]'hj := by
        simp only [reverseSource,Expr.eval,h66 ht,h67 ht,h68,j]
        rw [ht _ (by omega) hfr]
        exact hdata j hj
      have hi' : i < xs.reverse.length := by simpa using hi
      have hrev : xs.reverse[i] = xs[j]'hj := by
        rw [List.getElem_reverse]
      let u := writeReg t (a+i) xs[j]
      have he : reverseStep.eval t = u := by simp [reverseStep,eval_assignInd,Expr.eval,h65 ht,h68,hval,u]
      rw [he]
      refine ⟨fun r hr ha => (writeReg_diff _ _ _ _ (by omega)).trans (ht r hr ha),
        (writeReg_diff _ _ _ _ (by omega)).trans h68,?_⟩
      change NatWords u a (xs.reverse.take (i+1))
      rw [List.take_succ_eq_append_getElem hi',hrev]
      apply NatWords.append
      · exact hp.frame (fun k hk => writeReg_diff _ _ _ _ (by simp only [List.length_take] at hk; omega))
      · have hk : (xs.reverse.take i).length = i := by simp; omega
        rw [hk]
        intro k hk'
        have he : k = 0 := by simpa using hk'
        subst k
        simp [u]
    · intro i hi t h68 ht _ hV
      have hU : t 67-1-t 68 < n := by rw [h67 ht,h68]; omega
      have hsrc : t 66+(t 67-1-t 68) ≤ B := by rw [h66 ht]; omega
      have hdst : t 65+t 68 ≤ B := by rw [h65 ht,h68]; omega
      have hb₁ : ExprBoundedIn B t reverseSource :=
        ⟨⟨show 66 ≤ B by omega,⟨⟨show 67 ≤ B by omega,show 1 ≤ B by omega,hV 67⟩,
          show 68 ≤ B by omega,(Nat.sub_le _ _).trans (hV 67)⟩,hsrc⟩,hsrc⟩
      exact ⟨⟨show 65 ≤ B by omega,show 68 ≤ B by omega,hdst⟩,hb₁,hdst⟩
  have hQ : Q s := fun _ _ _ => rfl
  have hP : P 0 s := by simp [P,NatWords]
  obtain ⟨hQ',hP',_,_⟩ := forCnt_eval hloop s hQ hP hS
  have hb' := forCnt_bounded hloop s hQ hP hS
  have he : xs.reverse.take n = xs.reverse := by simp [n]
  change NatWords (reverseArena.eval s) a (xs.reverse.take n) at hP'
  rw [he] at hP'
  exact ⟨⟨hP',hQ'⟩,hb'⟩

def decodeCatalogRow : Program :=
  .seq (.assign 66 (.reg 47))
    (.seq (.assign 67 (.add (.reg 49) (.const 1))) (.seq storeMixedDigits reverseArena))

theorem decodeCatalogRow_scanFree : ScanFree decodeCatalogRow :=
  ⟨trivial,trivial,storeMixedDigits_scanFree,reverseArena_scanFree⟩

theorem decodeCatalogRow_correct_bounded (B : ℕ) (s : Store)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 47) (hdst : 95 < s 65)
    (hsep : s 47+s 49+1 ≤ s 65 ∨ s 65+s 49+1 ≤ s 47)
    (hcap : max (s 47) (s 65)+s 49+1 ≤ B)
    (hp : 0 < s 6) (hb : 0 < s 55) :
    let t := decodeCatalogRow.eval s
    (NatWords t (s 65) (decodeOrdinal (s 55) (s 6) (s 49) (s 7)) ∧
      ∀ r, StoreDigitRun r → r ≠ 6 → r ≠ 66 → r ≠ 67 → r ≠ 68 →
        (r < s 47 ∨ s 47+s 49+1 ≤ r) → (r < s 65 ∨ s 65+s 49+1 ≤ r) →
        t r = s r) ∧ ProgramBoundedIn B s decodeCatalogRow := by
  have hB : 95 ≤ B := by omega
  let t := writeReg s 66 (s 47)
  let u := writeReg t 67 (t 49+1)
  let v := storeMixedDigits.eval u
  let xs := s 7 % s 6 :: fixedRadixDigits (s 55) (s 7 / s 6) (s 49)
  have hsrc : s 47+s 49+1 ≤ B :=
    (Nat.add_le_add_right (Nat.add_le_add_right (le_max_left _ _) _) _).trans hcap
  have hN : t 49+1 ≤ B := by
    rw [show t 49 = s 49 from writeReg_diff _ _ _ _ (by decide)]
    omega
  have huS : StoreValuesLe B u :=
    storeValuesLe_writeReg (storeValuesLe_writeReg hS _ (hS 47)) _ hN
  have huF (r : ℕ) (h1 : r ≠ 66) (h2 : r ≠ 67) : u r = s r :=
    (writeReg_diff _ _ _ _ h2).trans (writeReg_diff _ _ _ _ h1)
  have hu47 : u 47 = s 47 := huF _ (by decide) (by decide)
  have hu49 : u 49 = s 49 := huF _ (by decide) (by decide)
  have hu6 : u 6 = s 6 := huF _ (by decide) (by decide)
  have hu55 : u 55 = s 55 := huF _ (by decide) (by decide)
  have hu7 : u 7 = s 7 := huF _ (by decide) (by decide)
  have hM := storeMixedDigits_correct_bounded B u huS (by rwa [hu47])
    (by rwa [hu47,hu49]) (by rwa [hu6]) (by rwa [hu55])
  have hvF (r : ℕ) (hr : StoreDigitRun r) (hr' : r ≠ 6)
      (ha : r < s 47 ∨ s 47+s 49+1 ≤ r) : v r = u r :=
    hM.1.2 r hr hr' (by rwa [hu47,hu49])
  have hv65 : v 65 = s 65 :=
    (hvF _ (by decide) (by decide) (Or.inl (by omega))).trans (huF _ (by decide) (by decide))
  have hv66 : v 66 = s 47 :=
    (hvF _ (by decide) (by decide) (Or.inl (by omega))).trans
      ((writeReg_diff _ _ _ _ (by decide)).trans (writeReg_same _ _ _))
  have hv67 : v 67 = xs.length :=
    (hvF _ (by decide) (by decide) (Or.inl (by omega))).trans (by simp [u,t,xs,writeReg_diff])
  have hlen : xs.length = s 49+1 := by simp [xs]
  have hvData : NatWords v (v 66) xs := by
    rw [hv66]
    have h := hM.1.1
    change NatWords v (u 47) (u 7 % u 6 :: fixedRadixDigits (u 55) (u 7/u 6) (u 49)) at h
    rwa [hu47,hu7,hu6,hu55,hu49] at h
  have hvS := program_eval_storeValuesLe u storeMixedDigits (by omega) huS hM.2 storeMixedDigits_scanFree
  have hR := reverseArena_correct_bounded B v xs hvS (by rwa [hv66]) (by rwa [hv65])
    (by rw [hv65,hv66,hlen]; simpa only [Nat.add_assoc] using hsep) hv67
    (by rw [hv65,hv66,hlen,max_comm]; simpa only [Nat.add_assoc] using hcap) hvData
  simp only [decodeCatalogRow,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s _ ∧ ProgramBoundedIn B t _ ∧
    ProgramBoundedIn B u storeMixedDigits ∧ ProgramBoundedIn B v reverseArena
  refine ⟨⟨?_,?_⟩,⟨show 66 ≤ B by omega,show 47 ≤ B by omega⟩,
    ⟨show 67 ≤ B by omega,show 49 ≤ B by omega,show 1 ≤ B by omega,?_⟩,hM.2,hR.2⟩
  · have h := hR.1.1
    rw [hv65] at h
    simpa [xs,decodeOrdinal] using h
  · intro r hr hr' h66 h67 h68 hcut hdst
    have hh := hR.1.2 r h68 (by rw [hv65,hlen]; simpa only [Nat.add_assoc] using hdst)
    exact hh.trans ((hvF r hr hr' hcut).trans (huF r h66 h67))
  · exact hN

end ExplicitDivision.TheoremOne
