module

public import Mathlib
public import ExplicitDivision.PackSitePairs
public import ExplicitDivision.CatalogDigits
public import NPComplete.RAMToTM.Generic.Api.BoundedSimp

/-! Compute the flag in the record whose remaining words already contain
the canonical site coordinates. The temporary arena is reused for every site. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33

def loadActiveInput : Program :=
  .seq (.assign 53 (.reg 66)) (.seq (.assign 54 (.reg 69))
    (.assign 55 (.regInd (.add (.reg 65) (.mul (.const 2) (.reg 69))))))

def saveActiveFlag : Program :=
  .assignInd (.sub (.reg 65) (.const 1)) (.eq (.reg 87) (.const 1))

def writeActiveSite : Program :=
  .seq packSitePairs (.seq loadActiveInput (.seq checkActiveSite saveActiveFlag))

theorem writeActiveSite_scanFree : ScanFree writeActiveSite :=
  ⟨packSitePairs_scanFree,⟨trivial,trivial,trivial⟩,checkActiveSite_scanFree,trivial⟩

theorem WriteActiveSite_private_pairValues {u g : ℕ} (v : Node u g) :
    ∀ x ∈ packedSitePairs v, x.2.1 < u := by
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact (v.2 d).1.isLt

theorem bitsOfSite_horner {n : ℕ} (v : Node (alphabetSize n) (digitCount n))
    (i : ℕ) (hi : i < (packedSitePairs v).length) :
    (packedSitePairs v)[i].2.1 + alphabetSize n *
      encodeDigits (alphabetSize n) (literalDigits v.1.val ((packedSitePairs v).drop (i+1))) ≤ scale n^4 := by
  let u := alphabetSize n
  let g := digitCount n
  let xs := packedSitePairs v
  let ds := literalDigits v.1.val (xs.drop (i+1))
  have hu : 3 ≤ u := (alphabetSize_spec n).1
  have hd : ∀ x ∈ ds, x < u := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact WriteActiveSite_private_pairValues v _ (List.mem_of_mem_drop (List.mem_of_mem_filter hp))
  have hlen : ds.length ≤ 3*g := by
    have h := List.length_filter_le (fun p : CopySlot => p.1 == v.1.val) (xs.drop (i+1))
    have hxs : xs.length = 3*g := packedSitePairs_length v
    unfold ds literalDigits
    rw [List.length_map]
    exact h.trans (by rw [List.length_drop,hxs]; exact Nat.sub_le _ _)
  have hlt : encodeDigits u ds < u^(3*g) :=
    (encodeDigits_lt u (by omega) ds hd).trans_le (Nat.pow_le_pow_right (by omega) hlen)
  have hx : xs[i].2.1 < u := WriteActiveSite_private_pairValues v _ (List.getElem_mem hi)
  have hp : u*(encodeDigits u ds+1) ≤ u*u^(3*g) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
  have he : u*u^(3*g) ≤ scale n^4 := by
    rw [← pow_succ']
    have hg := digitCount_le_alphabetSize n
    calc
      _ ≤ u^(u*4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (u^u)^4 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (alphabet_pow_self_le n) _
  change xs[i].2.1+u*encodeDigits u ds ≤ _
  rw [Nat.mul_succ] at hp
  omega

abbrev ActiveRecordKeeps (r : ℕ) : Prop :=
  PackPairsKeeps r ∧ r ≠ 53 ∧ r ≠ 54 ∧ r ≠ 55 ∧ r ≠ 56 ∧ r ≠ 85 ∧ r ≠ 87

set_option maxHeartbeats 1300000 in
theorem writeActiveSite_polyradix (B n radix g : ℕ) (s : Store)
    (v : Node radix g) (flag : Bool)
    (hS : StoreValuesLe B s) (hsrc : 96 < s 65) (hdst : 95 < s 66)
    (hg : s 6 = g) (hn : s 69 = 3*g)
    (hnV : s 2 = n) (hu : s 84 = radix)
    (hmem : NatWords s (s 65) (siteCode v))
    (hsep : s 65+6*g+1 ≤ s 66 ∨ s 66+9*g < s 65)
    (hcap : max (s 65+6*g+1) (s 66+9*g) ≤ B)
    (hpos : 0 < g) (hkeys : 2*n ≤ B) (halphabet : radix ≤ B)
    (hflag : flag = true ↔ (∀ x ∈ packedSitePairs v, pairAdmissible v.1.val x) ∧
      encodeDigits radix (literalDigits v.1.val (packedSitePairs v)) < 2*n)
    (hhorner : ∀ i (hi : i < (packedSitePairs v).length),
      (packedSitePairs v)[i].2.1 + radix *
        encodeDigits radix (literalDigits v.1.val ((packedSitePairs v).drop (i+1))) ≤ B) :
    let t := writeActiveSite.eval s
    (NatWords t (s 65-1) ((flag).toNat::siteCode v) ∧
      ∀ r, ActiveRecordKeeps r → r ≠ s 65-1 →
        (r < s 66 ∨ s 66+9*g ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s writeActiveSite := by
  let a := s 65
  let b := s 66
  let x := packSitePairs.eval s
  let y := loadActiveInput.eval x
  let z := checkActiveSite.eval y
  have hg' : 0 < g := hpos
  have hcap' : a+6*g+1 ≤ B ∧ b+9*g ≤ B :=
    ⟨(le_max_left _ _).trans hcap,(le_max_right _ _).trans hcap⟩
  have hB : 95 ≤ B := by omega
  have hp := packSitePairs_correct_bounded B s v hS (by omega) hdst hg' hg hn hmem
    (by rcases hsep with h|h <;> omega) hcap
  have hxS := program_eval_storeValuesLe s packSitePairs (by omega) hS hp.2 packSitePairs_scanFree
  have hx (r : ℕ) (hr : PackPairsKeeps r) (ho : r < b ∨ b+9*g ≤ r) : x r = s r :=
    hp.1.2 r hr ho
  have hlo (r : ℕ) (hr : r ≤ 95) (hk : PackPairsKeeps r) : x r = s r := hx r hk (Or.inl (by omega))
  have hx65 : x 65 = a := hlo _ (by decide) (by decide)
  have hx66 : x 66 = b := hlo _ (by decide) (by decide)
  have hx69 : x 69 = 3*g := (hlo _ (by decide) (by decide)).trans hn
  have hxCoords (j : ℕ) (hj : j ≤ 6*g) : x (a+j) = s (a+j) := by
    apply hx _ (by unfold PackPairsKeeps; omega)
    rcases hsep with h|h <;> dsimp [a,b] at * <;> omega
  have hxPlane : x (a+6*g) = v.1.val := (hxCoords _ le_rfl).trans
    ((hmem _ (by rw [siteCode_length]; omega)).trans (siteCode_plane v))
  have hyB : ProgramBoundedIn B x loadActiveInput := by
    bounded_simp [loadActiveInput]
    all_goals try rw [hx65,hx69]
    all_goals omega
  have hyS := program_eval_storeValuesLe x loadActiveInput (by omega)
    hxS hyB ⟨trivial,trivial,trivial⟩
  have hyF (r : ℕ) (h1 : r ≠ 53) (h2 : r ≠ 54) (h3 : r ≠ 55) : y r = x r := by
    simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,h1,h2,h3]
  have hy53 : y 53 = b := by simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx66]
  have hy54 : y 54 = 3*g := by simp [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,hx69]
  have hy55 : y 55 = v.1.val := by
    simp only [y,loadActiveInput,eval_seq,eval_assign,Expr.eval,writeReg_diff,writeReg_same]
    have h₁ : writeReg x 53 (x 66) 65 = x 65 := by simp [writeReg_diff]
    simp [writeReg_diff,hx65,hx69]
    have he : a+2*(3*g) = a+6*g := by omega
    rw [he]
    rw [writeReg_diff _ _ _ _ (by omega : a+6*g ≠ 54),
      writeReg_diff _ _ _ _ (by omega : a+6*g ≠ 53)]
    exact hxPlane
  have hpairs : SlotData y (y 53) (packedSitePairs v) := by
    rw [hy53]
    intro i hi
    have hD := hp.1.1 i hi
    change NatWords x (b+3*i) (KeyTriple.words (packedSitePairs v)[i]) at hD
    have haddr (j : ℕ) : y (b+3*i+j) = x (b+3*i+j) :=
      hyF _ (by omega) (by omega) (by omega)
    have h₀ := hD 0 (by simp [KeyTriple.words])
    have h₁ := hD 1 (by simp [KeyTriple.words])
    have h₂ := hD 2 (by simp [KeyTriple.words])
    rw [← Nat.add_zero (b+3*i),haddr 0,haddr 1,haddr 2]
    simp only [Nat.add_zero,KeyTriple.words,List.getElem_cons_zero,List.getElem_cons_succ] at h₀ h₁ h₂
    simp only [Nat.add_zero,h₀,h₁,h₂]
  have hy2 : y 2 = n := (hyF _ (by decide) (by decide) (by decide)).trans
    ((hlo _ (by decide) (by decide)).trans hnV)
  have hy84 : y 84 = radix := (hyF _ (by decide) (by decide) (by decide)).trans
    ((hlo _ (by decide) (by decide)).trans hu)
  have hA := checkActiveSite_correct_bounded B y (packedSitePairs v) hyS (by rwa [hy53])
    (by rw [hy54,packedSitePairs_length]) (by rw [hy53,packedSitePairs_length]; omega)
    hpairs (by rwa [hy2])
    (fun p hp => (Nat.succ_le_of_lt (WriteActiveSite_private_pairValues _ _ hp)).trans halphabet)
    (fun i hi => by rw [hy55,hy84]; exact hhorner i hi)
  have hzF (r : ℕ) (h1 : r ≠ 56) (h2 : r ≠ 85) (h3 : r ≠ 87) : z r = y r :=
    hA.1.2.2 r h1 h2 h3
  have hz65 : z 65 = a :=
    (hzF _ (by decide) (by decide) (by decide)).trans
      ((hyF _ (by decide) (by decide) (by decide)).trans hx65)
  have hzFlag : z 87 = 1 ↔ flag = true := by
    rw [hA.1.2.1,hy2,hA.1.1,hy55,hy84,hflag]
  have hVal : (Expr.eq (.reg 87) (.const 1)).eval z = (flag).toNat := by
    by_cases h : flag = true
    · simp [Expr.eval,h,hzFlag.mpr h]
    · have h' : z 87 ≠ 1 := mt hzFlag.mp h
      simp [Expr.eval,h,h']
  have hlast : saveActiveFlag.eval z = writeReg z (a-1) ((flag).toNat) := by
    rw [saveActiveFlag,eval_assignInd,hVal]
    simp [Expr.eval,hz65]
  have hlastB : ProgramBoundedIn B z saveActiveFlag := by
    change (65 ≤ B ∧ 1 ≤ B ∧ z 65 ≤ B) ∧ (87 ≤ B ∧ 1 ≤ B) ∧ z 65-1 ≤ B
    rw [hz65]
    omega
  simp only [writeActiveSite,eval_seq,programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s packSitePairs ∧ _ ∧ _ ∧ ProgramBoundedIn B z saveActiveFlag
  refine ⟨⟨?_,?_⟩,hp.2,hyB,hA.2,hlastB⟩
  · rw [hlast]
    intro i hi
    cases i with
    | zero =>
      change writeReg z (a-1) _ (a-1+0) = _
      rw [Nat.add_zero,writeReg_same]
      rfl
    | succ i =>
      have hI : i ≤ 6*g := by simp only [List.length_cons,siteCode_length] at hi; omega
      have haI : a-1+(i+1) = a+i := by omega
      change writeReg z (a-1) _ (a-1+(i+1)) = _
      rw [haI,writeReg_diff _ _ _ _ (by omega),
        hzF _ (by omega) (by omega) (by omega),hyF _ (by omega) (by omega) (by omega),
        hxCoords _ hI]
      exact hmem _ (by rw [siteCode_length]; omega)
  · intro r hr hr' hdom
    rcases hr with ⟨hp',h53,h54,h55,h56,h85,h87⟩
    rw [hlast,writeReg_diff _ _ _ _ hr',hzF _ h56 h85 h87,hyF _ h53 h54 h55]
    exact hp.1.2 r hp' hdom

set_option maxHeartbeats 1300000 in
theorem writeActiveSite_correct_bounded (B n : ℕ) (s : Store)
    (v : Node (alphabetSize n) (digitCount n))
    (hS : StoreValuesLe B s) (hsrc : 96 < s 65) (hdst : 95 < s 66)
    (hg : s 6 = digitCount n) (hn : s 69 = 3*digitCount n)
    (hnV : s 2 = n) (hu : s 84 = alphabetSize n)
    (hmem : NatWords s (s 65) (siteCode v))
    (hsep : s 65+6*digitCount n+1 ≤ s 66 ∨ s 66+9*digitCount n < s 65)
    (hcap : max (s 65+6*digitCount n+1) (s 66+9*digitCount n) ≤ B)
    (hsize : scale n^4 ≤ B) (hkeys : 2*n ≤ B) (halphabet : alphabetSize n ≤ B) :
    let t := writeActiveSite.eval s
    (NatWords t (s 65-1) ((canonicalSiteActive n v).toNat::siteCode v) ∧
      ∀ r, ActiveRecordKeeps r → r ≠ s 65-1 →
        (r < s 66 ∨ s 66+9*digitCount n ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s writeActiveSite :=
  writeActiveSite_polyradix B n (alphabetSize n) (digitCount n) s v
    (canonicalSiteActive n v) hS hsrc hdst hg hn hnV hu hmem hsep hcap (digitCount_spec n).1
    hkeys halphabet ((canonicalSiteActive_iff n v).trans (packedSitePairs_active_iff n v))
    (fun i hi => (bitsOfSite_horner v i hi).trans hsize)

end ExplicitDivision.TheoremOne
