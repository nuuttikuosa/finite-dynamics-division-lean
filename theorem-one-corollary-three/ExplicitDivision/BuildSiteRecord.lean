module

public import Mathlib
public import ExplicitDivision.WriteActiveSite

/-! Decode a site's ordinal and compute the flag in the same record.
Only the selected record and two shared temporary arenas are written. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM Section3 Section33

def buildSiteRecord : Program :=
  .seq decodeCatalogRow
    (.seq (.assign 6 (.reg 70)) (.seq (.assign 66 (.reg 72)) writeActiveSite))

theorem buildSiteRecord_scanFree : ScanFree buildSiteRecord :=
  ⟨decodeCatalogRow_scanFree,trivial,trivial,writeActiveSite_scanFree⟩

abbrev BuildSiteRecordKeeps (r : ℕ) : Prop :=
  StoreDigitRun r ∧ r ≠ 6 ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 68 ∧ ActiveRecordKeeps r

set_option maxHeartbeats 1300000 in
theorem buildSiteRecord_polyradix (B n radix g : ℕ) (s : Store)
    (v : Node radix g) (flag : Bool)
    (hS : StoreValuesLe B s) (hbuf : 95 < s 47) (hdst : 96 < s 65) (hpbase : 95 < s 72)
    (hsep : s 47+6*g+1 ≤ s 65 ∨ s 65+6*g+1 ≤ s 47)
    (hpsep : s 65+6*g+1 ≤ s 72 ∨ s 72+9*g < s 65)
    (hcap : max (s 47) (s 65)+6*g+1 ≤ B)
    (hpcap : max (s 65+6*g+1) (s 72+9*g) ≤ B)
    (hplane : s 6 = 3) (hu : s 55 = radix) (hlen : s 49 = 6*g)
    (h70 : s 70 = g) (h69 : s 69 = 3*g)
    (hnum : s 2 = n) (h84 : s 84 = radix)
    (hpos : 0 < g) (hRadix : 0 < radix) (hkeys : 2*n ≤ B) (halphabet : radix ≤ B)
    (hflag : flag = true ↔ (∀ x ∈ packedSitePairs v, pairAdmissible v.1.val x) ∧
      encodeDigits radix (literalDigits v.1.val (packedSitePairs v)) < 2*n)
    (hhorner : ∀ i (hi : i < (packedSitePairs v).length),
      (packedSitePairs v)[i].2.1 + radix *
        encodeDigits radix (literalDigits v.1.val ((packedSitePairs v).drop (i+1))) ≤ B)
    (hcode : decodeOrdinal (radix) 3 (6*g) (s 7) = siteCode v) :
    let t := buildSiteRecord.eval s
    (NatWords t (s 65-1) ((flag).toNat::siteCode v) ∧
      ∀ r, BuildSiteRecordKeeps r →
        (r < s 47 ∨ s 47+6*g+1 ≤ r) →
        (r < s 65-1 ∨ s 65+6*g+1 ≤ r) →
        (r < s 72 ∨ s 72+9*g ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s buildSiteRecord := by
  let a := s 65
  let c := s 72
  let t := decodeCatalogRow.eval s
  let u := writeReg t 6 (t 70)
  let w := writeReg u 66 (u 72)
  have hB : 95 ≤ B := by exact (by omega : 95 ≤ s 65).trans (hS _)
  have hp : 0 < s 6 := by omega
  have hU : 0 < s 55 := by have := (alphabetSize_spec n).1; omega
  have hD := decodeCatalogRow_correct_bounded B s hS hbuf (by omega)
    (by rwa [hlen]) (by rwa [hlen]) hp hU
  have htS : StoreValuesLe B t :=
    program_eval_storeValuesLe _ _ (by omega) hS hD.2 decodeCatalogRow_scanFree
  have huS : StoreValuesLe B u := storeValuesLe_writeReg htS _ (htS 70)
  have hwS : StoreValuesLe B w := storeValuesLe_writeReg huS _ (huS 72)
  have htF (r : ℕ) (hr : StoreDigitRun r) (h6 : r ≠ 6) (h66 : r ≠ 66) (h67 : r ≠ 67)
      (h68 : r ≠ 68) (ha : r < s 47 ∨ s 47+6*g+1 ≤ r) (hb : r < a ∨ a+6*g+1 ≤ r) :
      t r = s r := hD.1.2 r hr h6 h66 h67 h68 (by rwa [hlen]) (by rwa [hlen])
  have htLow (r : ℕ) (h0 : r ≤ 95) (hr : StoreDigitRun r) (h6 : r ≠ 6) (h66 : r ≠ 66)
      (h67 : r ≠ 67) (h68 : r ≠ 68) : t r = s r :=
    htF r hr h6 h66 h67 h68 (Or.inl (by omega)) (Or.inl (by omega))
  have hwF (r : ℕ) (h6 : r ≠ 6) (h66 : r ≠ 66) : w r = t r :=
    (writeReg_diff _ _ _ _ h66).trans (writeReg_diff _ _ _ _ h6)
  have hwL (r : ℕ) (h0 : r ≤ 95) (hr : StoreDigitRun r) (h6 : r ≠ 6) (h66 : r ≠ 66)
      (h67 : r ≠ 67) (h68 : r ≠ 68) : w r = s r :=
    (hwF r h6 h66).trans (htLow r h0 hr h6 h66 h67 h68)
  have hw65 : w 65 = a := hwL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw66 : w 66 = c :=
    (writeReg_same _ _ _).trans ((writeReg_diff _ _ _ _ (by decide)).trans
      (htLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hw6 : w 6 = g := (writeReg_diff _ _ _ _ (by decide)).trans
    ((writeReg_same _ _ _).trans ((htLow _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h70))
  have hw69 : w 69 = 3*g :=
    (hwL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h69
  have hw2 : w 2 = n :=
    (hwL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnum
  have hw84 : w 84 = radix :=
    (hwL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h84
  have hwData : NatWords w (w 65) (siteCode v) := by
    rw [hw65]
    have h := hD.1.1
    rw [hu,hplane,hlen,hcode] at h
    exact h.frame (fun r hr => hwF _ (by omega) (by omega))
  have h := writeActiveSite_polyradix B n radix g w v flag hwS (by rwa [hw65]) (by rwa [hw66])
    hw6 hw69 hw2 hw84 hwData (by rwa [hw65,hw66]) (by rwa [hw65,hw66]) hpos hkeys halphabet hflag hhorner
  simp only [buildSiteRecord,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s decodeCatalogRow ∧ _ ∧ _ ∧ ProgramBoundedIn B w writeActiveSite
  refine ⟨⟨?_,?_⟩,hD.2,⟨show 6 ≤ B by omega,show 70 ≤ B by omega⟩,
    ⟨show 66 ≤ B by omega,show 72 ≤ B by omega⟩,h.2⟩
  · have hh := h.1.1
    rwa [hw65] at hh
  · intro r hr ha hb hc
    obtain ⟨hd,h6,h66,h67,h68,hA⟩ := hr
    have hfr := h.1.2 r hA (by rw [hw65]; omega) (by rwa [hw66])
    exact hfr.trans ((hwF r h6 h66).trans (htF r hd h6 h66 h67 h68 ha (by omega)))

set_option maxHeartbeats 1300000 in
theorem buildSiteRecord_correct_bounded (B n : ℕ) (s : Store)
    (v : Node (alphabetSize n) (digitCount n))
    (hS : StoreValuesLe B s) (hbuf : 95 < s 47) (hdst : 96 < s 65) (hpbase : 95 < s 72)
    (hsep : s 47+6*digitCount n+1 ≤ s 65 ∨ s 65+6*digitCount n+1 ≤ s 47)
    (hpsep : s 65+6*digitCount n+1 ≤ s 72 ∨ s 72+9*digitCount n < s 65)
    (hcap : max (s 47) (s 65)+6*digitCount n+1 ≤ B)
    (hpcap : max (s 65+6*digitCount n+1) (s 72+9*digitCount n) ≤ B)
    (hplane : s 6 = 3) (hu : s 55 = alphabetSize n) (hlen : s 49 = 6*digitCount n)
    (h70 : s 70 = digitCount n) (h69 : s 69 = 3*digitCount n)
    (hnum : s 2 = n) (h84 : s 84 = alphabetSize n)
    (hsize : scale n^4 ≤ B) (hkeys : 2*n ≤ B) (halphabet : alphabetSize n ≤ B)
    (hcode : decodeOrdinal (alphabetSize n) 3 (6*digitCount n) (s 7) = siteCode v) :
    let t := buildSiteRecord.eval s
    (NatWords t (s 65-1) ((canonicalSiteActive n v).toNat::siteCode v) ∧
      ∀ r, BuildSiteRecordKeeps r →
        (r < s 47 ∨ s 47+6*digitCount n+1 ≤ r) →
        (r < s 65-1 ∨ s 65+6*digitCount n+1 ≤ r) →
        (r < s 72 ∨ s 72+9*digitCount n ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s buildSiteRecord :=
  buildSiteRecord_polyradix B n (alphabetSize n) (digitCount n) s v
    (canonicalSiteActive n v) hS hbuf hdst hpbase hsep hpsep hcap hpcap hplane hu hlen h70 h69
    hnum h84 (digitCount_spec n).1 (by have := (alphabetSize_spec n).1; omega) hkeys halphabet
    ((canonicalSiteActive_iff n v).trans (packedSitePairs_active_iff n v))
    (fun i hi => (bitsOfSite_horner v i hi).trans hsize) hcode

end ExplicitDivision.TheoremOne
