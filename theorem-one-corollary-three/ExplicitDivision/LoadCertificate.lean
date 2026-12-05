module

public import Mathlib
public import ExplicitDivision.UnaryCertificateReader

/-! Position the quotient and image arrays for the verifier. Their addresses are
derived from the two table sizes, with the certificate length recovered from
NPComplete's paired-input length and the published instance length. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open NPComplete.BitEncoding (Bits)
open Section33

def witnessLengthExpr : Expr := .sub (.sub (.reg 0) (.mul (.const 2) (.reg 3))) (.const 1)

def initCertificate : Program :=
  .seq (.assign 19 (.reg 5)) <|
    .seq (.assign 20 witnessLengthExpr) <|
      .seq (.assign 17 (.const 0)) <|
        .seq (.assign 11 (.reg 22)) (.assign 12 (.add (.reg 22) (.reg 8)))

def finishCertificate : Program :=
  .assign 16 (.sub (.sub (.reg 22) (.reg 11)) (.reg 8))

def loadCertificate : Program :=
  .seq quotientSize (.seq initCertificate (.seq scanUnary finishCertificate))

def certificateBound (L : ℕ) : ℕ := 8 * L + 120

structure LoadedCertificate (p : Instance) (w : Bits) (s : Store) : Prop where
  tableA : TableAt s 9 6 p.A
  tableB : TableAt s 10 7 p.B
  quotientSize : s 8 = p.B.size / p.A.size
  quotientBase : 22 < s 11
  imageBase : s 12 = s 11 + s 8
  imageLength : s 16 = (unaryResult 0 w).2.length - s 8
  pending : s 17 = (unaryResult 0 w).1
  rows : ∀ i (hi : i < (unaryResult 0 w).2.length),
    cell s 11 i = (unaryResult 0 w).2[i]
  tableBases : 22 < s 9 ∧ 22 < s 10

def LoadCertificate_private_initCertStore (s : Store) : Store :=
  writeReg (writeReg (writeReg (writeReg (writeReg s 19 (s 5)) 20
    (s 0 - 2 * s 3 - 1)) 17 0) 11 (s 22)) 12 (s 22 + s 8)

theorem LoadCertificate_private_initCertificate_eval (s : Store) : initCertificate.eval s = LoadCertificate_private_initCertStore s := by
  simp [initCertificate, LoadCertificate_private_initCertStore, witnessLengthExpr, eval_seq, eval_assign, Expr.eval,
    writeReg_diff]

theorem LoadCertificate_private_initCertStore_frame (s : Store) (r : ℕ)
    (h19 : r ≠ 19) (h20 : r ≠ 20) (h17 : r ≠ 17) (h11 : r ≠ 11) (h12 : r ≠ 12) :
    LoadCertificate_private_initCertStore s r = s r := by
  simp only [LoadCertificate_private_initCertStore, writeReg_diff _ _ _ _ h12, writeReg_diff _ _ _ _ h11,
    writeReg_diff _ _ _ _ h17, writeReg_diff _ _ _ _ h20, writeReg_diff _ _ _ _ h19]

theorem LoadCertificate_private_initCertificate_bounded (B : ℕ) (s : Store) (hB : 22 ≤ B)
    (h0 : s 0 ≤ B) (h3 : 2 * s 3 ≤ B) (h22 : s 22 + s 8 ≤ B) :
    ProgramBoundedIn B s initCertificate := by
  have ha : ProgramBoundedIn B s (.assign 19 (.reg 5)) :=
    ⟨show 19 ≤ B by omega, show 5 ≤ B by omega⟩
  let t := writeReg s 19 (s 5)
  have ht0 : t 0 = s 0 := writeReg_diff _ _ _ _ (by decide)
  have ht3 : t 3 = s 3 := writeReg_diff _ _ _ _ (by decide)
  have hb : ProgramBoundedIn B t (.assign 20 witnessLengthExpr) := by
    have hmul : ExprBoundedIn B t (.mul (.const 2) (.reg 3)) :=
      ⟨show 2 ≤ B by omega, show 3 ≤ B by omega,
        show 2 * t 3 ≤ B by rwa [ht3]⟩
    have hsub : ExprBoundedIn B t (.sub (.reg 0) (.mul (.const 2) (.reg 3))) :=
      ⟨Nat.zero_le _, hmul, show t 0 ≤ B by rwa [ht0]⟩
    exact ⟨show 20 ≤ B by omega, hsub, show 1 ≤ B by omega, show t 0 - 2 * t 3 ≤ B by omega⟩
  let u := writeReg (writeReg t 20 (witnessLengthExpr.eval t)) 17 0
  let v := writeReg u 11 (u 22)
  have hl : ProgramBoundedIn B v (.assign 12 (.add (.reg 22) (.reg 8))) := by
    have he : v 22 = s 22 ∧ v 8 = s 8 := by simp [v, u, t, writeReg_diff]
    exact ⟨show 12 ≤ B by omega, show 22 ≤ B by omega, show 8 ≤ B by omega,
      show v 22 + v 8 ≤ B by omega⟩
  simp only [initCertificate, programBoundedIn_seq_iff, eval_assign, Expr.eval_reg, Expr.eval_const]
  exact ⟨ha, hb, ⟨show 17 ≤ B by omega, Nat.zero_le _⟩,
    ⟨show 11 ≤ B by omega, show 22 ≤ B by omega⟩, hl⟩

theorem loadCertificate_correct_bounded {s : Store} {p : Instance} {w : Bits}
    (hs : LoadedPair p w s) :
    LoadedCertificate p w (loadCertificate.eval s) ∧
      ProgramBoundedIn (certificateBound (verifierInput (p,w)).length) s loadCertificate := by
  let L := (verifierInput (p,w)).length
  let B := certificateBound L
  let Q := p.B.size / p.A.size
  let q := quotientSize.eval s
  let t := LoadCertificate_private_initCertStore q
  let u := scanUnary.eval t
  let v := finishCertificate.eval u
  let xs := (unaryResult 0 w).2
  have hL : L = 2 * p.encode.length + 1 + w.length := by
    change (pairBits p.encode w).length = _
    rw [pairBits_length]
  have his : p.encode.length = p.A.encode.length + p.B.encode.length := by simp [Instance.encode]
  have hA := table_size_le_bits p.A
  have hB := table_size_le_bits p.B
  have hn : Q ≤ p.B.size := Nat.div_le_self _ _
  have hs0 : s 0 = L := hs.length
  have hposA : 0 < s 6 := hs.tableA.size_eq.symm ▸ p.A_pos
  have hq : q 8 = Q := by
    unfold q Q
    rw [quotientSize_correct s hposA, hs.tableA.size_eq, hs.tableB.size_eq]
  have hqframe (r : ℕ) (hr : r ≠ 8) (hr' : r ≠ 23) : q r = s r :=
    quotientSize_frame s r hr hr'
  have hq22 : q 22 = s 22 := hqframe 22 (by decide) (by decide)
  have hq0 : q 0 = L := (hqframe 0 (by decide) (by decide)).trans hs0
  have hq3 : q 3 = p.encode.length := (hqframe 3 (by decide) (by decide)).trans hs.instanceLength
  have hq5 : q 5 = s 5 := hqframe 5 (by decide) (by decide)
  have hs9 : s 9 = 5 * L + 102 := by
    rw [hs.firstBase, hs0, pairPreludeBound]
  have hs10 : s 10 = s 9 + p.A.size := hs.secondBase
  have hs22 : s 22 = s 10 + p.B.size := hs.nextBase
  have hcert := hs.certBase
  have hcertEnd := hs.certEnd
  have hw : w.length ≤ L := by omega
  have hxlen : xs.length ≤ w.length := unaryResult_length_le _ _
  have hcursor : t 19 = s 5 := by simp [t, LoadCertificate_private_initCertStore, hq5, writeReg_diff]
  have hd : t 22 = s 22 := by simp [t, LoadCertificate_private_initCertStore, hq22, writeReg_diff]
  have ht17 : t 17 = 0 := by simp [t, LoadCertificate_private_initCertStore, writeReg_diff]
  have ht20 : t 20 = w.length := by simp [t, LoadCertificate_private_initCertStore, hq0, hq3, hL, writeReg_diff]; omega
  have htf (r : ℕ) (h : r < 8 ∨ r = 9 ∨ r = 10 ∨ 23 < r) : t r = s r := by
    exact (LoadCertificate_private_initCertStore_frame q r (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hqframe r (by omega) (by omega))
  have h8 : t 8 = Q :=
    (LoadCertificate_private_initCertStore_frame q 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq
  have h11 : t 11 = s 22 := by simp [t, LoadCertificate_private_initCertStore, writeReg_diff, hq22]
  have h12 : t 12 = s 22 + Q := by simp [t, LoadCertificate_private_initCertStore, hq22, hq]
  have hbits : BitsFrom t (t 19) w := by
    rw [hcursor]
    apply bitsFrom_of_eq_on (hb := hs.certBits)
    intro k hk
    exact htf _ (Or.inr (Or.inr (Or.inr (by omega))))
  have hB₀ : 23 ≤ B := by unfold B certificateBound; omega
  have hdt : t 22 + w.length ≤ B := by unfold B certificateBound; omega
  have hload := scanUnary_correct_bounded B w t ht20 (by omega) hbits (by omega) hdt (by omega)
  have hor : UnaryLoaded t u w := hload.1
  have hu22 : u 22 = s 22 + xs.length := by
    rw [hor.destCursor, hd, ht17]
  have huf (r : ℕ) (hr : r < s 22) (hf : UnaryFrame r) : u r = t r :=
    hor.frame r (by omega) hf
  have hu8 : u 8 = Q := (huf 8 (by omega) (by decide)).trans h8
  have hu11 : u 11 = s 22 := (huf 11 (by omega) (by decide)).trans h11
  have hu12 : u 12 = s 22 + Q := (huf 12 (by omega) (by decide)).trans h12
  have hvf (r : ℕ) (hr : r ≠ 16) : v r = u r := by
    simp [v, finishCertificate, eval_assign, writeReg_diff _ _ _ _ hr]
  have hv16 : v 16 = xs.length - Q := by
    simp [v, finishCertificate, eval_assign, Expr.eval, hu22, hu11, hu8]
  have hbefore (r : ℕ) (hr : r < s 22) (h : r < 8 ∨ r = 9 ∨ r = 10 ∨ 23 < r) :
      v r = s r := (hvf r (by omega)).trans ((huf r hr ⟨by omega, by omega, by omega⟩).trans (htf r h))
  have ha : TableAt v 9 6 p.A := by
    refine ⟨(hbefore 6 (by omega) (by omega)).trans hs.tableA.size_eq, ?_⟩
    intro i
    have hi : i.val < p.A.size := i.isLt
    unfold cell
    rw [hbefore 9 (by omega) (by omega), hbefore _ (by omega) (by omega)]
    exact hs.tableA.row i
  have hb : TableAt v 10 7 p.B := by
    refine ⟨(hbefore 7 (by omega) (by omega)).trans hs.tableB.size_eq, ?_⟩
    intro i
    have hi : i.val < p.B.size := i.isLt
    unfold cell
    rw [hbefore 10 (by omega) (by omega), hbefore _ (by omega) (by omega)]
    exact hs.tableB.row i
  have heval : loadCertificate.eval s = v := by
    simp only [loadCertificate, eval_seq, LoadCertificate_private_initCertificate_eval, v, u, t, q]
  have h11' : v 11 = s 22 := (hvf 11 (by decide)).trans hu11
  have h8' : v 8 = Q := (hvf 8 (by decide)).trans hu8
  have hpending : v 17 = (unaryResult 0 w).1 := by rw [hvf 17 (by decide), hor.pending, ht17]
  have hresult : LoadedCertificate p w v := by
    refine ⟨ha, hb, h8', by omega, ?_, ?_, hpending, ?_, ?_⟩
    · rw [hvf 12 (by decide), hu12, h11', h8']
    · rw [h8']; exact hv16
    · intro i hi
      have hh := hor.rows i (by rw [ht17]; exact hi)
      unfold cell
      rw [h11', hvf _ (by omega)]
      simpa only [hd, ht17] using hh
    · rw [hbefore 9 (by omega) (by omega), hbefore 10 (by omega) (by omega)]
      omega
  have hboundQ : ProgramBoundedIn B s quotientSize :=
    quotientSize_bounded B s hB₀ (by rw [hs.tableB.size_eq]; unfold B certificateBound; omega)
  have hboundInit : ProgramBoundedIn B q initCertificate :=
    LoadCertificate_private_initCertificate_bounded B q (by omega) (by rw [hq0]; unfold B certificateBound; omega)
      (by rw [hq3]; unfold B certificateBound; omega)
      (by rw [hq22, hq]; unfold B certificateBound; omega)
  have hfinish : ProgramBoundedIn B u finishCertificate := by
    have huB : u 22 ≤ B := by rw [hu22]; omega
    exact ⟨show 16 ≤ B by omega,
      ⟨show 22 ≤ B by omega, show 11 ≤ B by omega, huB⟩, show 8 ≤ B by omega,
      show u 22 - u 11 ≤ B by omega⟩
  constructor
  · rw [heval]; exact hresult
  · have hh : initCertificate.eval q = t := LoadCertificate_private_initCertificate_eval q
    simp only [loadCertificate, programBoundedIn_seq_iff]
    change ProgramBoundedIn B s quotientSize ∧ ProgramBoundedIn B q initCertificate ∧
      ProgramBoundedIn B (initCertificate.eval q) scanUnary ∧
      ProgramBoundedIn B (scanUnary.eval (initCertificate.eval q)) finishCertificate
    rw [hh]
    exact ⟨hboundQ, hboundInit, hload.2, hfinish⟩

theorem loadCertificate_scanFree : ScanFree loadCertificate :=
  ⟨quotientSize_scanFree, ⟨trivial, trivial, trivial, trivial, trivial⟩, scanUnary_scanFree, trivial⟩

end ExplicitDivision.TheoremOne

