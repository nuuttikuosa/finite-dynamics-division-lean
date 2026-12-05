module

public import Mathlib
public import ExplicitDivision.LoadCertificate
public import NPComplete.CookLevin.Entry
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! NP membership in the library's Turing-machine model. This verifier accepts
encoded instances of general nonempty successor tables and a unary certificate
giving quotient successors and the images of product states. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open NPComplete.BitEncoding (Bits)
open Section33

def verifierFront : Program := .seq decodeTables loadCertificate

def divisionVerifier : Program :=
  .seq verifierFront (.seq verifyLoaded (requireTrue (.eq (.reg 17) (.const 0))))

def verifierBound (L : ℕ) : ℕ := loadedBound (certificateBound L)

theorem verifierFront_runs (p : Instance) (w : Bits) :
    let bits := verifierInput (p,w)
    let σ := bitInputStore bits
    let s := verifierFront.eval σ
    LoadedCertificate p w s ∧ LoadedValues (certificateBound bits.length) s ∧
      ProgramBoundedIn (certificateBound bits.length) σ verifierFront := by
  let bits := verifierInput (p,w)
  let L := bits.length
  let B := certificateBound L
  let σ := bitInputStore bits
  let t := decodeTables.eval σ
  have ht := decodeTables_correct_bounded p w
  have hd : LoadedPair p w t := ht.1
  have hb : ProgramBoundedIn B σ decodeTables :=
    programBoundedIn_mono _ (show tableDecodeBound L ≤ B by
      unfold B tableDecodeBound certificateBound; omega) ht.2
  obtain ⟨hl, hp⟩ := loadCertificate_correct_bounded hd
  have hbf : ProgramBoundedIn B σ verifierFront := ⟨hb, hp⟩
  have hB : 1 ≤ B := by unfold B certificateBound; omega
  have hlB : bits.length ≤ B := by change L ≤ B; unfold B certificateBound; omega
  have hm := program_eval_storeValuesLe σ verifierFront hB
    (storeValuesLe_bitInputStore bits hB hlB) hbf
    ⟨decodeTables_scanFree, loadCertificate_scanFree⟩
  have he : verifierFront.eval σ = loadCertificate.eval t := by simp only [verifierFront, eval_seq, t]
  dsimp only
  have hm' : StoreValuesLe B (loadCertificate.eval t) := he ▸ hm
  rw [show verifierFront.eval (bitInputStore (verifierInput (p,w))) = loadCertificate.eval t from he]
  refine ⟨hl, ⟨hm', by have := hl.tableBases.1; omega, by have := hl.tableBases.2; omega,
    by have := hl.quotientBase; omega, ?_⟩, hbf⟩
  change 16 ≤ loadCertificate.eval t 12
  rw [hl.imageBase]
  have := hl.quotientBase
  omega

theorem divisionVerifier_bounded (pw : Instance × Bits) :
    ProgramBoundedIn (verifierBound (verifierInput pw).length)
      (bitInputStore (verifierInput pw)) divisionVerifier := by
  obtain ⟨p, w⟩ := pw
  let bits := verifierInput (p,w)
  let V := certificateBound bits.length
  let B := loadedBound V
  let σ := bitInputStore bits
  let s := verifierFront.eval σ
  have h := verifierFront_runs p w
  have hv : LoadedValues V s := h.2.1
  have hf : ProgramBoundedIn V σ verifierFront := h.2.2
  have hb : V ≤ B := by unfold B loadedBound; omega
  refine ⟨programBoundedIn_mono _ hb hf, (verifyLoaded_correct_bounded hv).2, ?_⟩
  have hB : 17 ≤ B := by unfold B loadedBound; omega
  exact ⟨⟨show 17 ≤ B from hB, Nat.zero_le _⟩, trivial, show acceptReg ≤ B from by
    change 15 ≤ B; omega, Nat.zero_le _⟩

theorem divisionVerifier_scanFree : ScanFree divisionVerifier :=
  ⟨⟨decodeTables_scanFree, loadCertificate_scanFree⟩, verifyLoaded_scanFree, trivial, trivial⟩

def machineAccepts (p : Instance) (w : Bits) : Prop :=
  divisionVerifier.eval (bitInputStore (verifierInput (p,w))) acceptReg = 1

theorem DivisionInNP_private_accepts_core (p : Instance) (w : Bits) :
    let s := verifierFront.eval (bitInputStore (verifierInput (p,w)))
    machineAccepts p w ↔ verifyLoaded.eval s acceptReg = 1 ∧ s 17 = 0 := by
  let bits := verifierInput (p,w)
  let s := verifierFront.eval (bitInputStore bits)
  let t := verifyLoaded.eval s
  have hf : LoadedValues (certificateBound bits.length) s := (verifierFront_runs p w).2.1
  have h17 : t 17 = s 17 := verifyLoaded_frame hf 17 (by decide)
  have he : machineAccepts p w ↔ (requireTrue (.eq (.reg 17) (.const 0))).eval t acceptReg = 1 := by
    simp only [machineAccepts, divisionVerifier, eval_seq, t, s, bits]
  dsimp only
  rw [he]
  change (requireTrue (.eq (.reg 17) (.const 0))).eval t acceptReg = 1 ↔
    t acceptReg = 1 ∧ s 17 = 0
  by_cases h : s 17 = 0
  · simp [requireTrue, Program.eval, Expr.eval, h17, h]
  · simp [requireTrue, Program.eval, Expr.eval, h17, h]

theorem machineAccepts_sound (p : Instance) (w : Bits) (h : machineAccepts p w) : p.language := by
  have hh := verifierFront_runs p w
  exact verifyLoaded_sound hh.2.1 hh.1.tableA hh.1.tableB ((DivisionInNP_private_accepts_core p w).mp h).1

theorem DivisionInNP_private_loadCanonical (p : Instance) (X : SuccessorTable) (image : List ℕ)
    (hv : p.A.verify p.B X image = true) :
    machineAccepts p (SuccessorTable.unaryBits (X.rows ++ image)) := by
  let w := SuccessorTable.unaryBits (X.rows ++ image)
  let s := verifierFront.eval (bitInputStore (verifierInput (p,w)))
  have hs : LoadedCertificate p w s := (verifierFront_runs p w).1
  obtain ⟨hc, hi, _⟩ := (SuccessorTable.verify_iff _ _ _ _).mp hv
  have hd := readUnaryFrom_result 0 w
  have hgood : SuccessorTable.readUnaryFrom 0 w = some (X.rows ++ image) :=
    SuccessorTable.readUnary_unaryBits _
  rw [hgood] at hd
  have hw : (unaryResult 0 w).1 = 0 ∧ (unaryResult 0 w).2 = X.rows ++ image := by
    split at hd <;> simp_all
  have hsize : s 8 = X.size := by
    rw [hs.quotientSize, ← hc, Nat.mul_comm, Nat.mul_div_cancel _ p.A_pos]
  have hrX : TableAt s 11 8 X := by
    refine ⟨hsize, ?_⟩
    intro i
    have hu : i.val < (unaryResult 0 w).2.length := by
      rw [hw.2, List.length_append]; have := i.isLt; omega
    have hh := hs.rows i.val hu
    have hex : (unaryResult 0 w).2[i.val] = X.rows[i.val] := by
      simp only [hw.2, List.getElem_append_left i.isLt]
    exact hh.trans hex
  have himg : ImagesAt s image := by
    refine ⟨?_, ?_⟩
    · rw [hs.imageLength, hw.2, hsize, List.length_append, SuccessorTable.size]
      omega
    · intro i hp
      have hu : X.size + i < (unaryResult 0 w).2.length := by
        rw [hw.2, List.length_append, SuccessorTable.size]
        omega
      have hh := hs.rows (X.size + i) hu
      have hex : (unaryResult 0 w).2[X.size + i] = image[i] := by
        simp only [hw.2, SuccessorTable.size,
          List.getElem_append_right (by omega : X.rows.length ≤ X.rows.length + i)]
        simp
      unfold cell at hh ⊢
      rw [hs.imageBase, hsize, Nat.add_assoc]
      exact hh.trans hex
  have hV : LoadedValues (certificateBound (verifierInput (p,w)).length) s :=
    (verifierFront_runs p w).2.1
  exact (DivisionInNP_private_accepts_core p w).mpr ⟨verifyLoaded_complete hV hs.tableA hs.tableB hrX himg hv,
    hs.pending.trans hw.1⟩

noncomputable def certPolynomial : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2

theorem machineCertificate_spec (p : Instance) :
    p.language ↔ ∃ w : Bits, w.length ≤ certPolynomial.eval p.encode.length ∧ machineAccepts p w := by
  constructor
  · intro hn
    obtain ⟨X, image, hh, hw⟩ := (SuccessorTable.divides_iff_bounded_certificate _ _ p.A_pos).mp hn
    refine ⟨SuccessorTable.unaryBits (X.rows ++ image), ?_, DivisionInNP_private_loadCanonical p X image hh⟩
    simp only [certPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hlen : p.B.size ≤ p.encode.length :=
      (table_size_le_bits p.B).trans (by simp [Instance.encode])
    exact hw.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlen _))
  · rintro ⟨w, _, h⟩
    exact machineAccepts_sound p w h

noncomputable def DivisionInNP_private_verifierPolynomial : Polynomial ℕ :=
  let v : Polynomial ℕ := Polynomial.C 8 * Polynomial.X + Polynomial.C 120
  v*v + Polynomial.C 3*v + Polynomial.C 32

theorem DivisionInNP_private_verifierBound_le (L : ℕ) : verifierBound L ≤ DivisionInNP_private_verifierPolynomial.eval L := by
  simp [verifierBound, loadedBound, certificateBound, DivisionInNP_private_verifierPolynomial]

noncomputable def divisionDecider :
    BoundedWhileDecider verifierInput (fun _ => True) (fun pw => machineAccepts pw.1 pw.2) :=
  BoundedWhileDecider.ofProgramBoundedIn verifierInput divisionVerifier acceptReg verifierBound
    DivisionInNP_private_verifierPolynomial DivisionInNP_private_verifierBound_le divisionVerifier_scanFree divisionVerifier_bounded

theorem explicitDivision_inNP : InNP Instance.encode Instance.language :=
  InNP.of_bounded_while_verifier Instance.encode Instance.language certPolynomial
    machineAccepts machineCertificate_spec divisionDecider


def verifierResult (pw : Instance × Bits) : Bool :=
  divisionVerifier.eval (bitInputStore (verifierInput pw)) acceptReg == 1

theorem verifier_machines :
    Nonempty (TM0ComputableInPolyTime verifierInput Computability.encodeBool verifierResult) := by
  apply TM0ComputableInPolyTime.nonempty_of_boundedWhileDecider divisionDecider
  intro pw
  simp [verifierResult, machineAccepts]

theorem DivisionInNP_private_tableAt_unique {s : Store} {n a : ℕ} {T U : SuccessorTable}
    (ht : TableAt s a n T) (hu : TableAt s a n U) : T = U := by
  have hh : T.rows.length = U.rows.length := ht.size_eq.symm.trans hu.size_eq
  have hr : T.rows = U.rows := by
    apply List.ext_getElem hh
    intro i hi hj
    exact (ht.row ⟨i,hi⟩).symm.trans (hu.row ⟨i,hj⟩)
  cases T; cases U
  cases hr
  rfl

theorem instanceEncode_injective : Function.Injective Instance.encode := by
  intro p q eq
  let s := decodeTables.eval (bitInputStore (verifierInput (p,[])))
  have hp : LoadedPair p [] s := (decodeTables_correct_bounded p []).1
  have he : verifierInput (p,[]) = verifierInput (q,[]) := by simp [verifierInput, eq]
  have hq : LoadedPair q [] s := by
    unfold s
    rw [he]
    exact (decodeTables_correct_bounded q []).1
  have hA := DivisionInNP_private_tableAt_unique hp.tableA hq.tableA
  have hB := DivisionInNP_private_tableAt_unique hp.tableB hq.tableB
  cases p
  cases q
  cases hA
  cases hB
  rfl

end ExplicitDivision.TheoremOne


