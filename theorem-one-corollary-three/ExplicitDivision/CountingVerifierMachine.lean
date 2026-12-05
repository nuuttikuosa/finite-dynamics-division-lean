module

public import Mathlib
public import ExplicitDivision.CountingExponentMachine
public import ExplicitDivision.CountingFieldEncoding
public import ExplicitDivision.CountingSource
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! A polynomial-time machine for the canonical counting verifier. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 FinitePermutation TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.CookLevin
open NPComplete.BitEncoding (Bits)

def savedWitnessLength : Expr :=
  .sub (.sub (.reg 0) (.mul (.const 2) (.reg 3))) (.const 1)

def setupExponent : Program :=
  .seq (.assign 28 (.add (.reg 7) (.const 1)))
    (.assign 15 (.eq savedWitnessLength (.mul (.reg 7) (.reg 7))))

def countingBackend : Program :=
  .seq readHistogram (.seq setupExponent compareAllExponents)

def countingInput (pw : PermutationInstance × Bits) : Bits :=
  pairBits pw.1.encode pw.2

def countingVerifier : Program := .seq decodeTables countingBackend

theorem countingBackend_scanFree : ScanFree countingBackend :=
  ⟨readHistogram_scanFree,⟨trivial,trivial⟩,compareAllExponents_scanFree⟩

theorem countingVerifier_scanFree : ScanFree countingVerifier :=
  ⟨decodeTables_scanFree,countingBackend_scanFree⟩

def countingBudget (L : ℕ) : ℕ := 8*L+256+(L+1)^4

theorem CountingVerifierMachine_private_countingBudget_facts (L : ℕ) :
    7*L+110 ≤ countingBudget L ∧ 6*L+102+L*L+L ≤ countingBudget L ∧
    2*(L+1)+1 ≤ countingBudget L ∧ L*(L*(L*(L+1))) ≤ countingBudget L ∧
    L*(L*(L+1)) ≤ countingBudget L := by
  have h2 : L*L+L ≤ (L+1)^2 := by
    rw [pow_two,Nat.add_mul,Nat.mul_add]
    omega
  have h4 : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : (L+1)*((L+1)*((L+1)*(L+1))) = (L+1)^4 := by ring
  have hprod : L*(L*(L*(L+1))) ≤ (L+1)^4 := by
    rw [← he]
    repeat' apply Nat.mul_le_mul
    all_goals omega
  have hsum : L*(L*(L+1)) ≤ (L+1)^4 := by
    rw [← he]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans'
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  unfold countingBudget
  omega

theorem CountingVerifierMachine_private_setupExponent_eq (s : Store) :
    setupExponent.eval s =
      writeReg (writeReg s 28 (s 7+1)) 15 (if s 0-2*s 3-1 = s 7*s 7 then 1 else 0) := by
  simp [setupExponent,savedWitnessLength,eval_seq,eval_assign,Expr.eval,writeReg_diff]

theorem CountingVerifierMachine_private_setupExponent_bounded (s : Store) (B : ℕ) (hB : 28 ≤ B)
    (hlen : s 0 ≤ B) (h2 : 2*s 3 ≤ B) (h7 : s 7+1 ≤ B) (hsq : s 7*s 7 ≤ B) :
    ProgramBoundedIn B s setupExponent := by
  let t := writeReg s 28 (s 7+1)
  have h0 : t 0 = s 0 := writeReg_diff _ _ _ _ (by decide)
  have h3 : t 3 = s 3 := writeReg_diff _ _ _ _ (by decide)
  have h7' : t 7 = s 7 := writeReg_diff _ _ _ _ (by decide)
  have hb : ProgramBoundedIn B t (.assign 15 (.eq savedWitnessLength (.mul (.reg 7) (.reg 7)))) := by
    refine ⟨show 15 ≤ B by omega,?_,?_⟩
    · unfold savedWitnessLength
      simp only [ExprBoundedIn,Expr.eval,h0,h3]
      exact ⟨⟨by omega,⟨by omega,by omega,h2⟩,hlen⟩,by omega,(Nat.sub_le _ _).trans hlen⟩
    · exact ⟨show 7 ≤ B by omega,show 7 ≤ B by omega,show t 7*t 7 ≤ B by rwa [h7']⟩
  refine ⟨⟨hB,show 7 ≤ B by omega,show 1 ≤ B by omega,h7⟩,?_⟩
  simpa only [eval_assign,Expr.eval,t] using hb

theorem CountingVerifierMachine_private_countingBackend_correct_bounded (p : PermutationInstance) (w : Bits)
    (s : Store) (d : LoadedPair p.val w s) (hV : StoreValuesLe (countingBudget (countingInput (p,w)).length) s) :
    let N := p.val.B.size
    let v := fun i => min (N+1) (fieldPrefix s N i N)
    (countingBackend.eval s 15 = 1 ↔ w.length = N*N ∧
      ∀ m ≤ N, tableMarks p.val.A m * rowMark v m N = tableMarks p.val.B m) ∧
    ProgramBoundedIn (countingBudget (countingInput (p,w)).length) s countingBackend := by
  let N := p.val.B.size
  let A := p.val.A
  let T := p.val.B
  let L := (countingInput (p,w)).length
  let K := countingBudget L
  let v : ℕ → ℕ := fun i => min (N+1) (fieldPrefix s N i N)
  have hb := CountingVerifierMachine_private_countingBudget_facts L
  have hK : 120 ≤ K := by unfold K countingBudget; omega
  have h0 : s 0 = L := d.length
  have h3 : s 3 = p.val.encode.length := d.instanceLength
  have h7 : s 7 = N := d.tableB.size_eq
  have hL : L = 2*p.val.encode.length + 1 + w.length := by
    change (pairBits p.val.encode w).length = _
    rw [pairBits_length]
  have hA := table_size_le_bits A
  have hT := table_size_le_bits T
  have hI : p.val.encode.length = A.encode.length+T.encode.length := by simp [Instance.encode,A,T]
  have hN : N ≤ L := by change T.size ≤ L; omega
  have haL : A.size ≤ L := by omega
  have h9 : s 9 = 5*L+102 := by
    rw [d.firstBase,h0,pairPreludeBound]
  have h10 : s 10 = s 9+A.size := d.secondBase
  have h22 : s 22 = s 10+N := d.nextBase
  have hab : A.size+N ≤ L := by change A.size+T.size ≤ L; omega
  have hbase : s 5 < s 22 := by have := d.certEnd; omega
  have hcap : multiplicityBase s+N ≤ K := by
    have hsq := Nat.mul_le_mul hN hN
    unfold multiplicityBase
    rw [h7]
    exact le_trans (show s 22+N*N+N ≤ 6*L+102+L*L+L by omega) hb.2.1
  have hnum : 2*(N+1)+1 ≤ K := by have := hb.2.2.1; omega
  let r := readHistogram.eval s
  have hr := readHistogram_correct_bounded s K N h7 d.certBase hbase hcap hnum hV
  have rV : StoreValuesLe K r :=
    program_eval_storeValuesLe _ _ (by omega) hV hr.2.2 readHistogram_scanFree
  have hrLo (x : ℕ) (hx : x < 11 ∨ 13 < x) (hb : x < multiplicityBase s) : r x = s x :=
    hr.2.1 x (by omega) (by omega) (by omega) (Or.inl hb)
  have hbaseLow : 50 ≤ multiplicityBase s := by unfold multiplicityBase; omega
  have hr0 : r 0 = L := (hrLo _ (by decide) (by omega)).trans h0
  have hr3 : r 3 = p.val.encode.length := (hrLo _ (by decide) (by omega)).trans h3
  have hr7 : r 7 = N := (hrLo _ (by decide) (by omega)).trans h7
  have hsq : N*N ≤ K := by
    have hs := Nat.mul_le_mul hN hN
    have hd := hb.2.1
    omega
  have hsetup := CountingVerifierMachine_private_setupExponent_bounded r K (by omega)
    (by rw [hr0]; have := hb.1; omega) (by rw [hr3]; have := hb.1; omega)
    (by rw [hr7]; omega) (by rwa [hr7])
  let t := setupExponent.eval r
  have tV : StoreValuesLe K t :=
    program_eval_storeValuesLe _ _ (by omega) rV hsetup ⟨trivial,trivial⟩
  have frameT (x : ℕ) (h1 : x ≠ 28) (h2 : x ≠ 15) : t x = r x := by
    change setupExponent.eval r x = r x
    rw [CountingVerifierMachine_private_setupExponent_eq,writeReg_diff _ _ _ _ h2,writeReg_diff _ _ _ _ h1]
  have ht28 : t 28 = N+1 := by
    change setupExponent.eval r 28 = _
    rw [CountingVerifierMachine_private_setupExponent_eq,writeReg_diff _ _ _ _ (by decide : (28:ℕ) ≠ 15),writeReg_same,hr7]
  have ht15 : t 15 = 1 ↔ w.length = N*N := by
    change setupExponent.eval r 15 = 1 ↔ _
    have hl : r 0-2*r 3-1 = w.length := by rw [hr0,hr3,hL]; omega
    rw [CountingVerifierMachine_private_setupExponent_eq,writeReg_same,hl,hr7]
    split <;> simp_all
  have basic (x : ℕ) (hx : x < 11 ∨ 13 < x) (hx' : x ≠ 28) (hx'' : x ≠ 15)
      (hx''' : x < multiplicityBase s) : t x = s x :=
    (frameT x hx' hx'').trans (hrLo x hx hx''')
  have ht7 := basic 7 (by decide) (by decide) (by decide) (by omega)
  have ht9 := basic 9 (by decide) (by decide) (by decide) (by omega)
  have ht10 := basic 10 (by decide) (by decide) (by decide) (by omega)
  have ht22 := basic 22 (by decide) (by decide) (by decide) (by omega)
  have htbase : multiplicityBase t = multiplicityBase s := by simp [multiplicityBase,ht22,ht7]
  have tableA : TableAt t 9 6 A := by
    refine ⟨(basic 6 (by decide) (by decide) (by decide) (by omega)).trans d.tableA.size_eq,?_⟩
    intro i
    have hi : i.val < A.size := i.isLt
    unfold cell
    rw [ht9,basic _ (by omega) (by omega) (by omega) (by unfold multiplicityBase; omega)]
    exact d.tableA.row i
  have tableB : TableAt t 10 7 T := by
    refine ⟨ht7.trans d.tableB.size_eq,?_⟩
    intro i
    have hi : i.val < N := i.isLt
    unfold cell
    rw [ht10,basic _ (by omega) (by omega) (by omega) (by unfold multiplicityBase; omega)]
    exact d.tableB.row i
  have hd : ExponentData t A T v K := by
    refine ⟨tableA,tableB,ht28,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ht9]; omega
    · rw [ht10]; omega
    · rw [ht22]; omega
    · rw [ht9]; have := hb.1; omega
    · rw [ht10]; have := hb.1; omega
    · rw [htbase]; exact hcap
    · intro i hi
      rw [htbase,frameT _ (by omega) (by omega)]
      exact hr.1 i hi
    · intro i _; exact min_le_left _ _
    · exact (Nat.mul_le_mul hN (Nat.mul_le_mul hN (by omega))).trans hb.2.2.2.2
    · exact (Nat.mul_le_mul haL (Nat.mul_le_mul hN (Nat.mul_le_mul hN (by omega)))).trans hb.2.2.2.1
  have hloop := compareAllExponents_correct_bounded hd tV
  have he : countingBackend.eval s = compareAllExponents.eval t := by
    simp [countingBackend,eval_seq,t,r]
  dsimp only
  rw [he]
  refine ⟨hloop.1.trans (and_congr_left' ht15),⟨hr.2.2,hsetup,hloop.2⟩⟩

theorem CountingVerifierMachine_private_tableMarks_at_zero (T : SuccessorTable) : tableMarks T 0 = T.size := by
  simp [tableMarks,followTable,SuccessorTable.State]

theorem CountingVerifierMachine_private_rowMark_zero_ge (v : ℕ → ℕ) (N i : ℕ) (hi : i < N) : v i ≤ rowMark v 0 N := by
  have hh : (i+1)*v i ≤ rowMark v 0 N := by
    unfold rowMark
    have he : rowWeight v 0 i = (i+1)*v i := by simp [rowWeight]
    rw [← he]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (rowWeight v 0 j)) (Finset.mem_range.mpr hi)
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)).trans hh

theorem CountingVerifierMachine_private_countingBackend_verifies (p : PermutationInstance) (w : Bits)
    (s : Store) (d : LoadedPair p.val w s)
    (hV : StoreValuesLe (countingBudget (countingInput (p,w)).length) s) :
    countingBackend.eval s 15 = 1 ↔ verifyCanonical p w = true := by
  let N := p.val.B.size
  let v : ℕ → ℕ := fun i => min (N+1) (fieldPrefix s N i N)
  rw [(CountingVerifierMachine_private_countingBackend_correct_bounded p w s d hV).1,verifyCanonical_correct]
  constructor
  · intro ⟨hlen,hall⟩
    have hz := hall 0 (Nat.zero_le _)
    rw [CountingVerifierMachine_private_tableMarks_at_zero,CountingVerifierMachine_private_tableMarks_at_zero] at hz
    have hsum : rowMark v 0 N ≤ N :=
      (Nat.le_mul_of_pos_left _ p.val.A_pos).trans_eq hz
    have hv (i : ℕ) (hi : i < N) : v i ≤ N := (CountingVerifierMachine_private_rowMark_zero_ge v N i hi).trans hsum
    let a : Histogram N := fun i => ⟨v i.val,Nat.lt_succ_of_le (hv _ i.isLt)⟩
    have he (i : Fin N) : fieldPrefix s N i.val N = (a i).val := by
      have hh := hv i.val i.isLt
      have hn : fieldPrefix s N i.val N ≤ N := by
        change min (N+1) (fieldPrefix s N i.val N) ≤ N at hh
        by_contra ht
        rw [min_eq_left (by omega : N+1 ≤ fieldPrefix s N i.val N)] at hh
        omega
      exact (min_eq_right (by omega : fieldPrefix s N i.val N ≤ N+1)).symm
    have hs : histogramCheck p a = true := by
      simp only [histogramCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
      intro m hm
      rw [← rowMark_eq N v a (fun _ => rfl)]
      exact hall m (Nat.lt_succ_iff.mp hm)
    exact ⟨⟨a,(histogramCheck_correct p a).mp hs⟩,
      code_eq_of_fieldPrefix s w a hlen d.certBits he⟩
  · rintro ⟨a,hcode⟩
    have hlen : w.length = N*N := by rw [← hcode,histogramCode_length]
    have hn := fieldPrefix_eq_of_code s w a.val hlen d.certBits hcode
    have he (i : Fin N) : v i.val = (a.val i).val := by
      change min (N+1) (fieldPrefix s N i.val N) = _
      rw [hn i,min_eq_right (a.val i).isLt.le]
    refine ⟨hlen,?_⟩
    intro m hm
    rw [rowMark_eq N v a.val he]
    have hs := (histogramCheck_correct p a.val).mpr a.property
    simp only [histogramCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
    exact hs m (Nat.lt_succ_of_le hm)

theorem countingVerifier_correct_bounded (p : PermutationInstance) (w : Bits) :
    let bits := countingInput (p,w)
    let σ := bitInputStore bits
    (countingVerifier.eval σ 15 = 1 ↔ verifyCanonical p w = true) ∧
    ProgramBoundedIn (countingBudget bits.length) σ countingVerifier := by
  let bits := countingInput (p,w)
  let L := bits.length
  let B := countingBudget L
  let σ := bitInputStore bits
  let s := decodeTables.eval σ
  have hd := decodeTables_correct_bounded p.val w
  have h := CountingVerifierMachine_private_countingBudget_facts L
  have hb : ProgramBoundedIn B σ decodeTables := programBoundedIn_mono _
    (show tableDecodeBound L ≤ B from h.1) hd.2
  have hB : 1 ≤ B := by unfold B countingBudget; omega
  have hL : bits.length ≤ B := by change L ≤ B; unfold B countingBudget; omega
  have hV : StoreValuesLe B s := program_eval_storeValuesLe _ _ hB
    (storeValuesLe_bitInputStore bits hB hL) hb decodeTables_scanFree
  refine ⟨?_,⟨hb,(CountingVerifierMachine_private_countingBackend_correct_bounded p w s hd.1 hV).2⟩⟩
  simpa only [countingVerifier,eval_seq,s,σ,bits] using CountingVerifierMachine_private_countingBackend_verifies p w s hd.1 hV

noncomputable def countingBudgetPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X + Polynomial.C 256 + (Polynomial.X + 1)^4

theorem countingVerifier_machine_time :
    Nonempty (TM0ComputableInPolyTime countingInput Computability.encodeBool
      (fun pw => verifyCanonical pw.1 pw.2)) := by
  let d := BoundedWhileDecider.ofProgramBoundedIn countingInput countingVerifier 15 countingBudget
    countingBudgetPoly (fun L => by simp [countingBudget,countingBudgetPoly])
    countingVerifier_scanFree (fun pw => (countingVerifier_correct_bounded pw.1 pw.2).2)
  apply TM0ComputableInPolyTime.nonempty_of_boundedWhileDecider d
  intro pw
  exact (countingVerifier_correct_bounded pw.1 pw.2).1.symm

theorem countPermutationQuotients_inSharpP :
    InSharpP PermutationInstance.encode countPermutationQuotients :=
  ⟨Polynomial.X^2,verifyCanonical,countingVerifier_machine_time,verifier_count_eq⟩

theorem corollaryThree_of_source
    (source : SharpPHard NPComplete.SAT.ValidThreeCNF.encode countThreeSAT) :
    SharpPComplete PermutationInstance.encode countPermutationQuotients :=
  ⟨countPermutationQuotients_inSharpP,source.transfer threeSAT_parsimoniousDivision⟩

end ExplicitDivision.Counting


