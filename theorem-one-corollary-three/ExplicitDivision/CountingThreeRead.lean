module

public import Mathlib
public import ExplicitDivision.CountingThreeEmitLiterals
public import NPComplete.RAMToTM.Generic.Relocate

/-! Read the arbitrary-width CNF bit encoding used by the verified tableau
producer. Both readers leave the encoded input region unchanged. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length encodeList)

abbrev readCNFNat (r : ℕ) : Program := readUnaryProgAt 1 r 4 0

abbrev readCNFLiteral : Program := decodeLiteralValueProgramAt 1 2 3 4 0

theorem readCNFNat_scanFree (r : ℕ) : ScanFree (readCNFNat r) :=
  scanFree_readUnaryProgAt _ _ _ _

theorem readCNFLiteral_scanFree : ScanFree readCNFLiteral :=
  scanFree_decodeLiteralValueProgramAt _ _ _ _ _

theorem encodeCountingLiteral_length (l : Literal) : (encodeLiteral l).length = l.var+2 := by
  cases l <;> simp [encodeLiteral,Literal.var,encodeNat_length] <;> omega

theorem readCNFNat_correct_bounded (s : Store) (r n B : ℕ) (bs : Bits)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr4 : r ≠ 4) (hlo : max r 4 < s 1)
    (hbits : BitsFrom s (s 1) (encodeNat n ++ bs)) (hfuel : n+1 ≤ s 0)
    (hcap : s 1+n+2 ≤ B) :
    let t := (readCNFNat r).eval s
    t 1 = s 1+(encodeNat n).length ∧ t r = n ∧ BitsFrom t (t 1) bs ∧
      (∀ j, j ≠ 1 → j ≠ r → j ≠ 4 → t j = s j) ∧ ProgramBoundedIn B s (readCNFNat r) := by
  let t := (readCNFNat r).eval s
  have hc := readUnaryProgAt_correct (c := 1) (k := r) (d := 4) (lr := 0)
    (hcb := show 1 < s 1 by omega) (by omega) (by omega) hr1.symm (by decide) hr4 hr0.symm
    (by decide) rfl hfuel hbits
  have hf (j : ℕ) (h1 : j ≠ 1) (h2 : j ≠ r) (h4 : j ≠ 4) : t j = s j :=
    readUnaryProgAt_frame _ _ _ _ _ _ h1 h2 h4
  have ht1 : t 1 = s 1+(encodeNat n).length := by simpa [encodeNat_length,Nat.add_assoc] using hc.1
  refine ⟨ht1,hc.2.1,?_,hf,readUnaryProgAt_bounded (by omega) (by omega) (by omega)
    hr1.symm (by decide) hr4 rfl hbits (Nat.zero_le _) hcap⟩
  change BitsFrom t (t 1) bs
  rw [ht1]
  exact bitsFrom_of_eq_on (fun i _ => hf _ (by omega) (by omega) (by omega))
    (bitsFrom_append _ _ _ _ hbits).2

theorem readCNFLiteral_correct_bounded (s : Store) (l : Literal) (B : ℕ) (bs : Bits)
    (hlo : 4 < s 1) (hbits : BitsFrom s (s 1) (encodeLiteral l ++ bs))
    (hfuel : l.var+1 ≤ s 0) (hcap : s 1+l.var+3 ≤ B) :
    let t := readCNFLiteral.eval s
    t 1 = s 1+(encodeLiteral l).length ∧ t 2 = literalPolarity l ∧ t 3 = l.var ∧
      BitsFrom t (t 1) bs ∧
      (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 4 → t j = s j) ∧
      ProgramBoundedIn B s readCNFLiteral := by
  have hr := decodeLiteralValueProgramAt_correct 1 2 3 4 0 (s 0) (s 1) l bs s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) hlo hfuel rfl rfl hbits
  have ht1 : readCNFLiteral.eval s 1 = s 1+(encodeLiteral l).length := by
    simpa [encodeCountingLiteral_length,Nat.add_assoc] using hr.1
  have hp : readCNFLiteral.eval s 2 = literalPolarity l := by
    cases l <;> exact hr.2.1
  refine ⟨ht1,hp,hr.2.2.1,?_,hr.2.2.2.2,
    decodeLiteralValueProgramAt_bounded (by omega) (by omega) (by omega) hlo
      (by decide) (by decide) (by decide) (by decide) rfl hbits (Nat.zero_le _) hcap⟩
  rw [ht1]
  exact (decodeLiteralValueProgramAt_frame_rest 1 2 3 4 0 (s 1) l bs s
    (by omega) (by omega) (by omega) hlo hbits).2

theorem encodeCNF_split (φ : CNF) :
    encodeCNF φ = encodeNat φ.clauses.length ++ φ.clauses.flatMap encodeClause := by
  simp [encodeCNF,encodeList,List.flatMap]

theorem encodeClause_split (c : Clause) :
    encodeClause c = encodeNat c.lits.length ++ c.lits.flatMap encodeLiteral := by
  simp [encodeClause,encodeList,List.flatMap]

end ExplicitDivision.Counting



