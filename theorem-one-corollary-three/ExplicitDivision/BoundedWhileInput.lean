module

public import Mathlib
public import NPComplete.RAMToTM.ThreeSat.Pipeline.ThreeSatDecodeBounds
public import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Read the standard NPComplete 3-CNF header and preserve the encoded clauses
for the rest of the finite-dynamics reduction. -/

@[expose] public section

namespace ExplicitDivision.BoundedWhileInput

open NPComplete.BoundedWhile
open NPComplete.BitEncoding
open NPComplete.RAMToTM
open NPComplete.SAT

def inputBase (length : ℕ) : ℕ := length + relocateControlGap

def inputBound (length : ℕ) : ℕ := 2 * length + relocateControlGap + 8

def initCursor : Program := .assign 1 (.add (.reg 0) (.const relocateControlGap))

def decodeHeader : Program := decodeThreeCNFHeaderProgAt 1 2 3 4 (.reg 0) (.reg 0)

def inputProgram : Program := .seq relocateProg (.seq initCursor decodeHeader)

def setupStore (f : ValidThreeCNF) : Store :=
  initCursor.eval (relocateProg.eval (bitInputStore f.encode))

def clauseBits (f : ValidThreeCNF) : Bits := f.val.clauses.flatMap encodeThreeClause

def clauseStart (f : ValidThreeCNF) : ℕ :=
  inputBase f.encode.length + f.val.numVars + 1 + f.val.clauses.length + 1

theorem BoundedWhileInput_private_input_split (f : ValidThreeCNF) :
    f.encode = (encodeNat f.val.numVars ++ encodeNat f.val.clauses.length) ++ clauseBits f := by
  simp [ValidThreeCNF.encode_eq, encodeThreeCNF_eq, clauseBits, List.append_assoc]

theorem BoundedWhileInput_private_setup_correct (f : ValidThreeCNF) :
    setupStore f 0 = f.encode.length ∧
    setupStore f 1 = inputBase f.encode.length ∧
    BitsFrom (setupStore f) (inputBase f.encode.length) f.encode := by
  have h := relocateProg_correct (bitInputStore f.encode) f.encode
    ⟨rfl, bits_from_bitInputStore f.encode⟩
  have hbase : 1 < inputBase f.encode.length := by
    simp [inputBase, relocateControlGap]
  refine ⟨?_, ?_, ?_⟩
  · simpa [setupStore, initCursor, eval_assign, Expr.eval, writeReg_diff] using h.1
  · simp [setupStore, initCursor, eval_assign, Expr.eval, h.1, inputBase]
  · apply bitsFrom_of_eq_on (hb := h.2.1)
    intro k _
    have haddr : f.encode.length + relocateControlGap + k ≠ 1 := by
      unfold inputBase at hbase
      omega
    unfold setupStore initCursor
    rw [eval_assign, writeReg_diff _ _ _ _ haddr]

theorem inputProgram_correct (f : ValidThreeCNF) :
    let τ := inputProgram.eval (bitInputStore f.encode)
    τ 0 = f.encode.length ∧ τ 2 = f.val.numVars ∧ τ 3 = f.val.clauses.length ∧
      τ 1 = clauseStart f ∧ BitsFrom τ (clauseStart f) (clauseBits f) := by
  rcases BoundedWhileInput_private_setup_correct f with ⟨h0, h1, hbits⟩
  have hsplit : BitsFrom (setupStore f) (inputBase f.encode.length)
      ((encodeNat f.val.numVars ++ encodeNat f.val.clauses.length) ++ clauseBits f) :=
    (BoundedWhileInput_private_input_split f) ▸ hbits
  have h := bitsFrom_append _ _ _ _ hsplit
  have hlen : (encodeNat f.val.numVars ++ encodeNat f.val.clauses.length).length =
      f.val.numVars + 1 + (f.val.clauses.length + 1) := by simp [encodeNat_length]
  have hbase : 4 < inputBase f.encode.length := by simp [inputBase, relocateControlGap]
  have hstable : BoundExprStable (.reg 0) 0 f.encode.length (setupStore f) :=
    fun s hs => hs.trans h0
  have hd := decodeThreeCNFHeaderProgAt_correct 1 2 3 4
    f.encode.length f.encode.length (inputBase f.encode.length)
    f.val.numVars f.val.clauses.length (setupStore f) (.reg 0) (.reg 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) hbase hstable hstable
    (encodeThreeCNF_numVars_succ_le f.val) (encodeThreeCNF_clauseCount_succ_le f.val)
    h1 h.1
  have heval : inputProgram.eval (bitInputStore f.encode) = decodeHeader.eval (setupStore f) := by
    simp only [inputProgram, setupStore, eval_seq]
  dsimp only
  rw [heval]
  refine ⟨?_, hd.1, hd.2.1, hd.2.2, ?_⟩
  · rw [decodeHeader, decodeThreeCNFHeaderProgAt_frame _ _ _ _ _ _ _
      _ (by decide) (by decide) (by decide) (by decide), h0]
  · have hs : clauseStart f = inputBase f.encode.length +
        (encodeNat f.val.numVars ++ encodeNat f.val.clauses.length).length := by
      rw [hlen]
      unfold clauseStart
      omega
    rw [hs]
    apply bitsFrom_of_eq_on (hb := h.2)
    intro k _
    unfold decodeHeader
    apply decodeThreeCNFHeaderProgAt_frame <;> omega

theorem inputProgram_bounded (f : ValidThreeCNF) :
    ProgramBoundedIn (inputBound f.encode.length) (bitInputStore f.encode) inputProgram := by
  rcases BoundedWhileInput_private_setup_correct f with ⟨h0, h1, hbits⟩
  have hsplit : BitsFrom (setupStore f) (inputBase f.encode.length)
      ((encodeNat f.val.numVars ++ encodeNat f.val.clauses.length) ++ clauseBits f) :=
    (BoundedWhileInput_private_input_split f) ▸ hbits
  have h := (bitsFrom_append _ _ _ _ hsplit).1
  have hbase : 4 < inputBase f.encode.length := by simp [inputBase, relocateControlGap]
  have hsum := encodeThreeCNF_numVars_add_clauses_length_le f.val
  change f.val.numVars + f.val.clauses.length ≤ f.encode.length at hsum
  unfold inputProgram
  refine ⟨relocateProg_programBoundedIn _ _ _ rfl (by change f.encode.length + relocateControlGap + f.encode.length ≤ _; unfold inputBound; omega), ?_, ?_⟩
  · have hn := (relocateProg_final_state (bitInputStore f.encode) f.encode
      ⟨rfl, bits_from_bitInputStore f.encode⟩).1
    simp [initCursor, ProgramBoundedIn, ExprBoundedIn, Expr.eval, hn,
      inputBound, relocateControlGap]
    omega
  · exact decodeThreeCNFHeaderProgAt_programBoundedIn 1 2 3 4
      (inputBound f.encode.length) f.encode.length (inputBase f.encode.length)
      f.val.numVars f.val.clauses.length (setupStore f)
      (by unfold inputBound relocateControlGap; omega) (by decide)
      ⟨by omega, by omega, by omega, hbase⟩ (by decide)
      h0 h1 h (encodeThreeCNF_numVars_succ_le f.val)
      (by unfold inputBound inputBase; omega) (by unfold inputBound inputBase; omega)

theorem inputProgram_resources :
    ∃ c bit_c : ℕ,
      (∀ f : ValidThreeCNF, inputProgram.cost (bitInputStore f.encode) ≤
        c * (f.encode.length + 1) ^ c) ∧
      (∀ f : ValidThreeCNF, ∃ W, W ≤ bit_c * (f.encode.length + 1) ^ bit_c ∧
        CompiledOperandBound inputProgram f.encode W) := by
  apply exists_resources_of_programBoundedIn ValidThreeCNF.encode inputProgram inputBound
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (relocateControlGap + 8))
  · intro length
    simp [inputBound, Nat.add_assoc]
  · simp [inputProgram, initCursor, decodeHeader, relocateProg, relocateSetup, relocateStep,
      relocateCtlAssign, decodeThreeCNFHeaderProgAt, decodeUnaryProgAt, decodeUnaryStep, ScanFree]
  · exact inputProgram_bounded

end ExplicitDivision.BoundedWhileInput

