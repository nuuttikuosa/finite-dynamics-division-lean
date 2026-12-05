module

public import Mathlib
public import ExplicitDivision.CountingThreeAppendBody

/-! Relocate the CNF input, initialize the occurrence mask, and leave the
first free variable above all source variable indices. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length encodeNat_getElem)

def maskBase (L : ℕ) : ℕ := 2*L+128
def blocksBase (L : ℕ) : ℕ := 3*L+128
def maxCountingPayload (L : ℕ) : ℕ := 64*(L+1)^2
def assembleBase (L : ℕ) : ℕ := blocksBase L+maxCountingPayload L+128
def countingCompilerBudget (L : ℕ) : ℕ := assembleBase L+maxCountingPayload L+L+128

def setupCountingCompiler : Program :=
  .seq (.assign 1 (.add (.reg 0) (.const 100)))
    (.seq (.assign freshReg (.reg 0))
      (.seq (.assign seenBaseReg (.add (.mul (.const 2) (.reg 0)) (.const 128)))
        (.seq (.assign bodyBaseReg (.add (.mul (.const 3) (.reg 0)) (.const 128)))
          (.assign outputCursorReg (.reg seenBaseReg)))))

def zeroSeenMask : Program :=
  .seq (writeUnaryProgAt 0 outputCursorReg 0) (.assign outputCursorReg (.reg bodyBaseReg))

def countingCompilerInit : Program := .seq relocateProg (.seq setupCountingCompiler zeroSeenMask)

theorem countingCompilerInit_scanFree : ScanFree countingCompilerInit := by
  refine ⟨?_,⟨trivial,trivial,trivial,trivial,trivial⟩,
    scanFree_writeUnaryProgAt _ _ _,trivial⟩
  trivial

structure CountingInit (s : Store) (bits : Bits) : Prop where
  inputLen : s 0 = bits.length
  firstFresh : s freshReg = bits.length
  bodyBase : s bodyBaseReg = blocksBase bits.length
  outputCursor : s outputCursorReg = blocksBase bits.length
  seenBase : s seenBaseReg = maskBase bits.length
  seenZero : ∀ i < bits.length, s (s seenBaseReg+i) = 0
  input : GateScanData s bits

theorem countingCompilerInit_correct_bounded (bits : Bits) :
    let s := bitInputStore bits
    let t := countingCompilerInit.eval s
    CountingInit t bits ∧ ProgramBoundedIn (countingCompilerBudget bits.length) s countingCompilerInit := by
  let L := bits.length
  let B := countingCompilerBudget L
  let s := bitInputStore bits
  let v := relocateProg.eval s
  have hh : RelocatePost v bits := relocateProg_correct s bits ⟨rfl,bits_from_bitInputStore bits⟩
  have hv : v 0 = L := hh.1
  have hB : 3*L+130 ≤ B := by unfold B countingCompilerBudget assembleBase blocksBase; omega
  have hb : ProgramBoundedIn B s relocateProg := relocateProg_programBoundedIn s L B rfl
    (by change L+100+L ≤ B; omega)
  let u := setupCountingCompiler.eval v
  have hsetup : u =
      writeReg (writeReg (writeReg (writeReg (writeReg v 1 (L+100)) freshReg L)
        seenBaseReg (maskBase L)) bodyBaseReg (blocksBase L)) outputCursorReg (maskBase L) := by
    simp [u,setupCountingCompiler,eval_seq,eval_assign,Expr.eval,hv,writeReg_diff,maskBase,blocksBase,
      freshReg,seenBaseReg,bodyBaseReg,outputCursorReg]
  have frameU (r : ℕ) (hr : 50 < r) : u r = v r := by
    rw [hsetup]
    simp only [writeReg_diff _ _ _ _ (by change r ≠ 40; omega),
      writeReg_diff _ _ _ _ (by change r ≠ 43; omega),writeReg_diff _ _ _ _ (by change r ≠ 42; omega),
      writeReg_diff _ _ _ _ (by change r ≠ 13; omega),writeReg_diff _ _ _ _ (by omega : r ≠ 1)]
  have hu0 : u 0 = L := by
    simp [hsetup,writeReg_diff,hv,freshReg,seenBaseReg,bodyBaseReg,outputCursorReg]
  have hu1 : u 1 = L+100 := by
    simp [hsetup,writeReg_diff,freshReg,seenBaseReg,bodyBaseReg,outputCursorReg]
  have hu13 : u freshReg = L := by
    simp [hsetup,writeReg_diff,freshReg,seenBaseReg,bodyBaseReg,outputCursorReg]
  have hu43 : u bodyBaseReg = blocksBase L := by simp [hsetup,bodyBaseReg,outputCursorReg,writeReg_diff]
  have hu42 : u seenBaseReg = maskBase L := by simp [hsetup,seenBaseReg,bodyBaseReg,outputCursorReg,writeReg_diff]
  have hu40 : u outputCursorReg = maskBase L := by rw [hsetup,writeReg_same]
  have huBits : BitsFrom u (L+100) bits :=
    bitsFrom_of_eq_on (fun _ _ => frameU _ (by omega)) hh.2.1
  have huB : ProgramBoundedIn B v setupCountingCompiler := by
    simp only [setupCountingCompiler,ProgramBoundedIn,ExprBoundedIn,Expr.eval,eval_assign,
      freshReg,seenBaseReg,bodyBaseReg,outputCursorReg,writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 1),
      writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 13),writeReg_diff _ _ _ _ (by decide : (0:ℕ) ≠ 42),hv]
    omega
  let w := (writeUnaryProgAt 0 outputCursorReg 0).eval u
  have hw := writeUnaryProgAt_correct (base := 0) (c := outputCursorReg) (k := 0)
    (σ := u) (by decide) (by rw [hu40]; change 40 < 0+(2*L+128); omega)
    (by rw [hu40]; unfold maskBase; omega)
  have hwb := writeUnaryProgAt_bounded (base := 0) (c := outputCursorReg) (k := 0)
    (σ := u) (B := B) (by decide) (by rw [hu40]; change 40 < 0+(2*L+128); omega)
    (by rw [hu40]; unfold maskBase; omega) (by change 40 ≤ B; omega)
    (Nat.zero_le _) (by omega) (by rw [hu40,hu0]; unfold maskBase; omega)
  have fW (r : ℕ) (h1 : r ≠ outputCursorReg) (hr : r < maskBase L) : w r = u r :=
    writeUnaryProgAt_frame (base := 0) (c := outputCursorReg) (k := 0)
      (by decide) (by rw [hu40]; change 40 < 0+(2*L+128); omega)
      (by rw [hu40]; unfold maskBase; omega) h1 (Or.inl (by rw [hu40]; omega))
  let t := writeReg w outputCursorReg (w bodyBaseReg)
  have htw (r : ℕ) (hr : r ≠ outputCursorReg) : t r = w r := writeReg_diff _ _ _ _ hr
  have ft (r : ℕ) (h1 : r ≠ outputCursorReg) (hr : r < maskBase L) : t r = u r :=
    (htw _ h1).trans (fW _ h1 hr)
  have ht0 : t 0 = L := (ft _ (by decide) (by unfold maskBase; omega)).trans hu0
  have ht1 : t 1 = L+100 := (ft _ (by decide) (by unfold maskBase; omega)).trans hu1
  have ht13 : t freshReg = L := (ft _ (by decide) (by change 13 < 2*L+128; omega)).trans hu13
  have ht42 : t seenBaseReg = maskBase L := (ft _ (by decide) (by change 42 < 2*L+128; omega)).trans hu42
  have hw43 : w bodyBaseReg = blocksBase L := (fW _ (by decide) (by change 43 < 2*L+128; omega)).trans hu43
  have ht43 : t bodyBaseReg = blocksBase L := (htw _ (by decide)).trans hw43
  have ht40 : t outputCursorReg = blocksBase L := (writeReg_same ..).trans hw43
  have hseen : ∀ i < L, t (maskBase L+i) = 0 := by
    intro i hi
    have hz : BitsFrom w (maskBase L) (encodeNat L) := by simpa only [hu0,hu40,Nat.zero_add] using hw.2.1
    have hz' := hz i (by rw [encodeNat_length]; omega)
    rw [encodeNat_getElem] at hz'
    rw [htw _ (by change 2*L+128+i ≠ 40; omega)]
    simpa [show i ≠ L by omega] using hz'
  have hex : countingCompilerInit.eval s = t := by
    simp [countingCompilerInit,zeroSeenMask,eval_seq,eval_assign,Expr.eval,u,v,w,t]
  dsimp only
  rw [hex]
  refine ⟨⟨ht0,ht13,ht43,ht40,ht42,?_,?_⟩,⟨hb,huB,hwb,?_⟩⟩
  · intro j hj
    rw [ht42]
    exact hseen j hj
  · refine ⟨by omega,?_,?_,?_⟩
    · rw [ht1,ht42]
      unfold maskBase
      omega
    · rw [ht42,ht0,ht40]
      unfold maskBase blocksBase
      omega
    · rw [ht1]
      apply bitsFrom_of_eq_on (hb := huBits)
      intro i hi
      exact ft _ (by change L+100+i ≠ 40; omega) (by unfold maskBase; omega)
  · exact ⟨show outputCursorReg ≤ B by change 40 ≤ B; omega,show bodyBaseReg ≤ B by change 43 ≤ B; omega⟩

end ExplicitDivision.Counting


