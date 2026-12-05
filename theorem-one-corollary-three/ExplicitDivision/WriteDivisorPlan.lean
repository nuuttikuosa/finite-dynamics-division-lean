module

public import Mathlib
public import ExplicitDivision.DivisorPaletteSpec

/-! Start the divisor with the marker cycle, then write one cycle for
each computed prime group. The result uses the two inputs of GridPlanToBits. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def startDivisorWrites : Program :=
  .seq (.assign 79 (.reg 61)) (.seq (.assign 80 (.reg 45)) (.assign 67 (.const 2)))

def writeDivisorPlan : Program :=
  .seq startDivisorWrites (.seq appendDivisorCycle writeAxisCycles)

theorem writeDivisorPlan_scanFree : ScanFree writeDivisorPlan :=
  ⟨⟨trivial,trivial,trivial⟩,appendDivisorCycle_scanFree,writeAxisCycles_scanFree⟩

theorem writeDivisorPlan_correct_bounded (B : ℕ) (s : Store) (gs : List (List ℕ))
    (hs : StoreValuesLe B s) (hbase : planScratchEnd < s 83) (ha : planScratchEnd < s 61)
    (hn : s 82 = gs.length) (hsep : s 61+(gs.length+1) ≤ s 45)
    (hcap : s 45+2*(gs.length+1) ≤ B)
    (hPrime : ∀ i (hi : i < gs.length),
      gs[i].length = (if i+1 = gs.length then 3 else s 84) ∧
      s 83 + s 84*i + gs[i].length ≤ s 61 ∧
      NatWords s (s 83+s 84*i) gs[i] ∧ (∀ x ∈ gs[i], 0 < x) ∧ gs[i].prod ≤ B) :
    let t := writeDivisorPlan.eval s
    (CyclesAt t (s 61) (s 45) (2 :: gs.map List.prod) ∧
      (∀ r, AxisCycleKeeps r → r ≠ 81 →
        (r < s 61 ∨ s 61+gs.length+1 ≤ r) → (r < s 45 ∨ s 45+2*(gs.length+1) ≤ r) → t r = s r)) ∧
    ProgramBoundedIn B s writeDivisorPlan := by
  have ha0 : 95 < s 61 := ha
  have hb0 : 95 < s 45 := by omega
  have hB : 95 ≤ B := by omega
  let t := startDivisorWrites.eval s
  have ht79 : t 79 = s 61 := by
    simp [t,startDivisorWrites,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have ht80 : t 80 = s 45 := by
    simp [t,startDivisorWrites,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have ht67 : t 67 = 2 := by simp [t,startDivisorWrites,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have htF (r : ℕ) (h1 : r ≠ 67) (h2 : r ≠ 79) (h3 : r ≠ 80) : t r = s r := by
    simp [t,startDivisorWrites,eval_seq,eval_assign,Expr.eval,writeReg_diff,h1,h2,h3]
  have htB : ProgramBoundedIn B s startDivisorWrites := by
    bounded_simp [startDivisorWrites]
    omega
  have htS := program_eval_storeValuesLe s startDivisorWrites (by omega) hs htB
    (by exact ⟨trivial,trivial,trivial⟩)
  let u := appendDivisorCycle.eval t
  obtain ⟨⟨huAddr1,huAddr2,huHead1,huHead2,huHead3,huFrame⟩,huB⟩ :=
    appendDivisorCycle_correct_bounded B t htS (by omega) (by omega) (by omega)
  have hu79 : u 79 = s 61+1 := by simpa only [ht79] using huAddr1
  have hu80 : u 80 = s 45+2 := by simpa only [ht80] using huAddr2
  have huF (r : ℕ) (h1 : r ≠ 67) (h2 : r ≠ 79) (h3 : r ≠ 80)
      (h4 : r ≠ s 61) (h5 : r ≠ s 45) (h6 : r ≠ s 45+1) : u r = s r := by
    exact (huFrame r h2 h3 (by omega) (by omega) (by omega)).trans (htF r h1 h2 h3)
  have hu83 : u 83 = s 83 := huF _ (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have hu84 : u 84 = s 84 := huF _ (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have hu82 : u 82 = gs.length :=
    (huF _ (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)).trans hn
  have huS := program_eval_storeValuesLe t appendDivisorCycle (by omega) htS huB appendDivisorCycle_scanFree
  have hPrime' (i : ℕ) (hi : i < gs.length) :
      gs[i].length = (if i+1 = gs.length then 3 else u 84) ∧
      u 83+u 84*i+gs[i].length ≤ u 79 ∧ NatWords u (u 83+u 84*i) gs[i] ∧
      (∀ x ∈ gs[i], 0 < x) ∧ gs[i].prod ≤ B := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := hPrime i hi
    rw [hu83,hu84,hu79]
    refine ⟨h0, by omega, h2.frame ?_, h3, h4⟩
    intro j hj
    have h95 : 95 < s 83 := hbase
    exact huF _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let v := writeAxisCycles.eval u
  obtain ⟨⟨hv,hvf⟩,hvB⟩ := writeAxisCycles_correct_bounded B u gs huS
    (by rwa [hu83]) (by omega) hu82 (by omega) (by omega) hPrime'
  change CyclesAt v (u 79) (u 80) (gs.map List.prod) at hv
  rw [hu79,hu80] at hv
  have frame (r : ℕ) (hr : AxisCycleKeeps r) (hr' : r ≠ 81)
      (ha' : r < s 61+1 ∨ s 61+1+gs.length ≤ r)
      (hb' : r < s 45+2 ∨ s 45+2+2*gs.length ≤ r) : v r = u r :=
    hvf r hr hr' (by rwa [hu79]) (by rwa [hu80])
  simp only [writeDivisorPlan,eval_seq,programBoundedIn_seq_iff]
  refine ⟨⟨cyclesAt_cons ?_ ?_ ?_ hv, ?_⟩,htB,huB,hvB⟩
  · have hh : u (s 61) = 2 := by simpa only [ht79,ht67] using huHead1
    exact (frame _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
      (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hh
  · have hh : u (s 45) = 2 := by simpa only [ht80,ht67] using huHead2
    exact (frame _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
      (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans hh
  · have hh : u (s 45+1) = 1 := by simpa only [ht80] using huHead3
    exact (frame _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
      (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans hh
  · intro r hr hr' h1 h2
    have hp : r ≠ s 61 := by rcases h1 with h|h <;> omega
    have hq : r ≠ s 45 := by rcases h2 with h|h <;> omega
    have hq' : r ≠ s 45+1 := by rcases h2 with h|h <;> omega
    exact (frame r hr hr' (by rcases h1 with h|h <;> omega) (by rcases h2 with h|h <;> omega)).trans
      (huF r hr.1.2.2.1 hr.2.1 hr.2.2 hp hq hq')

end ExplicitDivision.TheoremOne
