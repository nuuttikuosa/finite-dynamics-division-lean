module

public import Mathlib
public import ExplicitDivision.CountingThreeGateStep

/-! Append all gates for one clause, keeping a Boolean occurrence mask for
the original variable indices. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

def gatePayload (k : ℕ) : List Literal → Bits
  | [] => []
  | l::ls => rowGate k l ++ gatePayload (k+1) ls

theorem clauseLadder_payload (k : ℕ) (ls : List Literal) :
    (clauseLadder k ls).flatMap encodeThreeClause =
      gatePayload k ls ++ encodeThreeClause (forceBit (.pos (k+ls.length))) := by
  induction ls generalizing k with
  | nil => simp [clauseLadder,gatePayload]
  | cons l ls ih =>
    simp [clauseLadder,gatePayload,rowGate,ih,Nat.add_assoc,Nat.add_comm 1,List.append_assoc]

def IteratesBounded (B : ℕ) (body : Program) (s : Store) (n : ℕ) : Prop :=
  ∀ j < n, ProgramBoundedIn B (loopEval body j s) body

theorem iteratesBounded_cons {B : ℕ} {body : Program} {s : Store} {n : ℕ}
    (h : ProgramBoundedIn B s body) (ht : IteratesBounded B body (body.eval s) n) :
    IteratesBounded B body s (n+1) := by
  intro j hj
  cases j with
  | zero => simpa
  | succ j => rw [loopEval_succ]; exact ht j (by omega)

structure GateLoopOutput (s t : Store) (ls : List Literal) (tail : Bits) : Prop where
  inputCursor : t 1 = s 1+(ls.flatMap encodeLiteral).length
  fresh : t freshReg = s freshReg+ls.length
  out : t outputCursorReg = s outputCursorReg+(gatePayload (s freshReg) ls).length ∧
    BitsFrom t (s outputCursorReg) (gatePayload (s freshReg) ls)
  seen : ∀ i < s 0, t (s seenBaseReg+i) =
    if ls.any (fun l => l.var == i) then 1 else s (s seenBaseReg+i)
  data : GateScanData t tail
  frame : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ freshReg → r ≠ nextFreshReg →
    r ≠ outputCursorReg → (r < s seenBaseReg ∨ s seenBaseReg+s 0 ≤ r) →
    (r < s outputCursorReg ∨ s outputCursorReg+(gatePayload (s freshReg) ls).length ≤ r) → t r = s r

theorem writeGateLoop_correct_bounded (s : Store) (B : ℕ) (ls : List Literal) (tail : Bits)
    (d : GateScanData s ((ls.flatMap encodeLiteral) ++ tail))
    (hl : ∀ l ∈ ls, l.var < s 0)
    (hcap : s outputCursorReg+(gatePayload (s freshReg) ls).length ≤ B)
    (hfresh : s freshReg+ls.length ≤ B) :
    GateLoopOutput s (loopEval loadAndWriteGate ls.length s) ls tail ∧
      IteratesBounded B loadAndWriteGate s ls.length := by
  induction ls generalizing s with
  | nil =>
    simp only [List.length_nil,loopEval_zero]
    refine ⟨⟨by simp,by simp,⟨by simp [gatePayload],bitsFrom_nil _ _⟩,
      ?_,?_,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩,?_⟩
    · simp
    · simpa using d
    · intro _ h; omega
  | cons l ls ih =>
    have hd : GateScanData s (encodeLiteral l ++ (ls.flatMap encodeLiteral ++ tail)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using d
    have H := loadAndWriteGate_correct_bounded s B l (ls.flatMap encodeLiteral ++ tail) hd
      (hl l (by simp)) (by simp only [gatePayload,List.length_append] at hcap; omega)
      (by simp only [List.length_cons] at hfresh; omega)
    let u := loadAndWriteGate.eval s
    have h := H.1
    have hf (r : ℕ) (hr : r = 0 ∨ r = seenBaseReg) : u r = s r := by
      rcases hr with rfl | rfl
      · exact h.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by have := d.inputLo; have := d.inputHi; omega)
          (Or.inl (by have := d.inputLo; have := d.inputHi; have := d.outputLo; omega))
      · have hb : 50 < s seenBaseReg := by have := d.inputLo; have := d.inputHi; omega
        have hpos : 0 < s 0 := by have := hl l (by simp); omega
        by_cases h0 : l.var = 0
        · have hs : s seenBaseReg = s seenBaseReg + l.var := by omega
          -- Index zero can live at the start of the mask, while the
          -- register holding that address is a separate low cell.
          exact h.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by change 42 ≠ s seenBaseReg+l.var; omega)
            (Or.inl (by have := d.outputLo; change 42 < _; omega))
        · exact h.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by change 42 ≠ s seenBaseReg+l.var; omega)
            (Or.inl (by have := d.outputLo; change 42 < _; omega))
    have hu0 := hf 0 (Or.inl rfl)
    have huB := hf seenBaseReg (Or.inr rfl)
    have huF : u freshReg = s freshReg+1 := h.fresh
    have huO : u outputCursorReg = s outputCursorReg+(rowGate (s freshReg) l).length := h.out.1
    have ha := ih u h.data (fun v hv => hu0 ▸ hl v (by simp [hv])) (by
      rw [huO,huF]; simpa [gatePayload,List.length_append,Nat.add_assoc] using hcap) (by
      rw [huF]; simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hfresh)
    let t := loopEval loadAndWriteGate ls.length u
    have hI : t 1 = u 1+(ls.flatMap encodeLiteral).length := ha.1.inputCursor
    have hfreshT : t freshReg = u freshReg+ls.length := ha.1.fresh
    have htO : t outputCursorReg = u outputCursorReg+(gatePayload (u freshReg) ls).length := ha.1.out.1
    have hframe (r : ℕ) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) (h13 : r ≠ freshReg)
        (h14 : r ≠ nextFreshReg) (h40 : r ≠ outputCursorReg)
        (hb : r < s seenBaseReg ∨ s seenBaseReg+s 0 ≤ r)
        (hout : r < s outputCursorReg ∨
          s outputCursorReg+(gatePayload (s freshReg) (l::ls)).length ≤ r) : t r = s r := by
      have hex : (gatePayload (s freshReg) (l::ls)).length =
          (rowGate (s freshReg) l).length+(gatePayload (u freshReg) ls).length := by
        simp [gatePayload,huF]
      rw [hex] at hout
      exact (ha.1.frame _ h1 h2 h3 h4 h13 h14 h40 (by rwa [huB,hu0])
        (by rw [huO]; omega)).trans
        (h.frame _ h1 h2 h3 h4 h13 h14 h40 (by have := hl l (by simp); omega) (by omega))
    rw [List.length_cons,loopEval_succ]
    change GateLoopOutput s t (l::ls) tail ∧ IteratesBounded B loadAndWriteGate s (ls.length+1)
    refine ⟨⟨?_,?_,⟨?_,?_⟩,?_,ha.1.data,hframe⟩,iteratesBounded_cons H.2 ha.2⟩
    · have hU : u 1 = s 1+(encodeLiteral l).length := h.inputCursor
      simpa only [hU,List.flatMap_cons,List.length_append,Nat.add_assoc] using hI
    · rw [hfreshT,huF,List.length_cons]
      omega
    · simpa [gatePayload,List.length_append,huO,huF,Nat.add_assoc] using htO
    · have hp : BitsFrom t (s outputCursorReg) (rowGate (s freshReg) l) := by
        apply bitsFrom_of_eq_on (hb := h.out.2)
        intro i hi
        have hLo : 50 < s outputCursorReg := by have := d.inputLo; have := d.inputHi; have := d.outputLo; omega
        exact ha.1.frame _ (by omega) (by omega) (by omega) (by omega)
          (by change _ ≠ 13; omega) (by change _ ≠ 14; omega) (by change _ ≠ 40; omega)
          (Or.inr (by rw [huB,hu0]; have := d.outputLo; omega))
          (Or.inl (by rw [huO]; omega))
      have hd' : BitsFrom t (s outputCursorReg+(rowGate (s freshReg) l).length)
          (gatePayload (s freshReg+1) ls) := by
        simpa [huO,huF] using ha.1.out.2
      exact hp.append hd'
    · intro i hi
      have hu := ha.1.seen i (by rwa [hu0])
      have hmark : u (s seenBaseReg+i) = if i = l.var then 1 else s (s seenBaseReg+i) :=
        h.seen i hi
      rw [huB,hmark] at hu
      by_cases hh : ls.any (fun v => v.var == i) = true
      · simpa [List.any_cons,hh] using hu
      · have hh' : ls.any (fun v => v.var == i) = false := Bool.eq_false_iff.mpr hh
        by_cases he : i = l.var
        · subst i
          simp only [List.any_cons,beq_self_eq_true,Bool.true_or,ite_true] at ⊢
          simpa only [hh',Bool.false_eq_true,ite_false,ite_true] using hu
        · have hv : (l.var == i) = false := Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h).symm)
          simp only [List.any_cons,hv,hh',Bool.false_or,Bool.false_eq_true,ite_false]
          simpa only [hh',Bool.false_eq_true,ite_false,ite_eq_right he] using hu

end ExplicitDivision.Counting




