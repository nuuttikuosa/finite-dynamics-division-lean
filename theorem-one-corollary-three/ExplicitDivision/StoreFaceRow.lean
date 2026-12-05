module

public import Mathlib
public import ExplicitDivision.FaceRowsMachine

/-! Store an already computed face row in the layout consumed by the
verified signed-term compiler. Only the free-axis parity is stored. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def faceDestination (j : ℕ) : Expr :=
  .add (.add (.reg 95) (.mul (.const 4) (.reg 88))) (.const j)

def storeFaceRow : Program :=
  .seq (.assignInd (faceDestination 0) (.reg 69))
    (.seq (.assignInd (faceDestination 1) (.reg 70))
      (.seq (.assignInd (faceDestination 2) (.reg 72))
        (.assignInd (faceDestination 3) (.reg 73))))

theorem storeFaceRow_scanFree : ScanFree storeFaceRow :=
  ⟨trivial,trivial,trivial,trivial⟩

theorem storeFaceRow_correct_bounded (B : ℕ) (s : Store) (x : FaceRow)
    (hbase : 95 < s 95) (hspan : s 95+4*s 88+4 ≤ B)
    (hp : s 69 = x.period) (hf : s 70 = x.free%2)
    (hl : s 72 = x.lower) (hu : s 73 = x.upper) :
    let t := storeFaceRow.eval s
    NatWords t (s 95+4*s 88) x.words ∧
      (∀ r, r < s 95+4*s 88 ∨ s 95+4*s 88+4 ≤ r → t r = s r) ∧
      ProgramBoundedIn B s storeFaceRow := by
  let a := s 95+4*s 88
  have ha : 95 < a := by dsimp [a]; omega
  have haB : a+4 ≤ B := hspan
  let t := writeReg s a x.period
  let u := writeReg t (a+1) (x.free%2)
  let v := writeReg u (a+2) x.lower
  let w := writeReg v (a+3) x.upper
  have ht (r : ℕ) (hr : r < a ∨ a+4 ≤ r) : t r = s r := writeReg_diff _ _ _ _ (by omega)
  have hu' (r : ℕ) (hr : r < a ∨ a+4 ≤ r) : u r = s r :=
    (writeReg_diff _ _ _ _ (by omega)).trans (ht r hr)
  have hv (r : ℕ) (hr : r < a ∨ a+4 ≤ r) : v r = s r :=
    (writeReg_diff _ _ _ _ (by omega)).trans (hu' r hr)
  have hw (r : ℕ) (hr : r < a ∨ a+4 ≤ r) : w r = s r :=
    (writeReg_diff _ _ _ _ (by omega)).trans (hv r hr)
  have haddr (q : Store) (h : ∀ r, r < a ∨ a+4 ≤ r → q r = s r) (j : ℕ) (hj : j < 4) :
      (faceDestination j).eval q = a+j ∧ ExprBoundedIn B q (faceDestination j) := by
    have h95 := h 95 (Or.inl ha)
    have h88 := h 88 (Or.inl (by omega))
    refine ⟨by simp [faceDestination,Expr.eval,h95,h88,a],?_⟩
    change (95 ≤ B ∧ (4 ≤ B ∧ 88 ≤ B ∧ 4*q 88 ≤ B) ∧ q 95+4*q 88 ≤ B) ∧
      j ≤ B ∧ q 95+4*q 88+j ≤ B
    rw [h95,h88]
    dsimp [a] at haB
    omega
  have h₀ := haddr s (fun _ _ => rfl) 0 (by decide)
  have h₁ := haddr t ht 1 (by decide)
  have h₂ := haddr u hu' 2 (by decide)
  have h₃ := haddr v hv 3 (by decide)
  have h0 : (Program.assignInd (faceDestination 0) (.reg 69)).eval s = t := by
    simp [Program.eval,Expr.eval,h₀.1,hp,t]
  have h1 : (Program.assignInd (faceDestination 1) (.reg 70)).eval t = u := by
    simp [Program.eval,Expr.eval,h₁.1,ht 70 (Or.inl (by omega)),hf,u]
  have h2 : (Program.assignInd (faceDestination 2) (.reg 72)).eval u = v := by
    simp [Program.eval,Expr.eval,h₂.1,hu' 72 (Or.inl (by omega)),hl,v]
  have h3 : (Program.assignInd (faceDestination 3) (.reg 73)).eval v = w := by
    simp [Program.eval,Expr.eval,h₃.1,hv 73 (Or.inl (by omega)),hu,w]
  have hW : NatWords w a x.words := by
    intro i hi
    have hi' : i < 4 := by simpa [FaceRow.words] using hi
    interval_cases i <;> simp [FaceRow.words,w,v,u,t,writeReg_diff,
      show a ≠ a+1 by omega,show a ≠ a+2 by omega,show a ≠ a+3 by omega,
      show a+1 ≠ a+2 by omega,show a+1 ≠ a+3 by omega,show a+2 ≠ a+3 by omega]
  simp only [storeFaceRow,eval_seq,programBoundedIn_seq_iff,h0,h1,h2,h3]
  refine ⟨hW,hw,?_,?_,?_,?_⟩
  · exact ⟨h₀.2,show 69 ≤ B by omega,by rw [h₀.1]; omega⟩
  · exact ⟨h₁.2,show 70 ≤ B by omega,by rw [h₁.1]; omega⟩
  · exact ⟨h₂.2,show 72 ≤ B by omega,by rw [h₂.1]; omega⟩
  · exact ⟨h₃.2,show 73 ≤ B by omega,by rw [h₃.1]; omega⟩

end ExplicitDivision.TheoremOne
