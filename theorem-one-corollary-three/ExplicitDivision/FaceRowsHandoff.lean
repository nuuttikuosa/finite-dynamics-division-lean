module

public import Mathlib
public import ExplicitDivision.FaceCatalog
public import ExplicitDivision.FaceRowsToBits

/-! Publish the completed row buffer in the two registers that the signed
term compiler reads. This changes neither row contents nor divisor data. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def handoffFaceRows : Program :=
  .seq (.assign 92 (.reg 95)) (.assign 94 (.reg 48))

theorem handoffFaceRows_scanFree : ScanFree handoffFaceRows := ⟨trivial,trivial⟩

theorem handoffFaceRows_correct_bounded (B : ℕ) (s : Store) (xs : List FaceRow)
    (hB : 95 ≤ B) (hBase : 95 < s 95) (hCount : s 48 = xs.length)
    (hData : FaceRowData s (s 95) xs) :
    let t := handoffFaceRows.eval s
    (t 92 = s 95 ∧ t 94 = xs.length ∧ FaceRowData t (t 92) xs ∧
      ∀ r, r ≠ 92 → r ≠ 94 → t r = s r) ∧ ProgramBoundedIn B s handoffFaceRows := by
  let t := handoffFaceRows.eval s
  have he : t = writeReg (writeReg s 92 (s 95)) 94 (s 48) := by
    simp [t,handoffFaceRows,eval_seq,eval_assign,Expr.eval,writeReg_diff]
  have hFrame (r : ℕ) (h92 : r ≠ 92) (h94 : r ≠ 94) : t r = s r := by
    rw [he,writeReg_diff _ _ _ _ h94,writeReg_diff _ _ _ _ h92]
  have ht92 : t 92 = s 95 := by rw [he,writeReg_diff _ _ _ _ (by decide),writeReg_same]
  have ht94 : t 94 = xs.length := by rw [he,writeReg_same,hCount]
  have hRows : FaceRowData t (t 92) xs := by
    rw [ht92]
    intro i hi
    exact (hData i hi).frame fun j hj => hFrame _ (by omega) (by omega)
  exact ⟨⟨ht92,ht94,hRows,hFrame⟩,
    ⟨⟨show 92 ≤ B by omega,hB⟩,⟨show 94 ≤ B by omega,show 48 ≤ B by omega⟩⟩⟩

end ExplicitDivision.TheoremOne
