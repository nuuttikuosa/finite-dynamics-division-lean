module

public import Mathlib
public import ExplicitDivision.ExpandCycles

/-! Relate the row-stream specification to the existing successor tables;
the equality observes the exact state labelling. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section33

theorem cycleRows_offset (start d : ℕ) :
    cycleRows start d = (cycleRows 0 d).map (start+·) := by
  simp only [cycleRows, List.map_ofFn]
  congr
  funext i
  split <;> simp_all [Nat.add_assoc]

theorem CycleRowsSpec_private_rotate_value {d : ℕ} (a : Fin d) :
    (finRotate d a).val = (a.val+1) % d := by
  cases d
  · exact Fin.elim0 a
  · simp [Fin.add_def, Nat.add_mod_mod]

theorem writeCycles_entry_after_first (d : ℕ) (ds : List ℕ) (i : Fin ds.sum) :
    (writeCycles (d::ds)).rows[d+i.val]'(by
      rw [writeCycles_length, List.sum_cons]; omega) =
        d+(writeCycles ds).rows[i.val]'(by rw [writeCycles_length]; exact i.isLt) := by
  let k := finSumFinEquiv (m := d) (n := ds.sum) (Sum.inr i)
  have he : k.val = d+i.val := rfl
  change (writeCycles (d::ds)).rows[k.val]'(by rw [he, writeCycles_length, List.sum_cons]; omega) = _
  rw [writeCycles_entry (d::ds) k, writeCycles_entry ds i]
  change ((finSumFinEquiv.symm.trans ((finRotate d).sumCongr (blockNext ds))).trans
      finSumFinEquiv k).val = _
  simp [k, finSumFinEquiv, Nat.add_comm]

theorem CycleRowsSpec_private_writeCycles_cons_rows (d : ℕ) (ds : List ℕ) :
    (writeCycles (d :: ds)).rows =
      cycleRows 0 d ++ (writeCycles ds).rows.map (d+·) := by
  apply List.ext_getElem
  · simp [writeCycles_length]
  intro i hi hj
  by_cases h : i < d
  · have hh : i < (cycleRows 0 d).length := by simpa
    rw [List.getElem_append_left hh]
    have he := writeCycles_entry_at_offset d ds ⟨i, h⟩
    rw [CycleRowsSpec_private_rotate_value] at he
    rw [he]
    simp only [cycleRows, List.getElem_ofFn, Nat.zero_add]
    by_cases hz : i+1 = d
    · simp [hz]
    · simp [hz, Nat.mod_eq_of_lt (by omega : i+1 < d)]
  · have ht : i-d < ds.sum := by simp [writeCycles_length] at hi; omega
    have hh := writeCycles_entry_after_first d ds ⟨i-d, ht⟩
    have he : d+(i-d) = i := by omega
    change (writeCycles (d::ds)).rows[d+(i-d)]'(_) = _ at hh
    rw [List.getElem_append_right (by simpa only [cycleRows_length] using Nat.le_of_not_gt h)]
    simpa only [cycleRows_length, List.getElem_map, he] using hh

theorem rowsFrom_eq_writeCycles (start : ℕ) (ds : List ℕ) :
    rowsFrom start ds = (writeCycles ds).rows.map (start+·) := by
  induction ds generalizing start with
  | nil => simp [rowsFrom, writeCycles]
  | cons d ds ih =>
    rw [rowsFrom, CycleRowsSpec_private_writeCycles_cons_rows, List.map_append, cycleRows_offset, ih, List.map_map]
    congr
    funext j
    simp [Function.comp_def, Nat.add_assoc]

end ExplicitDivision.TheoremOne
