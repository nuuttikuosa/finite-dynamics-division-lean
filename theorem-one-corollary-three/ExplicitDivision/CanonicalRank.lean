module

public import Mathlib
public import ExplicitDivision.CanonicalOrder
public import Mathlib.Data.List.Nodup

/-! The ordinal of a face is its mixed-radix rank in the published
enumeration. This assigns distinct numeric keys to the marked lines. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Compiler

def lexRank : List ℕ → List ℕ → ℕ
  | _ :: rs, d :: ds => d * rs.prod + lexRank rs ds
  | _, _ => 0

theorem CanonicalRank_private_range_blocks (r k : ℕ) :
    (List.range r).flatMap (fun d => (List.range k).map (fun i => d*k+i)) =
      List.range (r*k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul]
    calc
      _ = List.range' 0 (r*k) ++ List.range' (r*k) k := by
        rw [← List.range_eq_range',List.range'_eq_map_range]
      _ = _ := by
        simpa [List.range_eq_range'] using (List.range'_append_1 (s := 0) (m := r*k) (n := k))

theorem lexCodes_rank (rs : List ℕ) :
    (lexCodes rs).map (lexRank rs) = List.range rs.prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [lexCodes,List.map_flatMap,List.map_map,Function.comp_def,lexRank,List.prod_cons]
    simp only [← Function.comp_def,← List.map_map,ih]
    exact CanonicalRank_private_range_blocks r rs.prod

theorem rawFaceEnumeration_numericRank (u g : ℕ) :
    (rawFaceEnumeration u g).values.map (lexRank (axisRadices u g 1) ∘ faceCode) =
      List.range (axisRadices u g 1).prod := by
  rw [← List.map_map,rawFaceEnumeration_numericOrder,lexCodes_rank]

theorem faceNumericRank_injective (u g : ℕ) :
    Function.Injective (lexRank (axisRadices u g 1) ∘ faceCode (u := u) (g := g)) := by
  let e := rawFaceEnumeration u g
  have h : (e.values.map (lexRank (axisRadices u g 1) ∘ faceCode)).Nodup := by
    change ((rawFaceEnumeration u g).values.map _).Nodup
    rw [rawFaceEnumeration_numericRank]
    exact List.nodup_range
  intro f f' he
  exact (List.nodup_map_iff_inj_on e.nodup).mp h f (e.complete f) f' (e.complete f') he

end ExplicitDivision.TheoremOne
