module

public import Mathlib
public import ExplicitDivision.CanonicalRank
public import ExplicitDivision.FaceRank

/-! Decode the ordinal used by the bounded-while digit writer.
The low digit is the plane, followed by the other axes in reverse order. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Compiler

def decodeOrdinal (base plane width ordinal : ℕ) : List ℕ :=
  (fixedRadixDigits base (ordinal/plane) width).reverse ++ [ordinal%plane]

def ValidDigits : List ℕ → List ℕ → Prop
  | [], [] => True
  | b::bs, d::ds => d < b ∧ ValidDigits bs ds
  | _, _ => False

theorem validDigits_of_mem_lexCodes {bs ds : List ℕ} (h : ds ∈ lexCodes bs) :
    ValidDigits bs ds := by
  induction bs generalizing ds with
  | nil => simp [lexCodes] at h; subst ds; trivial
  | cons b bs ih =>
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨es,he,rfl⟩ := List.mem_map.mp hm
    exact ⟨List.mem_range.mp hd,ih he⟩

theorem CanonicalDecode_private_encodeDigits_append_single (b d : ℕ) (xs : List ℕ) :
    encodeDigits b (xs ++ [d]) = encodeDigits b xs + b^xs.length*d := by
  induction xs with
  | nil => simp [encodeDigits]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,encodeDigits,ih,pow_succ]
    ring

theorem CanonicalDecode_private_splitValidDigits {b p k : ℕ} {xs : List ℕ}
    (h : ValidDigits (List.replicate k b ++ [p]) xs) :
    ∃ ys d, xs = ys ++ [d] ∧ ys.length = k ∧ (∀ x ∈ ys, x < b) ∧ d < p := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => exact ⟨[],x,rfl,rfl,by simp,h.1⟩
      | cons y ys => exact False.elim h.2
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ys,d,rfl,hl,hy,hd⟩ := ih h.2
      refine ⟨x::ys,d,rfl,by simp [hl],?_,hd⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · subst z; exact h.1
      · exact hy z hm

theorem ordinal_of_digits (b p d : ℕ) (ys : List ℕ) :
    lexRank (List.replicate ys.length b ++ [p]) (ys ++ [d]) =
      p*encodeDigits b ys.reverse+d := by
  induction ys with
  | nil => simp [lexRank,encodeDigits]
  | cons x ys ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,lexRank,
      List.prod_append,List.prod_replicate,List.prod_cons,List.prod_nil,mul_one,
      List.reverse_cons,CanonicalDecode_private_encodeDigits_append_single,List.length_reverse]
    change x * (b^ys.length*p) + lexRank (List.replicate ys.length b ++ [p]) (ys ++ [d]) = _
    rw [ih]
    ring

theorem decodeOrdinal_lexRank {b p k : ℕ} (hb : 0 < b) {xs : List ℕ}
    (h : xs ∈ lexCodes (List.replicate k b ++ [p])) :
    decodeOrdinal b p k (lexRank (List.replicate k b ++ [p]) xs) = xs := by
  obtain ⟨ys,d,rfl,hl,hy,hd⟩ := CanonicalDecode_private_splitValidDigits (validDigits_of_mem_lexCodes h)
  subst k
  rw [ordinal_of_digits]
  unfold decodeOrdinal
  have hp : 0 < p := by omega
  have hm : (p*encodeDigits b ys.reverse+d)%p = d := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  have hdiv : (p*encodeDigits b ys.reverse+d)/p = encodeDigits b ys.reverse := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hd,Nat.zero_add]
  rw [hm,hdiv,← List.length_reverse (as := ys),fixedRadixDigits_encodeDigits b hb _]
  · simp
  · intro x hx
    exact hy x (List.mem_reverse.mp hx)

theorem canonicallyDecodedFaces (u g : ℕ) (hu : 0 < u+1) :
    ((List.range (axisRadices u g 1).prod).map (decodeOrdinal (u+1) 4 (6*g))) =
      (rawFaceEnumeration u g).values.map faceCode := by
  rw [rawFaceEnumeration_numericOrder,← lexCodes_rank,List.map_map]
  conv_rhs => rw [← List.map_id (lexCodes (axisRadices u g 1))]
  apply List.map_congr_left
  intro xs hxs
  exact decodeOrdinal_lexRank hu hxs

theorem canonicallyDecodedSites (u g : ℕ) (hu : 0 < u) :
    ((List.range (axisRadices u g 0).prod).map (decodeOrdinal u 3 (6*g))) =
      (nodeEnumeration u g).values.map siteCode := by
  rw [nodeEnumeration_numericOrder,← lexCodes_rank,List.map_map]
  conv_rhs => rw [← List.map_id (lexCodes (axisRadices u g 0))]
  apply List.map_congr_left
  intro xs hxs
  exact decodeOrdinal_lexRank hu hxs

end ExplicitDivision.TheoremOne
