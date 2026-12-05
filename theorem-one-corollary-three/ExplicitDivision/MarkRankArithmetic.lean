module

public import Mathlib
public import ExplicitDivision.FoldMarkDigits
public import ExplicitDivision.DuplicateWordMachine

/-! Arithmetic for the forward axis order. In a plane word the literal
digits remain little endian, but the complete face key uses lexicographic
order on the resulting list of axes. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

theorem foldMarkDigits_append (b w a : ℕ) (xs ys : List ℕ) :
    foldMarkDigits b w a (xs++ys) = foldMarkDigits b w (foldMarkDigits b w a xs) ys := by
  simp [foldMarkDigits,List.foldl_append]

theorem markDigits_noFree (xs : List ℕ) : markDigits xs xs.length = xs.map (·+1) := by
  apply List.ext_getElem
  · simp [markDigits_length]
  · intro j hj hk
    have h : j < xs.length := by simpa [markDigits_length] using hj
    rw [markDigits_at xs xs.length j h]
    simp [Nat.ne_of_lt h]

theorem foldDuplicatedMarkDigits (b a : ℕ) (ds : List ℕ) :
    foldMarkDigits b 1 a (duplicatedDigits ds) =
      foldMarkDigits (b*b) (b+1) a (ds.map (·+1)) := by
  induction ds generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change foldMarkDigits b 1 (b*(b*a+1*(x+1))+1*(x+1)) (duplicatedDigits xs) =
      foldMarkDigits (b*b) (b+1) (b*b*a+(b+1)*(x+1)) (xs.map (·+1))
    rw [ih]
    congr 1
    ring

theorem MarkRankArithmetic_private_encodeDigits_snoc (b x : ℕ) (xs : List ℕ) :
    encodeDigits b (xs++[x]) = encodeDigits b xs + b^xs.length*x := by
  induction xs with
  | nil => simp [encodeDigits]
  | cons d ds ih =>
    simp only [List.cons_append,List.length_cons,encodeDigits,ih,pow_succ]
    ring

theorem foldMarkDigits_encode (b a : ℕ) (xs : List ℕ) :
    foldMarkDigits b 1 a xs = b^xs.length*a+encodeDigits b xs.reverse := by
  induction xs generalizing a with
  | nil => simp [foldMarkDigits,encodeDigits]
  | cons x xs ih =>
    change foldMarkDigits b 1 (b*a+1*x) xs = _
    rw [ih,List.reverse_cons,MarkRankArithmetic_private_encodeDigits_snoc,List.length_reverse,List.length_cons,pow_succ]
    ring

theorem foldMarkDigits_lt (b a e : ℕ) (hb : 0 < b) (ha : a < b^e)
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < b) :
    foldMarkDigits b 1 a xs < b^(e+xs.length) := by
  have hr : encodeDigits b xs.reverse < b^xs.length := by
    have hh := encodeDigits_lt b hb xs.reverse (fun x hx => hxs x (List.mem_reverse.mp hx))
    simpa only [List.length_reverse] using hh
  have hh := Nat.mul_le_mul_left (b^xs.length) (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ] at hh
  rw [foldMarkDigits_encode,pow_add,Nat.mul_comm (b^e)]
  omega

theorem fixedRadixDigits_lt_radix (b x g : ℕ) (hb : 0 < b) :
    ∀ d ∈ fixedRadixDigits b x g, d < b := by
  induction g generalizing x with
  | zero => simp [fixedRadixDigits]
  | succ g ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact ih _ _ hd

theorem doubledMarkWord_lt (u a e : ℕ) (ds : List ℕ)
    (ha : a < (u+1)^e) (hds : ∀ x ∈ ds, x < u) :
    foldMarkDigits ((u+1)*(u+1)) (u+2) a (ds.map (·+1)) < (u+1)^(e+2*ds.length) := by
  rw [← show u+2 = u+1+1 by omega,← foldDuplicatedMarkDigits]
  have h := foldMarkDigits_lt (u+1) a e (by omega) ha (duplicatedDigits ds) (by
    intro d hd
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hd
    simp at he
    have hu := hds x hx
    omega)
  simpa only [duplicatedDigits_length] using h

def planeWordFold (u g a x : ℕ) : ℕ :=
  foldMarkDigits ((u+1)*(u+1)) (u+2) a ((fixedRadixDigits u x g).map (·+1))

theorem planeWordFold_bound (u g a x e : ℕ) (hu : 0 < u) (ha : a < (u+1)^e) :
    planeWordFold u g a x < (u+1)^(e+2*g) := by
  unfold planeWordFold
  apply (doubledMarkWord_lt u a e _ ha (fixedRadixDigits_lt_radix u x g hu)).trans_le
  rw [fixedRadixDigits_length]

theorem planeLineKey_fold (u g : ℕ) (xs : KeyTriple) :
    planeLineKey u g xs =
      4*planeWordFold u g (planeWordFold u g (planeWordFold u g 0 xs.1) xs.2.1) xs.2.2 := by
  let d (x : ℕ) := duplicatedDigits (fixedRadixDigits u x g)
  let ds := d xs.1++d xs.2.1++d xs.2.2
  have hlen : ds.length = 6*g := by
    simp [ds,d]
    omega
  change lexRank (List.replicate (6*g) (u+1)++[4]) (ds++[0]) = _
  rw [← hlen,ordinal_of_digits,Nat.add_zero,← show foldMarkDigits (u+1) 1 0 ds =
    encodeDigits (u+1) ds.reverse by
    rw [foldMarkDigits_encode,Nat.mul_zero,Nat.zero_add]]
  simp only [ds,foldMarkDigits_append,d,foldDuplicatedMarkDigits,planeWordFold]

end ExplicitDivision.TheoremOne
