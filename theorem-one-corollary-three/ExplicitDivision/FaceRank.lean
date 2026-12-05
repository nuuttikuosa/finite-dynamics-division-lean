module

public import Mathlib
public import ExplicitDivision.FaceDigitRows

/-! Radix-four plane coordinate followed by equally sized face coordinates.
The value zero in a coordinate records a free axis. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def encodeDigits (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x+b*encodeDigits b xs

theorem fixedRadixDigits_encodeDigits (b : ℕ) (hb : 0 < b) (xs : List ℕ)
    (h : ∀ x ∈ xs, x < b) :
    fixedRadixDigits b (encodeDigits b xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hm : (x+b*encodeDigits b xs) % b = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hd : (x+b*encodeDigits b xs) / b = encodeDigits b xs := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [List.length_cons, encodeDigits, fixedRadixDigits, hm, hd, hh]

theorem encodeDigits_lt (b : ℕ) (hb : 0 < b) (xs : List ℕ) (h : ∀ x ∈ xs, x < b) :
    encodeDigits b xs < b^xs.length := by
  induction xs with
  | nil => simp [encodeDigits]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change x+b*encodeDigits b xs < b^(xs.length+1)
    rw [pow_succ']
    have he := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at he
    omega

theorem encodeDigits_fixedRadixDigits (b x k : ℕ) (hb : 0 < b) (hx : x < b^k) :
    encodeDigits b (fixedRadixDigits b x k) = x := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := by simpa using hx
    simp [fixedRadixDigits, encodeDigits, h]
  | succ k ih =>
    have ht : x/b < b^k := by
      apply Nat.div_lt_of_lt_mul
      simpa only [pow_succ'] using hx
    simp only [fixedRadixDigits, encodeDigits, ih _ ht, Nat.mod_add_div]

def faceDigits (base x k : ℕ) : List ℕ := x%4 :: fixedRadixDigits base (x/4) k

@[simp] theorem faceDigits_length (base x k : ℕ) : (faceDigits base x k).length = k+1 := by
  simp [faceDigits]

theorem faceDigits_exists_index (base : ℕ) (hb : 0 < base) (plane : ℕ) (hp : plane < 4)
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < base) :
    ∃ i < 4*base^xs.length, faceDigits base i xs.length = plane::xs := by
  let t := encodeDigits base xs
  refine ⟨plane+4*t, ?_, ?_⟩
  · have  := encodeDigits_lt base hb xs hxs
    change t < base^xs.length at this
    omega
  · unfold faceDigits
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
      Nat.div_eq_of_lt hp, Nat.zero_add, fixedRadixDigits_encodeDigits _ hb _ hxs]

theorem faceDigits_index_unique (b k i j : ℕ) (hb : 0 < b)
    (hi : i < 4*b^k) (hj : j < 4*b^k) (hEq : faceDigits b i k = faceDigits b j k) : i = j := by
  have hi' : i/4 < b^k := Nat.div_lt_of_lt_mul hi
  have hj' : j/4 < b^k := Nat.div_lt_of_lt_mul hj
  change i%4 :: fixedRadixDigits b (i/4) k = j%4 :: fixedRadixDigits b (j/4) k at hEq
  have hh := List.cons.inj hEq
  have hdiv := congrArg (encodeDigits b) hh.2
  rw [encodeDigits_fixedRadixDigits _ _ _ hb hi', encodeDigits_fixedRadixDigits _ _ _ hb hj'] at hdiv
  have hm := hh.1
  calc
    i = i%4+4*(i/4) := (Nat.mod_add_div i 4).symm
    _ = j%4+4*(j/4) := by rw [hdiv, hm]
    _ = j := Nat.mod_add_div j 4

def storeFaceDigits : Program :=
  .seq (.assign 6 (.const 4)) (.seq storeDigit (.seq (.assign 6 (.reg 55)) storeDigits))

theorem storeFaceDigits_scanFree : ScanFree storeFaceDigits :=
  ⟨trivial, storeDigit_scanFree, trivial, storeDigits_scanFree⟩

theorem storeFaceDigits_correct_bounded (B : ℕ) (s : Store) (hV : StoreValuesLe B s)
    (hbase : 63 < s 47) (hcap : s 47+s 49+1 ≤ B) (hpos : 0 < s 55) :
    let t := storeFaceDigits.eval s
    (t 47 = s 47+s 49+1 ∧
      ∀ i (hi : i < s 49+1), t (s 47+i) =
        (faceDigits (s 55) (s 7) (s 49))[i]'(by rwa [faceDigits_length])) ∧
    ProgramBoundedIn B s storeFaceDigits := by
  let t := writeReg s 6 4
  let u := storeDigit.eval t
  let v := writeReg u 6 (u 55)
  have hB : 64 ≤ B := by omega
  have htF (r : ℕ) (hr : r ≠ 6) : t r = s r := writeReg_diff _ _ _ _ hr
  have ht47 : t 47 = s 47 := htF 47 (by decide)
  have ht7 : t 7 = s 7 := htF 7 (by decide)
  have ht6 : t 6 = 4 := writeReg_same _ _ _
  have htV := storeValuesLe_writeReg hV 6 (by omega : 4 ≤ B)
  obtain ⟨⟨huAddr, huRead, huDiv, huF⟩, huB⟩ := storeDigit_correct_bounded B t htV
    (by omega) (by omega) (by omega)
  have hu47 : u 47 = s 47+1 := by simpa only [ht47] using huAddr
  have hu55 : u 55 = s 55 :=
    (huF 55 (by decide) (by omega)).trans (htF 55 (by decide))
  have hu49 : u 49 = s 49 :=
    (huF 49 (by decide) (by omega)).trans (htF 49 (by decide))
  have huV := program_eval_storeValuesLe t storeDigit (by omega) htV huB storeDigit_scanFree
  have hvV := storeValuesLe_writeReg huV 6 (huV 55)
  have hv6 : v 6 = s 55 := (writeReg_same _ _ _).trans hu55
  have hv7 : v 7 = s 7/4 := (writeReg_diff _ _ _ _ (by decide)).trans
    (by simpa only [ht7, ht6] using huDiv)
  have hv47 : v 47 = s 47+1 := (writeReg_diff _ _ _ _ (by decide)).trans hu47
  have hv49 : v 49 = s 49 := (writeReg_diff _ _ _ _ (by decide)).trans hu49
  obtain ⟨⟨hwAddr,hwRead,hwF⟩,hwB⟩ := storeDigits_correct_bounded B v hvV
    (by omega) (by omega) (by omega)
  simp only [storeFaceDigits, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  change _ ∧ ProgramBoundedIn B s (.assign 6 (.const 4)) ∧ ProgramBoundedIn B t storeDigit ∧
    ProgramBoundedIn B u (.assign 6 (.reg 55)) ∧ ProgramBoundedIn B v storeDigits
  refine ⟨⟨by rw [hwAddr,hv47,hv49]; omega, ?_⟩,
    ⟨show 6 ≤ B by omega, show 4 ≤ B by omega⟩, huB,
    ⟨show 6 ≤ B by omega, show 55 ≤ B by omega⟩, hwB⟩
  intro i hi
  change storeDigits.eval v (s 47+i) = _
  cases i with
  | zero =>
    rw [Nat.add_zero, hwF _ ⟨by omega,by omega,by omega,by omega,by omega⟩ (Or.inl (by omega)),
      show v (s 47) = u (s 47) from writeReg_diff _ _ _ _ (by omega)]
    simpa only [faceDigits, List.getElem_cons_zero, ht47, ht7, ht6] using huRead
  | succ i =>
    have he : s 47+(i+1) = v 47+i := by omega
    rw [he, hwRead i (by omega)]
    simp only [faceDigits, List.getElem_cons_succ, hv6, hv7, hv49]

end ExplicitDivision.TheoremOne
