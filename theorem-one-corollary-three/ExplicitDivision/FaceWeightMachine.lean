module

public import Mathlib
public import ExplicitDivision.FirstCopySlot
public import ExplicitDivision.CompilerWeights
public import ExplicitDivision.Section33Bounds

/-! Multiply the coordinate factors for a face and a site. Each input record
has the face digit (zero for a free axis), the site digit plus one, and
the prime label for the site digit. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def coordinateWeight (x : CopySlot) : ℕ :=
  if x.1 = 0 then x.2.2 else if x.1 = x.2.1 then 1 else 0

def faceWeightStep : Program :=
  .ifNZ (slotRead 0)
    (.ifNZ (.eq (slotRead 0) (slotRead 1)) .skip (.assign 58 (.const 0)))
    (.assign 58 (.mul (.reg 58) (slotRead 2)))

def faceWeightMachine : Program :=
  .seq (.assign 58 (.const 1)) (forCnt 56 54 faceWeightStep)

theorem faceWeightMachine_scanFree : ScanFree faceWeightMachine :=
  ⟨trivial, ScanFree_forCnt ⟨⟨trivial,trivial⟩,trivial⟩⟩

theorem faceWeightMachine_correct_bounded (B : ℕ) (s : Store) (xs : List CopySlot)
    (hS : StoreValuesLe B s) (hbase : 63 < s 53) (hlen : s 54 = xs.length)
    (hcap : s 53+3*xs.length ≤ B) (hdata : SlotData s (s 53) xs)
    (hprod : ∀ i (hi : i < xs.length),
      (((xs.take i).map coordinateWeight).prod)*xs[i].2.2 ≤ B) :
    let t := faceWeightMachine.eval s
    (t 58 = (xs.map coordinateWeight).prod ∧
      ∀ r, r ≠ 56 → r ≠ 58 → t r = s r) ∧ ProgramBoundedIn B s faceWeightMachine := by
  let base := s 53
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 56 → r ≠ 58 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 58 = ((xs.take k).map coordinateWeight).prod
  have hB : 64 ≤ B := by omega
  have hn : n < B := by omega
  have h53 {t : Store} (ht : Q t) : t 53 = s 53 := ht _ (by decide) (by decide)
  have h54 {t : Store} (ht : Q t) : t 54 = n := (ht _ (by decide) (by decide)).trans hlen
  have hRead {t : Store} {i : ℕ} (hi : i < xs.length) (ht : Q t) (h56 : t 56 = i) :
      ((slotRead 0).eval t,(slotRead 1).eval t,(slotRead 2).eval t) = xs[i] := by
    have he (j : ℕ) : (slotRead j).eval t = s (base+3*i+j) := by
      simp only [slotRead, slotAddr, Expr.eval, h53 ht, h56]
      exact ht _ (by omega) (by omega)
    simpa only [he, Nat.add_zero] using hdata i hi
  have hstep : CntStep 56 54 faceWeightStep n B Q P := by
    refine ⟨by decide, by omega, hn, by omega, ⟨⟨trivial,trivial⟩,trivial⟩,
      ?_, ?_, fun _ => h54, ?_, ?_⟩
    · intro t v ht r hr hr'
      rw [writeReg_diff _ _ _ _ hr, ht _ hr hr']
    · intro k t v ht
      change (writeReg t 56 v) 58 = _
      rw [writeReg_diff _ _ _ _ (by decide : (58 : ℕ) ≠ 56)]
      exact ht
    · intro i hi t h56 ht hP _
      have h := hRead hi ht h56
      have h₀ : (slotRead 0).eval t = xs[i].1 := congrArg Prod.fst h
      have h₁ : (slotRead 1).eval t = xs[i].2.1 := congrArg (Prod.fst ∘ Prod.snd) h
      have h₂ : (slotRead 2).eval t = xs[i].2.2 := congrArg (Prod.snd ∘ Prod.snd) h
      have hFrame (r : ℕ) (hr : r ≠ 58) : faceWeightStep.eval t r = t r := by
        by_cases hf : xs[i].1 = 0
        · simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hf,writeReg_diff,hr]
        · by_cases he : xs[i].1 = xs[i].2.1
          · simp only [he] at hf
            simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hf,he,writeReg_diff,hr]
          · simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hf,he,writeReg_diff,hr]
      have hVal : faceWeightStep.eval t 58 = t 58*coordinateWeight xs[i] := by
        by_cases hf : xs[i].1 = 0
        · simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hf,coordinateWeight]
        · by_cases he : xs[i].1 = xs[i].2.1
          · have hh : xs[i].2.1 ≠ 0 := he ▸ hf
            simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hh,hf,he,coordinateWeight]
          · simp [faceWeightStep, Expr.eval, eval_assign, h₀,h₁,h₂,hf,he,coordinateWeight]
      refine ⟨fun r hr hr' => (hFrame _ hr').trans (ht _ hr hr'),
        (hFrame _ (by decide)).trans h56, ?_⟩
      change faceWeightStep.eval t 58 = ((xs.take (i+1)).map coordinateWeight).prod
      change t 58 = ((xs.take i).map coordinateWeight).prod at hP
      rw [hVal, hP, List.take_succ_eq_append_getElem hi]
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
    · intro i hi t h56 ht hP _
      have h := hRead hi ht h56
      have h₂ : (slotRead 2).eval t = xs[i].2.2 := congrArg (Prod.snd ∘ Prod.snd) h
      have hb (j : ℕ) (hj : j ≤ 2) : ExprBoundedIn B t (slotRead j) := by
        have he : t 53 + 3*t 56 + j ≤ B := by rw [h53 ht,h56]; omega
        exact ⟨⟨⟨show 53 ≤ B by omega, ⟨show 3 ≤ B by omega, show 56 ≤ B by omega,
          show 3*t 56 ≤ B by omega⟩, show t 53+3*t 56 ≤ B by omega⟩,
          show j ≤ B by omega, he⟩, he⟩
      have hm : t 58*(slotRead 2).eval t ≤ B := by
        change t 58 = ((xs.take i).map coordinateWeight).prod at hP
        rw [hP,h₂]
        exact hprod i hi
      exact ⟨hb 0 (by decide),
        ⟨⟨hb 0 (by decide), hb 1 (by decide)⟩,
          trivial, ⟨show 58 ≤ B by omega, show 0 ≤ B by omega⟩⟩,
        ⟨show 58 ≤ B by omega, show 58 ≤ B by omega, hb 2 (by decide), hm⟩⟩
  let t := writeReg s 58 1
  have htS : StoreValuesLe B t := storeValuesLe_writeReg hS _ (by omega)
  have htQ : Q t := fun _ _ hr => writeReg_diff _ _ _ _ hr
  have htP : P 0 t := by simp [P,t]
  have hv := forCnt_eval hstep t htQ htP htS
  have hb := forCnt_bounded hstep t htQ htP htS
  have hh := hv.2.1
  change _ = ((xs.take xs.length).map coordinateWeight).prod at hh
  rw [List.take_length] at hh
  simp only [faceWeightMachine, eval_seq, eval_assign, Expr.eval, programBoundedIn_seq_iff]
  exact ⟨⟨hh, hv.1⟩,
    ⟨show 58 ≤ B by omega, show 1 ≤ B by omega⟩, hb⟩

open Section3 Compiler

def faceWeightRecords {u g : ℕ} (primes : Array ℕ) (f : RawFace u g) (v : Node u g) :
    List CopySlot :=
  (axisEnumeration g).values.map fun i =>
    ((f i).elim 0 (fun d => d.val+1), (get v i).val+1, primeAt primes i (get v i))

theorem faceWeightRecords_product {u g : ℕ} (primes : Array ℕ) (f : RawFace u g) (v : Node u g) :
    ((faceWeightRecords primes f v).map coordinateWeight).prod = faceWeight primes f v := by
  rw [faceWeight, weightProduct_eq, faceWeightRecords, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  cases he : f i with
  | none => simp [coordinateWeight, localWeight, he, Function.comp_def]
  | some d =>
    have hd : d.val = (get v i).val ↔ d = get v i := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simp [coordinateWeight, localWeight, he, Function.comp_def, hd]

theorem FaceWeightMachine_private_productOfPrimeLabels_pos (xs : List CopySlot) (hp : ∀ x ∈ xs, 0 < x.2.2) :
    0 < (xs.map (fun x => x.2.2)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.mul_pos (hp x (by simp)) (ih (fun x hx => hp x (by simp [hx])))

theorem FaceWeightMachine_private_coordinateProduct_le (xs : List CopySlot) (hp : ∀ x ∈ xs, 0 < x.2.2) :
    (xs.map coordinateWeight).prod ≤ (xs.map (fun x => x.2.2)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : coordinateWeight x ≤ x.2.2 := by
      have h := hp x (by simp)
      unfold coordinateWeight
      split <;> try omega
      split <;> omega
    exact Nat.mul_le_mul hx (ih (fun x hx => hp x (by simp [hx])))

theorem faceWeightMachine_prefix_bound (xs : List CopySlot) (B : ℕ)
    (hp : ∀ x ∈ xs, 0 < x.2.2) (hb : (xs.map (fun v => v.2.2)).prod ≤ B)
    (i : ℕ) (hi : i < xs.length) :
    ((xs.take i).map coordinateWeight).prod * xs[i].2.2 ≤ B := by
  let prime (x : CopySlot) := x.2.2
  have htake : ((xs.take i).map coordinateWeight).prod ≤ ((xs.take i).map prime).prod :=
    FaceWeightMachine_private_coordinateProduct_le _ (fun x hx => hp x (List.mem_of_mem_take hx))
  have hdrop : 1 ≤ ((xs.drop (i+1)).map prime).prod :=
    FaceWeightMachine_private_productOfPrimeLabels_pos _ (fun x hx => hp x (List.mem_of_mem_drop hx))
  calc
    _ ≤ ((xs.take i).map prime).prod * prime xs[i] := Nat.mul_le_mul_right _ htake
    _ = ((xs.take (i+1)).map prime).prod := by
      rw [List.take_succ_eq_append_getElem hi]
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
    _ ≤ ((xs.take (i+1)).map prime).prod * ((xs.drop (i+1)).map prime).prod := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((xs.take (i+1)).map prime).prod hdrop
    _ = (xs.map prime).prod := by rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    _ ≤ B := hb

theorem standardFaceWeight_machineBound (n : ℕ)
    (f : RawFace (alphabetSize n) (digitCount n))
    (v : Node (alphabetSize n) (digitCount n)) :
    let xs := faceWeightRecords (primeTable (alphabetSize n) (digitCount n)) f v
    ∀ i (hi : i < xs.length),
      ((xs.take i).map coordinateWeight).prod * xs[i].2.2 ≤ Section33.scale n ^ 84 := by
  let u := alphabetSize n
  let g := digitCount n
  let p := primeTable u g
  let xs := faceWeightRecords p f v
  let e : RawFace u g := fun j => some (get v j)
  let a := standardAddresses n
  change ∀ i (hi : i < xs.length),
    ((xs.take i).map coordinateWeight).prod * xs[i].2.2 ≤ Section33.scale n ^ 84
  apply faceWeightMachine_prefix_bound
  · intro x hx
    change x ∈ faceWeightRecords p f v at hx
    unfold faceWeightRecords at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    change 0 < primeAt p j (get v j)
    rw [show primeAt p j (get v j) = labelPrime j (get v j) from primeAt_correct _ _]
    exact (labelPrime_prime _ _).pos
  · have hh : (xs.map (fun x => x.2.2)).prod = faceLength p e := by
      simp only [xs, faceWeightRecords, faceLength, List.map_map, Function.comp_def]
      rfl
    rw [hh, show faceLength p e = (standardGrid n).faceLength (faceIso a e) from
      faceLength_correct a e]
    exact Section33.face_length_le n _

end ExplicitDivision.TheoremOne
