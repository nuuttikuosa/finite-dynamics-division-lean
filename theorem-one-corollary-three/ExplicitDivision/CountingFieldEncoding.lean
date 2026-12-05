module

public import Mathlib
public import ExplicitDivision.CountingRowsMachine

/-! Relate the exact-width memory reader to the canonical list of bits. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 TheoremOne
open NPComplete.BoundedWhile NPComplete.RAMToTM

def sampledTail (s : Store) (N i k : ℕ) : List Bool :=
  List.ofFn fun j : Fin k => decide (s (s 5+N*i+(N-k+j.val)) = 1)

@[simp] theorem sampledTail_length (s : Store) (N i k : ℕ) :
    (sampledTail s N i k).length = k := List.length_ofFn

theorem fieldPrefix_eq_encode (s : Store) (N i k : ℕ) (hk : k ≤ N) :
    fieldPrefix s N i k = encodeDigits 2 ((sampledTail s N i k).map fun b => if b then 1 else 0) := by
  induction k with
  | zero => simp [fieldPrefix,sampledTail,encodeDigits]
  | succ k ih =>
    have hhead : sampledTail s N i (k+1) =
        decide (s (s 5+N*i+(N-1-k)) = 1) :: sampledTail s N i k := by
      unfold sampledTail
      rw [List.ofFn_succ]
      congr 1
      · have he : N-(k+1) = N-1-k := by omega
        simp [he]
      · congr 1
        funext j
        have hindex : N-(k+1)+(j.val+1) = N-k+j.val := by omega
        simp [hindex]
    simp only [hhead,List.map_cons,encodeDigits,fieldPrefix,fieldBit,decide_eq_true_eq,ih (by omega)]
    exact Nat.add_comm _ _

theorem histogramField_encodeBits (w : List Bool) :
    histogramField w.length (encodeDigits 2 (w.map fun b => if b then 1 else 0)) = w := by
  unfold histogramField
  have hh : ∀ d ∈ (w.map fun b => if b then (1:ℕ) else 0), d < 2 := by
    intro d hd
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
    cases b <;> decide
  have he := fixedRadixDigits_encodeDigits 2 (by decide)
    (w.map fun b => if b then (1:ℕ) else 0) hh
  rw [List.length_map] at he
  rw [he,List.map_map]
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [Function.comp_def]

theorem fieldPrefix_readback (s : Store) (N i : ℕ) :
    histogramField N (fieldPrefix s N i N) = sampledTail s N i N := by
  rw [fieldPrefix_eq_encode _ _ _ _ le_rfl]
  simpa only [sampledTail_length] using histogramField_encodeBits (sampledTail s N i N)

theorem sampledTail_eq_chunk (s : Store) (w : List Bool) (N i : ℕ)
    (hb : BitsFrom s (s 5) w) (hi : N*i+N ≤ w.length) :
    sampledTail s N i N = (w.drop (N*i)).take N := by
  have hlen : ((w.drop (N*i)).take N).length = N := by
    rw [List.length_take,List.length_drop,min_eq_left (by omega : N ≤ w.length-N*i)]
  apply List.ext_getElem (by simp [hlen])
  intro j hj hj'
  have hjN : j < N := by simpa using hj
  have ha : N*i+j < w.length := by omega
  rw [List.getElem_take,List.getElem_drop]
  have hbit := hb (N*i+j) ha
  change s (s 5+(N*i+j)) = (if w[N*i+j] then 1 else 0) at hbit
  simp only [sampledTail,List.getElem_ofFn,Nat.sub_self,Nat.zero_add]
  rw [Nat.add_assoc,hbit]
  cases w[N*i+j] <;> decide

theorem CountingFieldEncoding_private_sampledBlocks (s : Store) (w : List Bool) (N : ℕ) (hb : BitsFrom s (s 5) w)
    (i k : ℕ) (h : N*(i+k) ≤ w.length) :
    (List.ofFn (fun j : Fin k => sampledTail s N (i+j.val) N)).flatten =
      (w.drop (N*i)).take (N*k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hmul : N*(i+(k+1)) = N*i+N+N*k := by rw [Nat.mul_add,Nat.mul_succ]; ac_rfl
    have hmul' : N*(i+1+k) = N*i+N+N*k := by rw [Nat.mul_add,Nat.mul_succ]
    have hi : N*i+N ≤ w.length := by omega
    rw [List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Nat.add_zero]
    rw [sampledTail_eq_chunk s w N i hb hi, Nat.mul_succ,Nat.add_comm (N*k) N,List.take_add]
    congr 1
    have he : (fun j : Fin k => sampledTail s N (i+j.succ.val) N) =
        (fun j : Fin k => sampledTail s N (i+1+j.val) N) := by
      funext j
      congr 1
      change i+(j.val+1) = i+1+j.val
      omega
    rw [he,ih (i+1) (by omega),List.drop_drop,Nat.mul_succ]

theorem sampledFields_flatten (s : Store) (w : List Bool) (N : ℕ)
    (hw : w.length = N*N) (hb : BitsFrom s (s 5) w) :
    (List.ofFn (fun i : Fin N => sampledTail s N i.val N)).flatten = w := by
  have h := CountingFieldEncoding_private_sampledBlocks s w N hb 0 N (by simp [hw])
  simpa only [Nat.zero_add,Nat.mul_zero,List.drop_zero,← hw,List.take_length] using h

/-- At the correct length the sampled fields determine the original bits. -/
theorem fieldPrefix_eq_of_code (s : Store) (w : List Bool) {N : ℕ} (a : Histogram N)
    (hw : w.length = N*N) (hb : BitsFrom s (s 5) w) (he : histogramCode a = w) :
    ∀ i : Fin N, fieldPrefix s N i.val N = (a i).val := by
  have hrows := sampledFields_flatten s w N hw hb
  let v : Fin N → ℕ := fun i => fieldPrefix s N i.val N
  let xs := List.ofFn v
  have hxs : xs.length = N := List.length_ofFn
  have hx : ∀ x ∈ xs, x < 2^N := by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    dsimp [v]
    rw [fieldPrefix_eq_encode _ _ _ _ le_rfl]
    have hd : ∀ d ∈ ((sampledTail s N i.val N).map fun b => if b then (1:ℕ) else 0), d < 2 := by
      intro d hd
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
      cases b <;> decide
    simpa using encodeDigits_lt 2 (by decide) _ hd
  have hcode : (xs.map (histogramField N)).flatten = w := by
    simpa only [xs,List.map_ofFn,Function.comp_def,v,fieldPrefix_readback] using hrows
  have hr := readHistogramFields_correct N xs hx
  rw [hxs,hcode,← he] at hr
  have hp (k : ℕ) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  let ys := List.ofFn (fun i : Fin N => (a i).val)
  have hy : ∀ x ∈ ys, x < 2^N := by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.le_of_lt_succ (a i).isLt).trans_lt (hp N)
  have hr' := readHistogramFields_correct N ys hy
  rw [show ys.length = N from List.length_ofFn] at hr'
  have hc : (ys.map (histogramField N)).flatten = histogramCode a := by
    simp [ys,histogramCode,List.map_ofFn,Function.comp_def]
  rw [← hc,hr'] at hr
  intro i
  have hget := congrArg (fun ws : List ℕ => ws[i.val]?) hr
  simpa [ys,xs,v,i.isLt] using hget.symm

theorem code_eq_of_fieldPrefix (s : Store) (w : List Bool) {N : ℕ} (a : Histogram N)
    (hw : w.length = N*N) (hb : BitsFrom s (s 5) w)
    (he : ∀ i : Fin N, fieldPrefix s N i.val N = (a i).val) :
    histogramCode a = w := by
  unfold histogramCode
  have hf (i : Fin N) : histogramField N (a i).val = sampledTail s N i.val N := by
    rw [← he i,fieldPrefix_readback]
  simpa only [hf] using sampledFields_flatten s w N hw hb

end ExplicitDivision.Counting




