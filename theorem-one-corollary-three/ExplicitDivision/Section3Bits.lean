module

public import Mathlib
public import ExplicitDivision.Section3Geometry

@[expose] public section

namespace ExplicitDivision.Section3.Addresses

variable {n u g : ℕ}

def signTuple (v : Fin n) (j k : Fin 3) : Fin 3 → Identifier n :=
  fun i => if i = j then some (v, true) else if i = k then some (v, false) else none

def onPlane (a : Addresses n u g) (t : Fin 3 → Identifier n) (j : Fin 3) : Node u g :=
  (j, a.diagonal t)

theorem plane_support (a : Addresses n u g) (t : Fin 3 → Identifier n)
    (j : Fin 3) (z : Node u g) :
    (a.Active z ∧ Agrees none (a.onPlane t j) z) ↔
      ∃ k, (t k).isSome = true ∧ z = a.onPlane t k := by
  constructor
  · rintro ⟨⟨l, hl⟩, hz⟩
    have hs : z = a.onPlane t z.1 := Prod.ext rfl (slots_of_agrees_plane hz).symm
    rw [hs] at hl
    exact ⟨z.1, by simp [(a.diagonal_copy_iff t z.1 l).mp hl], hs⟩
  · rintro ⟨k, hk, rfl⟩
    cases he : t k with
    | none => simp [he] at hk
    | some l =>
      exact ⟨⟨l, (a.diagonal_copy_iff t k l).mpr he⟩, agrees_plane _ j k⟩

theorem clause_support (a : Addresses n u g) (c : Triple n) (z : Node u g) :
    (a.Active z ∧ Agrees none (a.onPlane (some ∘ c) 0) z) ↔
      z = a.onPlane (some ∘ c) 0 ∨ z = a.onPlane (some ∘ c) 1 ∨
      z = a.onPlane (some ∘ c) 2 := by
  rw [a.plane_support]
  simp [Fin.exists_fin_succ]

theorem sign_support (a : Addresses n u g) (v : Fin n) (j k : Fin 3)
    (hjk : j ≠ k) (z : Node u g) :
    (a.Active z ∧ Agrees none (a.onPlane (signTuple v j k) j) z) ↔
      z = a.onPlane (signTuple v j k) j ∨ z = a.onPlane (signTuple v j k) k := by
  rw [a.plane_support]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hj : i = j
    · exact Or.inl (hj ▸ rfl)
    by_cases hk : i = k
    · exact Or.inr (hk ▸ rfl)
    simp [signTuple, hj, hk] at hi
  · rintro (rfl | rfl)
    · exact ⟨j, by simp [signTuple], rfl⟩
    · exact ⟨k, by simp [signTuple, Ne.symm hjk], rfl⟩

noncomputable def capacity (a : Addresses n u g) (v : Node u g) : ℕ := by
  classical
  exact if a.Active v then 1 else 0

theorem capacity_on (a : Addresses n u g) {v : Node u g} (h : a.Active v) :
    a.capacity v = 1 := by simp [capacity, h]

theorem capacity_off (a : Addresses n u g) {v : Node u g} (h : ¬ a.Active v) :
    a.capacity v = 0 := by simp [capacity, h]

def Admissible (a : Addresses n u g) (F : List (Triple n)) (x : Node u g → ℕ) : Prop :=
  (∀ v, x v ≤ a.capacity v) ∧
  (∀ v l (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l),
    x v + x (a.parent v l hc hr).node = 1) ∧
  (∀ v j k, j ≠ k →
    x (a.onPlane (signTuple v j k) j) + x (a.onPlane (signTuple v j k) k) = 1) ∧
  (∀ c ∈ F, ∃ j, x (a.onPlane (some ∘ c) j) = 1)

def parityValue (base : ℕ) (s : Slots u g) : ℕ :=
  if Even (rank s) then base else 1 - base

theorem parity_reverse (b : ℕ) (hb : b ≤ 1) {s t : Slots u g}
    (h : rank t + 1 = rank s) :
    parityValue b s + parityValue b t = 1 := by
  unfold parityValue
  by_cases he : Even (rank t)
  · have hs : ¬ Even (rank s) := by simpa [← h, Nat.even_add_one] using he
    rw [if_neg hs, if_pos he]
    omega
  · have hs : Even (rank s) := by simpa [← h, Nat.even_add_one] using he
    rw [if_pos hs, if_neg he]
    omega

theorem parity_unique (a : Addresses n u g) {F : List (Triple n)} {x : Node u g → ℕ}
    (h : a.Admissible F x) (v : Node u g) (l : Lit n) (hc : a.InCopy v l) :
    x v = parityValue (x (a.root v.1 l)) v.2 := by
  classical
  induction hv : rank v.2 using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hr : v = a.root v.1 l
    · have he : Even (rank v.2) := by
        have hh := congrArg Prod.snd hr
        rw [hh]
        exact a.root_even v.1 l
      have hh := congrArg x hr
      simpa [parityValue, he] using hh
    · let w := a.parent v l hc hr
      have hlt : rank w.node.2 < m := by have := w.descends; omega
      have hw := ih _ hlt w.node w.copy rfl
      rw [w.same_plane] at hw
      have hb : x (a.root v.1 l) ≤ 1 :=
        (h.1 _).trans (le_of_eq (a.capacity_on ⟨l, a.root_copy v.1 l⟩))
      have hs := h.2.1 v l hc hr
      change x v + x w.node = 1 at hs
      have hsum := parity_reverse (x (a.root v.1 l)) hb w.descends
      omega

theorem at_diagonal (a : Addresses n u g) {F : List (Triple n)} {x : Node u g → ℕ}
    (h : a.Admissible F x) {t : Fin 3 → Identifier n} {j : Fin 3} {l : Lit n}
    (ht : t j = some l) : x (a.onPlane t j) = x (a.root j l) := by
  simpa [parityValue, onPlane, a.diagonal_even t] using
    a.parity_unique h (a.onPlane t j) l ((a.diagonal_copy_iff t j l).mpr ht)

/-- The six opposite-bit tests form a connected even cycle. -/
theorem six_signs (p m : Fin 3 → ℕ) :
    (∀ j k, j ≠ k → p j + m k = 1) ↔
      (∀ j, p j = p 0) ∧ (∀ j, p 0 + m j = 1) := by
  constructor
  · intro h
    have h01 := h 0 1 (by decide)
    have h02 := h 0 2 (by decide)
    have h10 := h 1 0 (by decide)
    have h12 := h 1 2 (by decide)
    have h20 := h 2 0 (by decide)
    have h21 := h 2 1 (by decide)
    constructor
    · intro j
      fin_cases j
      · change p 0 = p 0
        rfl
      · change p 1 = p 0
        omega
      · change p 2 = p 0
        omega
    · intro j
      fin_cases j
      · change p 0 + m 0 = 1
        omega
      · exact h01
      · exact h02
  · rintro ⟨hp, hm⟩ j k _
    rw [hp, hm]

def decode (a : Addresses n u g) (x : Node u g → ℕ) : Assignment n :=
  fun v => decide (x (a.root 0 (v, true)) = 1)

theorem root_reads (a : Addresses n u g) {F : List (Triple n)} {x : Node u g → ℕ}
    (h : a.Admissible F x) (j : Fin 3) (l : Lit n) :
    x (a.root j l) = (reads (a.decode x) l).toNat := by
  rcases l with ⟨v, sign⟩
  let p := fun i => x (a.root i (v, true))
  let m := fun i => x (a.root i (v, false))
  have hs : ∀ i k, i ≠ k → p i + m k = 1 := by
    intro i k hik
    have hh := h.2.2.1 v i k hik
    rw [a.at_diagonal h (show signTuple v i k i = some (v, true) by simp [signTuple]),
      a.at_diagonal h (show signTuple v i k k = some (v, false) by simp [signTuple, Ne.symm hik])]
      at hh
    exact hh
  obtain ⟨hp, hm⟩ := (six_signs p m).mp hs
  have hb : p 0 ≤ 1 := by have := hm 0; omega
  cases sign
  · change m j = (!(decide (p 0 = 1))).toNat
    have hh := hm j
    by_cases h0 : p 0 = 1 <;> (simp [h0]; omega)
  · change p j = (decide (p 0 = 1)).toNat
    rw [hp]
    by_cases h0 : p 0 = 1
    · simp [h0]
    · have hzero : p 0 = 0 := by omega
      simp [hzero]

theorem decode_sat (a : Addresses n u g) {F : List (Triple n)} {x : Node u g → ℕ}
    (h : a.Admissible F x) : TripleSat F (a.decode x) := by
  intro c hc
  obtain ⟨j, hj⟩ := h.2.2.2 c hc
  rw [a.at_diagonal h (rfl : (some ∘ c) j = some (c j)), a.root_reads h] at hj
  exact ⟨j, by cases he : reads (a.decode x) (c j) <;> simp_all⟩

noncomputable def encode (a : Addresses n u g) (b : Assignment n) (v : Node u g) : ℕ := by
  classical
  exact if h : a.Active v then parityValue (reads b (Classical.choose h)).toNat v.2 else 0

theorem encode_copy (a : Addresses n u g) (b : Assignment n) {v : Node u g} {l : Lit n}
    (h : a.InCopy v l) : a.encode b v = parityValue (reads b l).toNat v.2 := by
  classical
  have hv : a.Active v := ⟨l, h⟩
  rw [encode, dif_pos hv, a.copy_unique (Classical.choose_spec hv) h]

theorem encode_diagonal (a : Addresses n u g) (b : Assignment n)
    {t : Fin 3 → Identifier n} {j : Fin 3} {l : Lit n} (h : t j = some l) :
    a.encode b (a.onPlane t j) = (reads b l).toNat := by
  change a.encode b (j, a.diagonal t) = _
  rw [a.encode_copy b ((a.diagonal_copy_iff t j l).mpr h)]
  simp [parityValue, a.diagonal_even]

theorem encode_admissible (a : Addresses n u g) {F : List (Triple n)} {b : Assignment n}
    (h : TripleSat F b) : a.Admissible F (a.encode b) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : a.Active v
    · obtain ⟨l, hl⟩ := hv
      rw [a.capacity_on ⟨l, hl⟩, a.encode_copy b hl]
      unfold parityValue
      split <;> cases reads b l <;> decide
    · simp [encode, hv]
  · intro v l hc hr
    let w := a.parent v l hc hr
    change a.encode b v + a.encode b w.node = 1
    rw [a.encode_copy b hc, a.encode_copy b w.copy]
    exact parity_reverse _ (by cases reads b l <;> decide) w.descends
  · intro v j k hjk
    rw [a.encode_diagonal b (show signTuple v j k j = some (v,true) by simp [signTuple]),
      a.encode_diagonal b (show signTuple v j k k = some (v,false) by simp [signTuple, Ne.symm hjk])]
    cases hb : b v <;> simp [reads, hb]
  · intro c hc
    obtain ⟨j, hj⟩ := h c hc
    exact ⟨j, by rw [a.encode_diagonal b (rfl : (some ∘ c) j = some (c j)), hj]; rfl⟩

noncomputable def assignmentArrayEquiv (a : Addresses n u g) (F : List (Triple n)) :
    {b : Assignment n // TripleSat F b} ≃ {x : Node u g → ℕ // a.Admissible F x} where
  toFun b := ⟨a.encode b, a.encode_admissible b.2⟩
  invFun x := ⟨a.decode x, a.decode_sat x.2⟩
  left_inv b := by
    apply Subtype.ext
    funext v
    change decide (a.encode b.1 (a.root 0 (v,true)) = 1) = b.1 v
    rw [a.encode_copy b.1 (a.root_copy 0 (v,true))]
    simp only [parityValue, a.root_even, if_true, reads]
    cases b.1 v <;> decide
  right_inv x := by
    classical
    apply Subtype.ext
    funext v
    change a.encode (a.decode x.1) v = x.1 v
    by_cases hv : a.Active v
    · obtain ⟨l, hl⟩ := hv
      rw [a.encode_copy _ hl, a.parity_unique x.2 v l hl, a.root_reads x.2]
    · have h := x.2.1 v
      rw [a.capacity_off hv] at h
      simp [encode, hv, Nat.eq_zero_of_le_zero h]

end ExplicitDivision.Section3.Addresses
