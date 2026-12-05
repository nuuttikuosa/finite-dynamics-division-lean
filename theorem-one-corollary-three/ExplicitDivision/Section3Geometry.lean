module

public import Mathlib
public import ExplicitDivision.Section3Formula

/-! Address geometry and rooted copying trees from Section 3. -/

@[expose] public section

namespace ExplicitDivision.Section3

open scoped BigOperators

abbrev Identifier (n : ℕ) := Option (Lit n)
abbrev Word (u g : ℕ) := Fin g → Fin u

structure Addresses (n u g : ℕ) where
  alphabet : 2 ≤ u
  digits : 1 ≤ g
  word : Identifier n ↪ Word u g

abbrev Place (g : ℕ) := Fin 3 × Fin g
abbrev Slots (u g : ℕ) := Place g → Fin u × Fin u
abbrev Node (u g : ℕ) := Fin 3 × Slots u g
abbrev Axis (g : ℕ) := Option (Place g × Bool)

/-- Coordinate pairs in slot order and then in digit order. -/
def places (g : ℕ) : List (Place g) :=
  (List.finRange 3).flatMap fun j => (List.finRange g).map fun d => (j, d)

@[simp] theorem mem_places {g : ℕ} (p : Place g) : p ∈ places g := by
  rcases p with ⟨j, d⟩
  exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨d, by simp, rfl⟩⟩

variable {n u g : ℕ}

def Path (z : Fin u × Fin u) : Prop :=
  (z.1 : ℕ) ≤ z.2 ∧ (z.2 : ℕ) ≤ z.1 + 1

def position (z : Fin u × Fin u) : ℕ := (z.1 : ℕ) + z.2

def rank (s : Slots u g) : ℕ := ∑ d, position (s d)

def label (v : Node u g) : Axis g → ℕ
  | none => v.1
  | some (d, false) => (v.2 d).1
  | some (d, true) => (v.2 d).2

def Agrees (i : Axis g) (v w : Node u g) : Prop :=
  ∀ k, k ≠ i → label v k = label w k

theorem node_ext (v w : Node u g) (h : ∀ i, label v i = label w i) : v = w := by
  apply Prod.ext (Fin.ext (h none))
  funext d
  exact Prod.ext (Fin.ext (h (some (d, false)))) (Fin.ext (h (some (d, true))))

theorem agrees_plane (s : Slots u g) (j k : Fin 3) : Agrees none (j, s) (k, s) := by
  intro i hi
  rcases i with _ | ⟨d, b⟩
  · contradiction
  · cases b <;> rfl

theorem slots_of_agrees_plane {v w : Node u g} (h : Agrees none v w) : v.2 = w.2 := by
  funext d
  exact Prod.ext (Fin.ext (h (some (d, false)) (by simp)))
    (Fin.ext (h (some (d, true)) (by simp)))

namespace Addresses

def diagonal (a : Addresses n u g) (t : Fin 3 → Identifier n) : Slots u g :=
  fun d => (a.word (t d.1) d.2, a.word (t d.1) d.2)

theorem diagonal_injective (a : Addresses n u g) : Function.Injective a.diagonal := by
  intro t t' h
  funext j
  apply a.word.injective
  funext d
  exact congrArg (fun s : Slots u g => (s (j, d)).1) h

def InCopy (a : Addresses n u g) (v : Node u g) (l : Lit n) : Prop :=
  (∀ d, Path (v.2 d)) ∧ ∀ d, v.2 (v.1, d) = (a.word (some l) d, a.word (some l) d)

def Active (a : Addresses n u g) (v : Node u g) : Prop := ∃ l, a.InCopy v l

theorem copy_unique (a : Addresses n u g) {v : Node u g} {l l' : Lit n}
    (h : a.InCopy v l) (h' : a.InCopy v l') : l = l' := by
  apply Option.some.inj
  apply a.word.injective
  funext d
  exact congrArg Prod.fst ((h.2 d).symm.trans (h'.2 d))

theorem diagonal_copy_iff (a : Addresses n u g) (t : Fin 3 → Identifier n)
    (j : Fin 3) (l : Lit n) : a.InCopy (j, a.diagonal t) l ↔ t j = some l := by
  constructor
  · intro h
    apply a.word.injective
    funext d
    exact congrArg Prod.fst (h.2 d)
  · intro h
    refine ⟨fun d => ⟨le_rfl, Nat.le_succ _⟩, ?_⟩
    intro d
    simp [diagonal, h]

theorem diagonal_even (a : Addresses n u g) (t : Fin 3 → Identifier n) :
    Even (rank (a.diagonal t)) := by
  refine ⟨∑ d : Place g, (a.word (t d.1) d.2 : ℕ), ?_⟩
  simp [rank, diagonal, position, Finset.sum_add_distrib]

def origin (a : Addresses n u g) (j : Fin 3) (l : Lit n) : Node u g :=
  (j, a.diagonal (fun k => if k = j then some l else none))

/-- The tree root uses the first diagonal point (0,0) in each free pair. -/
def root (a : Addresses n u g) (j : Fin 3) (l : Lit n) : Node u g :=
  (j, fun d => if d.1 = j then (a.word (some l) d.2, a.word (some l) d.2)
               else (⟨0, by have := a.alphabet; omega⟩, ⟨0, by have := a.alphabet; omega⟩))

theorem root_copy (a : Addresses n u g) (j : Fin 3) (l : Lit n) :
    a.InCopy (a.root j l) l := by
  refine ⟨?_, ?_⟩
  · intro d
    dsimp [root]
    split <;> exact ⟨le_rfl, Nat.le_succ _⟩
  · intro d
    simp [root]

theorem root_even (a : Addresses n u g) (j : Fin 3) (l : Lit n) :
    Even (rank (a.root j l).2) := by
  have he (d : Place g) : Even (position ((a.root j l).2 d)) := by
    unfold root
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  classical
  unfold rank
  apply Finset.sum_induction _ (fun x : ℕ => Even x)
  · exact fun _ _ => Even.add
  · exact ⟨0, rfl⟩
  · exact fun d _ => he d

/-- Decrement on the actual path (a,a),(a,a+1),(a+1,a+1). -/
theorem path_predecessor {z : Fin u × Fin u} (hz : Path z) (hp : 0 < position z) :
    ∃ z' : Fin u × Fin u, Path z' ∧ position z' + 1 = position z ∧
      (z'.1 = z.1 ∨ z'.2 = z.2) := by
  rcases z with ⟨x, y⟩
  change (x : ℕ) ≤ y ∧ (y : ℕ) ≤ x + 1 at hz
  change 0 < (x : ℕ) + y at hp
  by_cases he : x = y
  · subst y
    have hx : (x : ℕ) - 1 < u := by have := x.isLt; omega
    refine ⟨(⟨(x : ℕ) - 1, hx⟩, x), ?_, ?_, Or.inr rfl⟩
    · change (x : ℕ) - 1 ≤ x ∧ (x : ℕ) ≤ (x : ℕ) - 1 + 1
      omega
    · change (x : ℕ) - 1 + x + 1 = (x : ℕ) + x
      omega
  · have hxy : (x : ℕ) ≠ y := fun h => he (Fin.ext h)
    refine ⟨(x, x), ⟨le_rfl, Nat.le_succ _⟩, ?_, Or.inl rfl⟩
    change (x : ℕ) + x + 1 = (x : ℕ) + y
    omega

/-- Two distinct path points with one fixed coordinate exhaust its path fiber. -/
theorem path_fiber {x y z : Fin u × Fin u} (hx : Path x) (hy : Path y) (hz : Path z)
    (hne : x ≠ y) (b : Bool)
    (hxy : (if b then x.2 else x.1) = (if b then y.2 else y.1))
    (hxz : (if b then x.2 else x.1) = (if b then z.2 else z.1)) :
    z = x ∨ z = y := by
  unfold Path at hx hy hz
  cases b
  · simp only [Bool.false_eq_true, if_false] at hxy hxz
    have hne' : (x.2 : ℕ) ≠ y.2 := fun h => hne (Prod.ext hxy (Fin.ext h))
    have h₁ := congrArg Fin.val hxy
    have h₂ := congrArg Fin.val hxz
    have h : (z.2 : ℕ) = x.2 ∨ (z.2 : ℕ) = y.2 := by omega
    exact h.imp (fun e => Prod.ext hxz.symm (Fin.ext e))
      (fun e => Prod.ext (hxz.symm.trans hxy) (Fin.ext e))
  · simp only [if_true] at hxy hxz
    have hne' : (x.1 : ℕ) ≠ y.1 := fun h => hne (Prod.ext (Fin.ext h) hxy)
    have h₁ := congrArg Fin.val hxy
    have h₂ := congrArg Fin.val hxz
    have h : (z.1 : ℕ) = x.1 ∨ (z.1 : ℕ) = y.1 := by omega
    exact h.imp (fun e => Prod.ext (Fin.ext e) hxz.symm)
      (fun e => Prod.ext (Fin.ext e) (hxz.symm.trans hxy))

theorem rank_update (s : Slots u g) (d : Place g) (z : Fin u × Fin u) :
    rank (Function.update s d z) + position (s d) = rank s + position z := by
  classical
  unfold rank
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
  rw [Function.update_self]
  have h : ∑ i ∈ Finset.univ.erase d, position (Function.update s d z i) =
      ∑ i ∈ Finset.univ.erase d, position (s i) := by
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h]
  omega

structure Step (a : Addresses n u g) (v : Node u g) (l : Lit n) where
  node : Node u g
  coordinate : Place g × Bool
  copy : a.InCopy node l
  same_plane : node.1 = v.1
  agree : Agrees (some coordinate) v node
  descends : rank node.2 + 1 = rank v.2

theorem Section3Geometry_private_free_place_exists (a : Addresses n u g) (v : Node u g) (l : Lit n)
    (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) :
    ∃ d : Place g, d.1 ≠ v.1 ∧ 0 < position (v.2 d) := by
  classical
  by_contra h
  push Not at h
  apply hr
  refine Prod.ext ?_ ?_
  · rfl
  funext d
  by_cases hd : d.1 = v.1
  · rcases d with ⟨j, k⟩
    change j = v.1 at hd
    subst j
    simpa [root] using hc.2 k
  · have hp := h d hd
    change (v.2 d).1.val + (v.2 d).2.val ≤ 0 at hp
    simp only [root, hd, if_false]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

def firstFreePlace (v : Node u g) : Option (Place g) :=
  (places g).find? fun d => decide (d.1 ≠ v.1 ∧ 0 < position (v.2 d))

def Section3Geometry_private_selectedPlace (a : Addresses n u g) (v : Node u g) (l : Lit n)
    (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) :
    {d : Place g // firstFreePlace v = some d ∧ d.1 ≠ v.1 ∧ 0 < position (v.2 d)} :=
  match h : firstFreePlace v with
  | some d => ⟨d, rfl, by
      have hh := List.find?_some h
      simpa using hh⟩
  | none => False.elim (by
      obtain ⟨d, hd⟩ := a.Section3Geometry_private_free_place_exists v l hc hr
      have hh := List.find?_eq_none.mp h d (mem_places d)
      simp [hd] at hh)

/-- The path predecessor and the digit coordinate it changes.
The search never calls this on the first point. -/
def Section3Geometry_private_previousPair (z : Fin u × Fin u) : (Fin u × Fin u) × Bool :=
  if z.1 = z.2 then
    ((⟨z.1.val - 1, (Nat.sub_le _ _).trans_lt z.1.isLt⟩, z.2), false)
  else ((z.1, z.1), true)

theorem Section3Geometry_private_previousPair_spec (z : Fin u × Fin u) (hz : Path z) (hp : 0 < position z) :
    Path (Section3Geometry_private_previousPair z).1 ∧ position (Section3Geometry_private_previousPair z).1 + 1 = position z ∧
      (if (Section3Geometry_private_previousPair z).2 then (Section3Geometry_private_previousPair z).1.1 else (Section3Geometry_private_previousPair z).1.2) =
        (if (Section3Geometry_private_previousPair z).2 then z.1 else z.2) := by
  rcases z with ⟨x, y⟩
  change (x : ℕ) ≤ y ∧ (y : ℕ) ≤ x + 1 at hz
  change 0 < (x : ℕ) + y at hp
  by_cases he : x = y
  · subst y
    simp [Section3Geometry_private_previousPair, Path, position]
    omega
  · have hn : x.val ≠ y.val := fun h => he (Fin.ext h)
    simp only [Section3Geometry_private_previousPair, he, if_false, if_true, and_true]
    refine ⟨⟨le_rfl, Nat.le_succ _⟩, ?_⟩
    change (x : ℕ) + x + 1 = (x : ℕ) + y
    omega

/-- Select the first free noninitial digit pair and decrement it. The
rank decreases by one and the root is the only vertex without a parent. -/
def parent (a : Addresses n u g) (v : Node u g) (l : Lit n)
    (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) : Step a v l := by
  let selected := a.Section3Geometry_private_selectedPlace v l hc hr
  let d := selected.val
  have hfree : d.1 ≠ v.1 := selected.2.2.1
  let prev := Section3Geometry_private_previousPair (v.2 d)
  let z := prev.1
  have hprev := Section3Geometry_private_previousPair_spec (v.2 d) (hc.1 d) selected.2.2.2
  have hz : Path z := hprev.1
  have hrank : position z + 1 = position (v.2 d) := hprev.2.1
  have hfixed := hprev.2.2
  let w : Node u g := (v.1, Function.update v.2 d z)
  have hw : a.InCopy w l := by
    refine ⟨?_, ?_⟩
    · intro k
      by_cases hk : k = d
      · subst k
        simpa [w] using hz
      · simpa [w, Function.update_of_ne hk] using hc.1 k
    · intro k
      have hk : (v.1, k) ≠ d := fun h => hfree (congrArg Prod.fst h).symm
      simpa [w, Function.update_of_ne hk] using hc.2 k
  have hstep : rank w.2 + 1 = rank v.2 := by
    have h := rank_update v.2 d z
    change rank w.2 + position (v.2 d) = rank v.2 + position z at h
    omega
  have hagree (b : Bool) (hb : (if b then z.1 else z.2) =
      (if b then (v.2 d).1 else (v.2 d).2)) : Agrees (some (d, b)) v w := by
    rintro (_ | ⟨k, c⟩) hk
    · rfl
    by_cases hd : k = d
    · subst k
      have hcb : c ≠ b := fun he => hk (by simp [he])
      cases b <;> cases c <;> simp_all [label, w]
    · cases c <;> simp [label, w, Function.update_of_ne hd]
  exact ⟨w, (d, prev.2), hw, rfl, hagree prev.2 hfixed, hstep⟩

theorem has_step (a : Addresses n u g) (v : Node u g) (l : Lit n)
    (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) : Nonempty (Step a v l) :=
  ⟨a.parent v l hc hr⟩

theorem parent_selects_first (a : Addresses n u g) (v : Node u g) (l : Lit n)
    (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) :
    firstFreePlace v = some (a.parent v l hc hr).coordinate.1 :=
  (a.Section3Geometry_private_selectedPlace v l hc hr).2.1

/-- Exact active support on a copying line. -/
theorem copy_support (a : Addresses n u g) {v w : Node u g} (i : Place g × Bool)
    (hv : a.Active v) (hw : a.Active w) (hne : v ≠ w)
    (hvw : Agrees (some i) v w) (z : Node u g) :
    (a.Active z ∧ Agrees (some i) v z) ↔ z = v ∨ z = w := by
  constructor
  · rintro ⟨⟨lz, hz⟩, hvz⟩
    obtain ⟨lv, hv⟩ := hv
    obtain ⟨lw, hw⟩ := hw
    rcases i with ⟨d, b⟩
    have he (t : Node u g) (ht : Agrees (some (d, b)) v t) :
        (if !b then (v.2 d).2 else (v.2 d).1) =
          (if !b then (t.2 d).2 else (t.2 d).1) := by
      cases b
      · exact Fin.ext (ht (some (d, true)) (by simp))
      · exact Fin.ext (ht (some (d, false)) (by simp))
    have hne' : v.2 d ≠ w.2 d := by
      intro h
      apply hne
      apply node_ext
      intro k
      by_cases hk : k = some (d, b)
      · subst k
        cases b <;> simp [label, h]
      · exact hvw k hk
    rcases path_fiber (hv.1 d) (hw.1 d) (hz.1 d) hne' (!b) (he w hvw) (he z hvz)
      with h | h
    · left
      apply node_ext
      intro k
      by_cases hk : k = some (d, b)
      · subst k
        cases b <;> simp [label, h]
      · exact (hvz k hk).symm
    · right
      apply node_ext
      intro k
      by_cases hk : k = some (d, b)
      · subst k
        cases b <;> simp [label, h]
      · exact (hvz k hk).symm.trans (hvw k hk)
  · rintro (rfl | rfl)
    · exact ⟨hv, fun _ _ => rfl⟩
    · exact ⟨hw, hvw⟩

end Addresses
end ExplicitDivision.Section3
