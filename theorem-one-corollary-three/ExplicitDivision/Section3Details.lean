module

public import Mathlib
public import ExplicitDivision.Section3Half
public import ExplicitDivision.Section3Scope

@[expose] public section

namespace ExplicitDivision.Section3.Addresses

variable {n u g : ℕ} (a : Addresses n u g)

inductive RootPath (j : Fin 3) (l : Lit n) : Node u g → Prop
  | start : RootPath j l (a.root j l)
  | extend (v : Node u g) (hp : v.1 = j) (hc : a.InCopy v l) (hr : v ≠ a.root v.1 l) :
    RootPath j l (a.parent v l hc hr).node → RootPath j l v

/-- Following the selected parent from any vertex reaches its copy's root. -/
theorem root_reachable (v : Node u g) (l : Lit n) (hc : a.InCopy v l) :
    a.RootPath v.1 l v := by
  induction hv : rank v.2 using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hr : v = a.root v.1 l
    · have h : a.RootPath v.1 l (a.root v.1 l) := .start
      exact hr ▸ h
    · let w := a.parent v l hc hr
      have hlt : rank w.node.2 < m := by have := w.descends; omega
      have h := ih _ hlt w.node w.copy rfl
      rw [w.same_plane] at h
      exact .extend v rfl hc hr h

namespace LineTest

variable {a : Addresses n u g} (T : a.LineTest)

theorem pair_bounds {v w : Node u g} (h : v ≠ w) (he : T.ends = {v,w}) :
    T.lower = min (a.weight T.direction v) (a.weight T.direction w) ∧
    T.upper = max (a.weight T.direction v) (a.weight T.direction w) := by
  classical
  have hw : T.weights = {a.weight T.direction v, a.weight T.direction w} := by
    simp [weights, he]
  have hk : T.ends.card = 2 := by rw [he, Finset.card_pair h]
  constructor
  · have hm := Finset.min'_mem _ T.weights_nonempty
    change T.lower ∈ T.weights at hm
    rw [hw] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hl := T.lower_le_weight (show v ∈ T.ends by simp [he])
    have hr := T.lower_le_weight (show w ∈ T.ends by simp [he])
    exact le_antisymm (le_min hl hr) (hm.elim (fun h => h ▸ min_le_left _ _)
      (fun h => h ▸ min_le_right _ _))
  · rw [upper, if_pos hk]
    have hm := Finset.max'_mem _ T.weights_nonempty
    change T.maxWeight ∈ T.weights at hm
    rw [hw] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hl := T.weight_le_max (show v ∈ T.ends by simp [he])
    have hr := T.weight_le_max (show w ∈ T.ends by simp [he])
    exact le_antisymm (hm.elim (fun h => h ▸ le_max_left _ _)
      (fun h => h ▸ le_max_right _ _)) (max_le hl hr)

end LineTest

/-- Sign and clause instructions cannot mark the same face. -/
theorem sign_ne_clause (v : Fin n) (j k : Fin 3) (h : j ≠ k) (c : Triple n) :
    (a.signTest v j k h).face ≠ (a.clauseTest c).face := by
  intro he
  have hs := ((a.signTest v j k h).no_conflict _ he).2.1
  have h2 : (a.signTest v j k h).ends.card = 2 := by
    classical
    change ({a.onPlane (signTuple v j k) j, a.onPlane (signTuple v j k) k} :
      Finset (Node u g)).card = 2
    exact Finset.card_pair (fun e => h (congrArg Prod.fst e))
  have h3 := a.clauseTest_card c
  rw [hs] at h2
  omega

end ExplicitDivision.Section3.Addresses
