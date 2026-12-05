module

public import Mathlib
public import ExplicitDivision.ScopeAudit

/-! Section 3 preprocessing. The variable list is represented by `Fin n`;
the formula may omit a listed variable and may repeat literals and clauses. -/

@[expose] public section

namespace ExplicitDivision.Section3

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Triple (n : ℕ) := Fin 3 → Lit n
abbrev Formula (n : ℕ) := List (List (Lit n))

def reads {n : ℕ} (a : Assignment n) (l : Lit n) : Bool :=
  if l.2 then a l.1 else !(a l.1)

def Satisfies {n : ℕ} (F : Formula n) (a : Assignment n) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, reads a l = true

def TripleSat {n : ℕ} (F : List (Triple n)) (a : Assignment n) : Prop :=
  ∀ c ∈ F, ∃ j, reads a (c j) = true

def WidthThree {n : ℕ} (F : Formula n) : Prop := ∀ c ∈ F, c.length ≤ 3

def tautology {n : ℕ} (v : Fin n) : List (Lit n) :=
  [(v, true), (v, false), (v, true)]

def occurs {n : ℕ} (F : Formula n) (v : Fin n) : Prop :=
  ∃ c ∈ F, ∃ l ∈ c, l.1 = v

instance {n : ℕ} (F : Formula n) (v : Fin n) : Decidable (occurs F v) := by
  unfold occurs
  infer_instance

def addUnused {n : ℕ} (F : Formula n) : Formula n :=
  F ++ (List.finRange n).filterMap fun v =>
    if occurs F v then none else some (tautology v)

theorem tautology_sat {n : ℕ} (a : Assignment n) (v : Fin n) :
    ∃ l ∈ tautology v, reads a l = true := by
  cases h : a v
  · exact ⟨(v, false), by simp [tautology], by simp [reads, h]⟩
  · exact ⟨(v, true), by simp [tautology], by simp [reads, h]⟩

theorem addUnused_sat {n : ℕ} (F : Formula n) (a : Assignment n) :
    Satisfies (addUnused F) a ↔ Satisfies F a := by
  classical
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hc
      split at hv
      · contradiction
      · exact Option.some.inj hv ▸ tautology_sat a v

theorem addUnused_width {n : ℕ} {F : Formula n} (h : WidthThree F) :
    WidthThree (addUnused F) := by
  classical
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hc
    split at hv
    · contradiction
    · rw [← Option.some.inj hv]
      simp [tautology]

theorem addUnused_occurs {n : ℕ} (F : Formula n) (v : Fin n) :
    occurs (addUnused F) v := by
  classical
  by_cases hv : occurs F v
  · obtain ⟨c, hc, l, hl, hv'⟩ := hv
    exact ⟨c, List.mem_append_left _ hc, l, hl, hv'⟩
  · refine ⟨tautology v, List.mem_append_right _ ?_, (v, true), by simp [tautology], rfl⟩
    exact List.mem_filterMap.mpr ⟨v, by simp, by simp [hv]⟩

theorem addUnused_empty_iff {n : ℕ} (F : Formula n) :
    [] ∈ addUnused F ↔ [] ∈ F := by
  classical
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact h
    · obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp h
      split at hv <;> simp_all [tautology]
  · exact List.mem_append_left _

theorem no_variables_of_addUnused_nil {n : ℕ} (F : Formula n) (h : addUnused F = []) :
    n = 0 := by
  by_contra hn
  obtain ⟨c, hc, _⟩ := addUnused_occurs F (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)
  simp [h] at hc

theorem no_nonempty_clause_without_variables {n : ℕ} {F : Formula n}
    (hF : F ≠ []) (h : [] ∉ F) : 0 < n := by
  cases F with
  | nil => contradiction
  | cons c cs =>
    cases c with
    | nil => exact False.elim (h (by simp))
    | cons l ls => exact Nat.zero_lt_of_lt l.1.isLt

def pad {n : ℕ} (fallback : Lit n) : List (Lit n) → Triple n
  | [] => ![fallback, fallback, fallback]
  | [x] => ![x, x, x]
  | [x, y] => ![x, y, x]
  | x :: y :: z :: _ => ![x, y, z]

theorem pad_range {n : ℕ} (fallback : Lit n) {c : List (Lit n)}
    (hn : c ≠ []) (hw : c.length ≤ 3) (l : Lit n) :
    (∃ j, pad fallback c j = l) ↔ l ∈ c := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩
  · contradiction
  · simp [pad, Fin.exists_fin_succ, eq_comm]
  · simp [pad, Fin.exists_fin_succ, eq_comm]
    tauto
  · simp [pad, Fin.exists_fin_succ, eq_comm]
  · simp only [List.length_cons] at hw
    omega

theorem pad_sat {n : ℕ} (fallback : Lit n) {F : Formula n} (hn : [] ∉ F)
    (hw : WidthThree F) (a : Assignment n) :
    TripleSat (F.map (pad fallback)) a ↔ Satisfies F a := by
  constructor
  · intro h c hc
    obtain ⟨j, hj⟩ := h _ (List.mem_map_of_mem hc)
    exact ⟨_, (pad_range fallback (fun he => hn (he ▸ hc)) (hw c hc) _).mp ⟨j, rfl⟩, hj⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, hl'⟩ := h d hd
    obtain ⟨j, rfl⟩ := (pad_range fallback (fun he => hn (he ▸ hd)) (hw d hd) l).mpr hl
    exact ⟨j, hl'⟩

/-- Proof-irrelevant changes of the satisfaction predicate preserve each assignment. -/
def assignmentEquiv {n : ℕ} {P Q : Assignment n → Prop}
    (h : ∀ a, P a ↔ Q a) : Subtype P ≃ Subtype Q where
  toFun a := ⟨a, (h a).mp a.2⟩
  invFun a := ⟨a, (h a).mpr a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ExplicitDivision.Section3
