module

public import Mathlib
public import ExplicitDivision.CompilerWeights
public import ExplicitDivision.Section3Details

@[expose] public section

namespace ExplicitDivision.Compiler

open Section3 Section3.Addresses

variable {n u g : ℕ}

def instructions (a : Addresses n u g) (sites : List (Node u g)) (F : List (Triple n)) :
    List (a.Instruction F) :=
  let copy := sites.flatMap fun v =>
    ((Enumeration.fin n).product Enumeration.bool).values.filterMap fun l =>
      if hc : a.InCopy v l then
        if hr : v ≠ a.root v.1 l then some (.copy v l hc hr) else none
      else none
  let signs := (List.finRange n).flatMap fun v =>
    (List.finRange 3).flatMap fun j =>
      (List.finRange 3).filterMap fun k =>
        if h : j ≠ k then some (.sign v j k h) else none
  let clauses := F.attach.map fun c => Instruction.clause c.val c.2
  copy ++ signs ++ clauses

theorem instructions_complete (a : Addresses n u g) (F : List (Triple n)) (t : a.Instruction F) :
    t ∈ instructions a (activeNodes a) F := by
  cases t with
  | copy v l hc hr =>
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨v, ?_, List.mem_filterMap.mpr ?_⟩
    · simp [activeNodes, (nodeEnumeration u g).complete v, show a.Active v from ⟨l, hc⟩]
    · refine ⟨l, ((Enumeration.fin n).product Enumeration.bool).complete l, ?_⟩
      simp [hc, hr]
  | sign v j k hjk =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v, by simp, List.mem_flatMap.mpr ⟨j, by simp,
      List.mem_filterMap.mpr ⟨k, by simp, by simp [hjk]⟩⟩⟩
  | clause c hc =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨⟨c, hc⟩, by simp, rfl⟩

def CompilerBounds_private_coordinateCode {u g : ℕ} (f : RawFace u g) (i : Axis g) : ℕ :=
  (f i).elim 0 (fun d => d.val + 1)

def faceCode (f : RawFace u g) : List ℕ :=
  (axisEnumeration g).values.map (CompilerBounds_private_coordinateCode f)

theorem faceCode_injective : Function.Injective (faceCode (u := u) (g := g)) := by
  intro f f' h
  funext i
  have hi := (axisEnumeration g).complete i
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hi
  have hh := congrArg (fun xs : List ℕ => xs[k]?) h
  simp only [faceCode, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.some.injEq, hek] at hh
  cases h₀ : f i <;> cases h₁ : f' i <;>
    simp [CompilerBounds_private_coordinateCode, h₀, h₁, Fin.ext_iff] at hh ⊢
  exact hh

structure Mark (u g : ℕ) where
  key : RawFace u g
  limits : ℕ × ℕ
  code : List ℕ
  code_correct : code = faceCode key

def CompilerBounds_private_makeMark (key : RawFace u g) (limits : ℕ × ℕ) : Mark u g :=
  ⟨key, limits, faceCode key, rfl⟩

def CompilerBounds_private_nodeWeight (primes : Array ℕ) (i : Axis g) (v : Node u g) : ℕ :=
  primeAt primes i (get v i)

theorem CompilerBounds_private_nodeWeight_correct (a : Addresses n u g) (i : Axis g) (v : Node u g) :
    CompilerBounds_private_nodeWeight (primeTable u g) i v = a.weight i v := by
  rw [CompilerBounds_private_nodeWeight, primeAt_correct, Addresses.weight, Addresses.site, gridSite_val]

def CompilerBounds_private_pairMark (primes : Array ℕ) (axis : Axis g) (v w : Node u g) : Mark u g :=
  let p := CompilerBounds_private_nodeWeight primes axis v
  let q := CompilerBounds_private_nodeWeight primes axis w
  CompilerBounds_private_makeMark (rawLine axis v) (min p q, max p q)

theorem CompilerBounds_private_pairMark_correct (a : Addresses n u g) (T : a.LineTest)
    (axis : Axis g) (v w : Node u g) (h : v ≠ w)
    (ha : T.direction = axis) (hb : T.base = v) (he : T.ends = {v,w}) :
    faceIso a (CompilerBounds_private_pairMark (primeTable u g) axis v w).key = T.face ∧
      (CompilerBounds_private_pairMark (primeTable u g) axis v w).limits = (T.lower, T.upper) := by
  have hB := T.pair_bounds h he
  rw [ha] at hB
  refine ⟨?_, ?_⟩
  · simp [CompilerBounds_private_pairMark, CompilerBounds_private_makeMark, rawLine_correct, LineTest.face, ha, hb]
  · simp [CompilerBounds_private_pairMark, CompilerBounds_private_makeMark, CompilerBounds_private_nodeWeight_correct a, hB.1, hB.2]

def CompilerBounds_private_clauseMark (a : Addresses n u g) (primes : Array ℕ)
    (sites : List (Node u g)) (c : Triple n) : Mark u g :=
  let v := a.onPlane (some ∘ c)
  let p := CompilerBounds_private_nodeWeight primes none (v 0)
  let q := CompilerBounds_private_nodeWeight primes none (v 1)
  let r := CompilerBounds_private_nodeWeight primes none (v 2)
  let f := rawLine none (v 0)
  CompilerBounds_private_makeMark f (min p (min q r), fullWeight primes sites f)

theorem CompilerBounds_private_clauseMark_correct (a : Addresses n u g) (c : Triple n) :
    faceIso a (CompilerBounds_private_clauseMark a (primeTable u g) (activeNodes a) c).key = (a.clauseTest c).face ∧
      (CompilerBounds_private_clauseMark a (primeTable u g) (activeNodes a) c).limits =
        ((a.clauseTest c).lower, (a.clauseTest c).upper) := by
  classical
  let v := a.onPlane (some ∘ c)
  let T := a.clauseTest c
  have he : T.ends = {v 0, v 1, v 2} := rfl
  have hi : T.direction = none := rfl
  have hW : T.weights = {a.weight none (v 0), a.weight none (v 1), a.weight none (v 2)} := by
    simp [LineTest.weights, he, hi]
  have hl : T.lower = min (a.weight none (v 0)) (min (a.weight none (v 1)) (a.weight none (v 2))) := by
    have hm := Finset.min'_mem _ T.weights_nonempty
    change T.lower ∈ T.weights at hm
    rw [hW] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h0 := T.lower_le_weight (show v 0 ∈ T.ends by simp [he])
    have h1 := T.lower_le_weight (show v 1 ∈ T.ends by simp [he])
    have h2 := T.lower_le_weight (show v 2 ∈ T.ends by simp [he])
    rw [hi] at h0 h1 h2
    refine le_antisymm (le_min h0 (le_min h1 h2)) ?_
    rcases hm with hm | hm | hm
    · rw [hm]
      exact min_le_left _ _
    · rw [hm]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [hm]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have heq : faceIso a (rawLine none (v 0)) = T.face := rawLine_correct a none _
  have hu : fullWeight (primeTable u g) (activeNodes a) (rawLine none (v 0)) = T.upper := by
    rw [fullWeight_correct, heq, a.fullWeight_marked, LineTest.upper, a.clauseTest_card c]
    rfl
  exact ⟨heq, by
    change (min (CompilerBounds_private_nodeWeight _ none (v 0)) (min (CompilerBounds_private_nodeWeight _ none (v 1)) (CompilerBounds_private_nodeWeight _ none (v 2))),
      fullWeight _ _ (rawLine none (v 0))) = (T.lower, T.upper)
    simp only [CompilerBounds_private_nodeWeight_correct a, hl, hu]⟩

def computeMark (a : Addresses n u g) (primes : Array ℕ) (sites : List (Node u g))
    {F : List (Triple n)} (t : a.Instruction F) : Mark u g :=
  match t with
  | .copy v l hc hr =>
    let w := a.parent v l hc hr
    CompilerBounds_private_pairMark primes (some w.coordinate) v w.node
  | .sign v j k _ =>
    let s := a.onPlane (signTuple v j k)
    CompilerBounds_private_pairMark primes none (s j) (s k)
  | .clause c _ => CompilerBounds_private_clauseMark a primes sites c

theorem computeMark_correct (a : Addresses n u g) {F : List (Triple n)}
    (t : a.Instruction F) :
    faceIso a (computeMark a (primeTable u g) (activeNodes a) t).key = (t.test a).face ∧
    (computeMark a (primeTable u g) (activeNodes a) t).limits = ((t.test a).lower, (t.test a).upper) := by
  classical
  cases t with
  | copy v l hc hr =>
    let w := a.parent v l hc hr
    have hn : v ≠ w.node := by
      intro h
      have hh := w.descends
      rw [← h] at hh
      omega
    exact CompilerBounds_private_pairMark_correct a (a.copyTest v l hc hr) (some w.coordinate) v w.node hn rfl rfl rfl
  | sign v j k h =>
    let s := a.onPlane (signTuple v j k)
    exact CompilerBounds_private_pairMark_correct a (a.signTest v j k h) none (s j) (s k)
      (fun he => h (congrArg Prod.fst he)) rfl rfl rfl
  | clause c _ => exact CompilerBounds_private_clauseMark_correct a c

def marks (a : Addresses n u g) (primes : Array ℕ) (sites : List (Node u g))
    (F : List (Triple n)) : List (Mark u g) :=
  (instructions a sites F).map (computeMark a primes sites)

def intervalBounds (primes : Array ℕ) (sites : List (Node u g)) (ms : List (Mark u g))
    (f : RawFace u g) : ℕ × ℕ :=
  let code := faceCode f
  match ms.find? (fun m => m.code == code) with
  | some m => m.limits
  | none => (0, fullWeight primes sites f)

/-- Looking up any matching marking is sound by the existing agreement theorem.
If no instruction marks the face, compute precisely its full weight. -/
theorem intervalBounds_correct (a : Addresses n u g) (F : List (Triple n)) (f : RawFace u g) :
    intervalBounds (primeTable u g) (activeNodes a)
      (marks a (primeTable u g) (activeNodes a) F) f = a.bounds F (faceIso a f) := by
  classical
  let ms := marks a (primeTable u g) (activeNodes a) F
  change intervalBounds (primeTable u g) (activeNodes a) ms f = _
  unfold intervalBounds
  dsimp only
  split
  · rename_i m hm
    have he := List.find?_some hm
    have hkey : m.key = f := faceCode_injective (by simpa [m.code_correct] using he)
    have hmem := List.mem_of_find?_eq_some hm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hface, hlimits⟩ := computeMark_correct a t
    rw [hkey] at hface
    rw [hface, a.bounds_test t]
    exact hlimits
  · rename_i hn
    have hnot : ¬ a.Marked F (faceIso a f) := by
      rintro ⟨t, ht⟩
      let m := computeMark a (primeTable u g) (activeNodes a) t
      have hm : m ∈ ms := List.mem_map.mpr ⟨t, instructions_complete a F t, rfl⟩
      have he : m.key = f := (faceIso a).injective ((computeMark_correct a t).1.trans ht)
      have := List.find?_eq_none.mp hn m hm
      simp [m.code_correct, he] at this
    simp [Addresses.bounds, hnot, fullWeight_correct]

end ExplicitDivision.Compiler
