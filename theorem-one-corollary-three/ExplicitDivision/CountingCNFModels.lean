module

public import Mathlib
public import ExplicitDivision.CountingVerifierMachine
public import NPComplete.CookLevin.Tableau.TableauVarRange

/-! Finite models of a CNF. Assignments are false outside the variables read
by the formula, so sparse layouts do not create free choices. -/

@[expose] public section

namespace ExplicitDivision.Counting

open NPComplete.SAT NPComplete.CookLevin

def CNFOccurs (φ : CNF) (i : ℕ) : Prop :=
  ∃ c ∈ φ.clauses, ∃ l ∈ c.lits, l.var = i

def CNFSatisfies (φ : CNF) (a : Literal.Assignment) : Prop :=
  ∀ c ∈ φ.clauses, c.Satisfied a

abbrev CNFModels (φ : CNF) :=
  { a : Literal.Assignment // CNFSatisfies φ a ∧ ∀ i, ¬ CNFOccurs φ i → a i = false }

noncomputable def countCNF (φ : CNF) : ℕ := Nat.card (CNFModels φ)

theorem literal_eval_congr_var {a b : Literal.Assignment} (l : Literal)
    (h : a l.var = b l.var) : l.eval a = l.eval b := by
  cases l <;> simp only [Literal.var,Literal.eval] at h ⊢ <;> rw [h]

theorem cnfSat_congr {φ : CNF} {a b : Literal.Assignment}
    (h : ∀ i, CNFOccurs φ i → a i = b i) : CNFSatisfies φ a ↔ CNFSatisfies φ b := by
  have one {u v : Literal.Assignment} (h' : ∀ i, CNFOccurs φ i → u i = v i)
      (hs : CNFSatisfies φ u) : CNFSatisfies φ v := by
    intro c hc
    obtain ⟨l,hl,he⟩ := hs c hc
    exact ⟨l,hl,(literal_eval_congr_var l (h' l.var ⟨c,hc,l,hl,rfl⟩)).symm.trans he⟩
  exact ⟨one h,one (fun i hi => (h i hi).symm)⟩

noncomputable def normalizeCNF (φ : CNF) (a : Literal.Assignment) : Literal.Assignment :=
  fun i => open Classical in if CNFOccurs φ i then a i else false

theorem normalizeCNF_on {φ : CNF} {a : Literal.Assignment} {i : ℕ} (hi : CNFOccurs φ i) :
    normalizeCNF φ a i = a i := by
  classical
  simp [normalizeCNF,hi]

theorem normalizeCNF_off {φ : CNF} {a : Literal.Assignment} {i : ℕ} (hi : ¬ CNFOccurs φ i) :
    normalizeCNF φ a i = false := by
  classical
  simp [normalizeCNF,hi]

noncomputable def modelOfSat {φ : CNF} {a : Literal.Assignment} (h : CNFSatisfies φ a) :
    CNFModels φ :=
  ⟨normalizeCNF φ a,(cnfSat_congr (fun _ hi => normalizeCNF_on hi)).mpr h,
    fun _ hi => normalizeCNF_off hi⟩

theorem cnfModels_ext {φ : CNF} {a b : CNFModels φ}
    (h : ∀ i, CNFOccurs φ i → a.val i = b.val i) : a = b := by
  classical
  apply Subtype.ext
  funext i
  by_cases hi : CNFOccurs φ i
  · exact h i hi
  · exact (a.property.2 i hi).trans (b.property.2 i hi).symm

def cnfModels_mem_equiv (φ ψ : CNF) (h : ∀ c, c ∈ φ.clauses ↔ c ∈ ψ.clauses) :
    CNFModels φ ≃ CNFModels ψ := by
  have hocc (i : ℕ) : CNFOccurs φ i ↔ CNFOccurs ψ i := by simp only [CNFOccurs,h]
  have hsat (a : Literal.Assignment) : CNFSatisfies φ a ↔ CNFSatisfies ψ a := by
    simp only [CNFSatisfies,h]
  exact Equiv.subtypeEquivRight fun a => by simp only [hsat,hocc]

theorem cnfOccurrences_execMap (φ : CNF) (m : ℕ → ℕ) (v : ℕ) :
    CNFOccurs (execMapCNF m φ) v ↔ ∃ i, CNFOccurs φ i ∧ m i = v := by
  have hm (l : Literal) : (execMapLiteral m l).var = m l.var := by
    cases l <;> rfl
  constructor
  · rintro ⟨c,hc,l,hl,he⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ⟨a.var,⟨d,hd,a,ha,rfl⟩,(hm a).symm.trans he⟩
  · rintro ⟨i,⟨c,hc,l,hl,rfl⟩,he⟩
    exact ⟨execMapClause m c,List.mem_map.mpr ⟨c,hc,rfl⟩,execMapLiteral m l,
      List.mem_map.mpr ⟨l,hl,rfl⟩,(hm l).trans he⟩

theorem cnfSat_execMap (φ : CNF) (m : ℕ → ℕ) (a : Literal.Assignment) :
    CNFSatisfies (execMapCNF m φ) a ↔ CNFSatisfies φ (a ∘ m) := by
  have hm (l : Literal) : (execMapLiteral m l).eval a = l.eval (a ∘ m) := by
    cases l <;> rfl
  constructor
  · intro hs c hc
    have hh := hs (execMapClause m c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨l,hl,he⟩ := hh
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact ⟨b,hb,(hm b).symm.trans he⟩
  · intro hs c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,he⟩ := hs b hb
    exact ⟨execMapLiteral m l,List.mem_map.mpr ⟨l,hl,rfl⟩,(hm l).trans he⟩

noncomputable def cnfModels_rename (φ : CNF) (m inv : ℕ → ℕ)
    (hinv : ∀ i, CNFOccurs φ i → inv (m i) = i) : CNFModels (execMapCNF m φ) ≃ CNFModels φ where
  toFun a := modelOfSat ((cnfSat_execMap φ m a.val).mp a.property.1)
  invFun a := modelOfSat (a := a.val ∘ inv) (by
    apply (cnfSat_execMap _ _ _).mpr
    apply (cnfSat_congr (a := a.val) (b := (a.val ∘ inv) ∘ m) (fun i hi => by
      simp only [Function.comp_apply,hinv i hi])).mp
    exact a.property.1)
  left_inv a := by
    apply cnfModels_ext
    intro i hi
    obtain ⟨j,hj,hij⟩ := (cnfOccurrences_execMap _ _ _).mp hi
    subst i
    change normalizeCNF (execMapCNF m φ) (normalizeCNF φ (a.val ∘ m) ∘ inv) (m j) = a.val (m j)
    rw [normalizeCNF_on hi,Function.comp_apply,hinv j hj,normalizeCNF_on hj]
    rfl
  right_inv a := by
    apply cnfModels_ext
    intro i hi
    have hm := (cnfOccurrences_execMap φ m (m i)).mpr ⟨i,hi,rfl⟩
    change normalizeCNF φ (normalizeCNF (execMapCNF m φ) (a.val ∘ inv) ∘ m) i = a.val i
    rw [normalizeCNF_on hi,Function.comp_apply,normalizeCNF_on hm,Function.comp_apply,hinv i hi]

end ExplicitDivision.Counting

