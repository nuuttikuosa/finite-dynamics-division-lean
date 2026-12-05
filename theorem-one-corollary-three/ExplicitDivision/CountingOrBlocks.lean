module

public import Mathlib
public import ExplicitDivision.CountingCNFModels

/-! A sequence of gates represents a clause by its prefix disjunctions.
Each output bit is forced, including the zero at the start of the sequence. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.SAT NPComplete.CookLevin

def ThreeListSat (cs : List ThreeClause) (a : Literal.Assignment) : Prop :=
  ∀ c ∈ cs, c.Satisfied a

def forceBit (b : Literal) : ThreeClause := ⟨b,b,b⟩

@[simp] theorem forceBit_sat (a : Literal.Assignment) (b : Literal) :
    (forceBit b).Satisfied a ↔ b.eval a = true := by simp [forceBit,ThreeClause.Satisfied]

theorem threeListSat_append (cs ds : List ThreeClause) (a : Literal.Assignment) :
    ThreeListSat (cs ++ ds) a ↔ ThreeListSat cs a ∧ ThreeListSat ds a := by
  simp only [ThreeListSat,List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc),fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h,g⟩ c (hc | hc)
    · exact h c hc
    · exact g c hc

theorem threeListSat_congr {cs : List ThreeClause} {a d : Literal.Assignment}
    (h : ∀ c ∈ cs, ∀ l ∈ c.literals, a l.var = d l.var) :
    ThreeListSat cs a ↔ ThreeListSat cs d := by
  have he (c : ThreeClause) (hc : c ∈ cs) : c.Satisfied a ↔ c.Satisfied d := by
    unfold ThreeClause.Satisfied
    rw [literal_eval_congr_var c.l1 (h c hc _ (by simp [ThreeClause.literals])),
      literal_eval_congr_var c.l2 (h c hc _ (by simp [ThreeClause.literals])),
      literal_eval_congr_var c.l3 (h c hc _ (by simp [ThreeClause.literals]))]
  exact ⟨fun hs c hc => (he c hc).mp (hs c hc),fun hs c hc => (he c hc).mpr (hs c hc)⟩

def clauseLadder (k : ℕ) : List Literal → List ThreeClause
  | [] => [forceBit (.pos k)]
  | l :: ls => orGate3 (.pos k) l (k+1) ++ clauseLadder (k+1) ls

def clauseBlock (k : ℕ) (ls : List Literal) : List ThreeClause :=
  forceBit (.neg k) :: clauseLadder k ls

def prefixValue (a : Literal.Assignment) (ls : List Literal) (j : ℕ) : Bool :=
  (ls.take j).any fun l => l.eval a

theorem prefixValue_full_iff (a : Literal.Assignment) (ls : List Literal) :
    prefixValue a ls ls.length = true ↔ (Clause.mk ls).Satisfied a := by
  simp [prefixValue,Clause.Satisfied,List.any_eq_true]

theorem prefixValue_congr {a d : Literal.Assignment} {ls : List Literal}
    (h : ∀ l ∈ ls, a l.var = d l.var) (j : ℕ) : prefixValue a ls j = prefixValue d ls j := by
  unfold prefixValue
  have one (xs : List Literal) (hs : ∀ l ∈ xs, l.eval a = l.eval d) :
      xs.any (Literal.eval a) = xs.any (Literal.eval d) := by
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      rw [List.any_cons,List.any_cons,hs l (by simp),ih (fun u hu => hs u (by simp [hu]))]
  exact one _ (fun l hl => literal_eval_congr_var l (h l (List.mem_of_mem_take hl)))

theorem prefixValue_succ (a : Literal.Assignment) (ls : List Literal) (j : ℕ)
    (hj : j < ls.length) :
    prefixValue a ls (j+1) = (prefixValue a ls j || ls[j].eval a) := by
  rw [prefixValue,prefixValue,List.take_succ_eq_append_getElem hj,List.any_append]
  simp

theorem CountingOrBlocks_private_clauseLadder_correct (a : Literal.Assignment) (k : ℕ) (ls : List Literal) :
    ThreeListSat (clauseLadder k ls) a ↔
      (∀ j (hj : j < ls.length), a (k+(j+1)) = (a (k+j) || ls[j].eval a)) ∧
        a (k+ls.length) = true := by
  induction ls generalizing k with
  | nil => simp [clauseLadder,ThreeListSat,Literal.eval]
  | cons l ls ih =>
    rw [clauseLadder,threeListSat_append,ih]
    rw [show ThreeListSat (orGate3 (.pos k) l (k+1)) a ↔ a (k+1) = (a k || l.eval a) from
      orGate3_correct a _ _ _]
    constructor
    · rintro ⟨h,hh,hl⟩
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => simpa
        | succ j =>
          have hj' : j < ls.length := by simpa using hj
          simpa only [List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc,
            Nat.add_comm 1 j,Nat.add_left_comm 1 j] using hh j hj'
      · convert hl using 2 <;> simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · rintro ⟨h,hl⟩
      refine ⟨by simpa using h 0 (by simp),?_,?_⟩
      · intro j hj
        have h' := h (j+1) (by simpa using hj)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'
      · convert hl using 2 <;> simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem clauseBlock_correct (a : Literal.Assignment) (k : ℕ) (ls : List Literal) :
    ThreeListSat (clauseBlock k ls) a ↔
      (∀ j ≤ ls.length, a (k+j) = prefixValue a ls j) ∧ (Clause.mk ls).Satisfied a := by
  have first : ThreeListSat [forceBit (.neg k)] a ↔ a k = false := by
    simp [ThreeListSat,Literal.eval]
  change ThreeListSat ([forceBit (.neg k)] ++ clauseLadder k ls) a ↔ _
  rw [threeListSat_append,first,CountingOrBlocks_private_clauseLadder_correct,← prefixValue_full_iff]
  constructor
  · rintro ⟨h0,hstep,hend⟩
    have h (j : ℕ) (hj : j ≤ ls.length) : a (k+j) = prefixValue a ls j := by
      induction j with
      | zero => simpa [prefixValue] using h0
      | succ j ih => rw [prefixValue_succ a ls j (by omega),hstep j (by omega),ih (by omega)]
    exact ⟨h,(h _ le_rfl).symm.trans hend⟩
  · rintro ⟨h,he⟩
    refine ⟨by simpa [prefixValue] using h 0 (Nat.zero_le _),?_,(h _ le_rfl).trans he⟩
    intro j hj
    rw [h _ (Nat.succ_le_of_lt hj),h j hj.le,prefixValue_succ _ _ _ hj]

theorem CountingOrBlocks_private_orGate3_vars {P : ℕ → Prop} {x y : Literal} {z : ℕ}
    (hx : P x.var) (hy : P y.var) (hz : P z) :
    ∀ c ∈ orGate3 x y z, ∀ l ∈ c.literals, P l.var := by
  have hn (l : Literal) : (negateLiteral l).var = l.var := by cases l <;> rfl
  intro c hc l hl
  simp only [orGate3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp only [ThreeClause.literals,List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;>
      first | exact (hn x).symm ▸ hx
            | exact (hn y).symm ▸ hy
            | exact hx
            | exact hy
            | exact hz

theorem clauseLadder_bounded {k : ℕ} {ls : List Literal} (h : ∀ l ∈ ls, l.var < k) :
    ∀ c ∈ clauseLadder k ls, ∀ l ∈ c.literals, l.var < k+ls.length+1 := by
  induction ls generalizing k with
  | nil =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    intro l hl
    have he : l = .pos k := by simpa [forceBit,ThreeClause.literals] using hl
    subst l
    simp [Literal.var]
  | cons x ls ih =>
    intro c hc l hl
    rw [clauseLadder,List.mem_append] at hc
    rcases hc with hc | hc
    · have hlen : ls.length+1 = (x::ls).length := rfl
      exact CountingOrBlocks_private_orGate3_vars (P := fun i => i < k+(x::ls).length+1)
        (by simp only [Literal.var]; omega)
        ((h x (by simp)).trans (by omega)) (by omega) c hc l hl
    · have hi := ih (k := k+1) (fun d hd => (h d (by simp [hd])).trans (Nat.lt_succ_self _)) c hc l hl
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm 1] using hi

theorem clauseBlock_bounded {k : ℕ} {ls : List Literal} (h : ∀ l ∈ ls, l.var < k) :
    ∀ c ∈ clauseBlock k ls, ∀ l ∈ c.literals, l.var < k+ls.length+1 := by
  intro c hc l hl
  rcases List.mem_cons.mp hc with rfl | hc
  · have he : l = .neg k := by simpa [forceBit,ThreeClause.literals] using hl
    subst l
    simp only [Literal.var]
    omega
  · exact clauseLadder_bounded h c hc l hl

def setBlock (a : Literal.Assignment) (k : ℕ) (ls : List Literal) : Literal.Assignment :=
  fun i => if k ≤ i ∧ i < k+ls.length+1 then prefixValue a ls (i-k) else a i

theorem setBlock_below (a : Literal.Assignment) (k : ℕ) (ls : List Literal) {i : ℕ} (hi : i < k) :
    setBlock a k ls i = a i := by
  simp [setBlock,show ¬k ≤ i by omega]

theorem setBlock_inside (a : Literal.Assignment) (k : ℕ) (ls : List Literal) {j : ℕ}
    (hj : j ≤ ls.length) :
    setBlock a k ls (k+j) = prefixValue a ls j := by
  simp [setBlock,show k+j < k+ls.length+1 by omega]

theorem setBlock_sat (a : Literal.Assignment) (k : ℕ) (ls : List Literal)
    (hb : ∀ l ∈ ls, l.var < k) (hs : (Clause.mk ls).Satisfied a) :
    ThreeListSat (clauseBlock k ls) (setBlock a k ls) := by
  have hc : ∀ j, prefixValue (setBlock a k ls) ls j = prefixValue a ls j :=
    fun j => prefixValue_congr (fun l hl => setBlock_below a k ls (hb l hl)) j
  apply (clauseBlock_correct _ _ _).mpr
  exact ⟨fun j hj => (setBlock_inside a k ls hj).trans (hc j).symm,
    (prefixValue_full_iff _ _).mp ((hc ls.length).trans ((prefixValue_full_iff _ _).mpr hs))⟩

theorem clauseBlock_agree {a d : Literal.Assignment} {k : ℕ} {ls : List Literal}
    (hb : ∀ l ∈ ls, l.var < k)
    (h0 : ∀ i < k, a i = d i) (ha : ThreeListSat (clauseBlock k ls) a)
    (hd : ThreeListSat (clauseBlock k ls) d) :
    ∀ i < k+ls.length+1, a i = d i := by
  intro i hi
  by_cases h : i < k
  · exact h0 i h
  · have hi' : i-k ≤ ls.length := by omega
    have hj : k+(i-k) = i := by omega
    rw [← hj,(clauseBlock_correct _ _ _).mp ha |>.1 _ hi',
      (clauseBlock_correct _ _ _).mp hd |>.1 _ hi']
    exact prefixValue_congr (fun l hl => h0 _ (hb l hl)) _

end ExplicitDivision.Counting




