module

public import Mathlib
public import ExplicitDivision.RegularTriplesSpec
public import ExplicitDivision.PaletteProduct

/-! Append one triple to a contiguous numeric arena. The same record
writer works for literal triples and for marked intervals. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def TripleRowsAt (s : Store) (a : ℕ) (xs : List KeyTriple) : Prop :=
  ∀ i (hi : i < xs.length), NatWords s (a+3*i) xs[i].words

theorem TripleRowsAt.snoc {s : Store} {a : ℕ} {xs : List KeyTriple}
    (h : TripleRowsAt s a xs) (x : KeyTriple) (hx : NatWords s (a+3*xs.length) x.words) :
    TripleRowsAt s a (xs++[x]) := by
  intro i hi
  by_cases he : i < xs.length
  · rw [List.getElem_append_left he]
    exact h i he
  · have hi' : i = xs.length := by simpa using (by simp only [List.length_append,List.length_cons,List.length_nil] at hi; omega : i = xs.length)
    subst i
    simpa only [List.getElem_append_right (Nat.le_refl xs.length),
      Nat.sub_self,List.getElem_cons_zero] using hx

def tripleDestination (j : ℕ) : Expr := .add (.reg 74) (.const j)

def pushKeyTriple : Program :=
  .seq (.assignInd (tripleDestination 0) (.reg 89))
    (.seq (.assignInd (tripleDestination 1) (.reg 90))
      (.seq (.assignInd (tripleDestination 2) (.reg 91))
        (.seq (.assign 74 (.add (.reg 74) (.const 3)))
          (.assign 75 (.add (.reg 75) (.const 1))))))

theorem pushKeyTriple_scanFree : ScanFree pushKeyTriple :=
  ⟨trivial,trivial,trivial,trivial,trivial⟩

abbrev TripleWriterKeeps (r : ℕ) : Prop := r ≠ 74 ∧ r ≠ 75

theorem pushKeyTriple_correct_bounded (B : ℕ) (s : Store) (x : KeyTriple)
    (hbase : 95 < s 74) (hspan : s 74+3 ≤ B) (hcnt : s 75+1 ≤ B)
    (h89 : s 89 = x.1) (h90 : s 90 = x.2.1) (h91 : s 91 = x.2.2) :
    let t := pushKeyTriple.eval s
    (NatWords t (s 74) x.words ∧ t 74 = s 74+3 ∧ t 75 = s 75+1 ∧
      ∀ r, TripleWriterKeeps r → (r < s 74 ∨ s 74+3 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s pushKeyTriple := by
  let a := s 74
  have ha : 95 < a := hbase
  have haB : a+3 ≤ B := hspan
  let t := writeReg s a x.1
  let u := writeReg t (a+1) x.2.1
  let v := writeReg u (a+2) x.2.2
  let w := writeReg v 74 (a+3)
  let z := writeReg w 75 (s 75+1)
  have ht (r : ℕ) (hr : r < a ∨ a+3 ≤ r) : t r = s r := writeReg_diff _ _ _ _ (by omega)
  have hu (r : ℕ) (hr : r < a ∨ a+3 ≤ r) : u r = s r :=
    (writeReg_diff _ _ _ _ (by omega)).trans (ht r hr)
  have hv (r : ℕ) (hr : r < a ∨ a+3 ≤ r) : v r = s r :=
    (writeReg_diff _ _ _ _ (by omega)).trans (hu r hr)
  have hw (r : ℕ) (hr : r ≠ 74) (hr' : r < a ∨ a+3 ≤ r) : w r = s r :=
    (writeReg_diff _ _ _ _ hr).trans (hv r hr')
  have hz (r : ℕ) (hr : TripleWriterKeeps r) (ha : r < a ∨ a+3 ≤ r) : z r = s r :=
    (writeReg_diff _ _ _ _ hr.2).trans (hw r hr.1 ha)
  have haddr (q : Store) (h : ∀ r, r < a ∨ a+3 ≤ r → q r = s r) (j : ℕ) (hj : j < 3) :
      (tripleDestination j).eval q = a+j ∧ ExprBoundedIn B q (tripleDestination j) := by
    have h74 := h 74 (Or.inl (by omega))
    refine ⟨by simp [tripleDestination,Expr.eval,h74,a],?_⟩
    change 74 ≤ B ∧ j ≤ B ∧ q 74+j ≤ B
    rw [h74]
    change a+3 ≤ B at haB
    change 74 ≤ B ∧ j ≤ B ∧ a+j ≤ B
    omega
  have h₀ := haddr s (fun _ _ => rfl) 0 (by decide)
  have h₁ := haddr t ht 1 (by decide)
  have h₂ := haddr u hu 2 (by decide)
  have h0 : (Program.assignInd (tripleDestination 0) (.reg 89)).eval s = t := by
    simp [Program.eval,Expr.eval,h₀.1,h89,t]
  have h1 : (Program.assignInd (tripleDestination 1) (.reg 90)).eval t = u := by
    simp [Program.eval,Expr.eval,h₁.1,ht 90 (Or.inl (by omega)),h90,u]
  have h2 : (Program.assignInd (tripleDestination 2) (.reg 91)).eval u = v := by
    simp [Program.eval,Expr.eval,h₂.1,hu 91 (Or.inl (by omega)),h91,v]
  have h3 : (Program.assign 74 (.add (.reg 74) (.const 3))).eval v = w := by
    simp [w,eval_assign,Expr.eval,hv 74 (Or.inl (by omega)),a]
  have h4 : (Program.assign 75 (.add (.reg 75) (.const 1))).eval w = z := by
    simp [z,eval_assign,Expr.eval,hw 75 (by decide) (Or.inl (by omega))]
  have hW : NatWords z a x.words := by
    intro i hi
    have hi' : i < 3 := by simpa [KeyTriple.words] using hi
    interval_cases i <;> simp [KeyTriple.words,z,w,v,u,t,writeReg_diff,
      show a ≠ a+1 by omega,show a ≠ a+2 by omega,show a+1 ≠ a+2 by omega,
      show a ≠ 74 by omega,show a ≠ 75 by omega,
      show a+1 ≠ 74 by omega,show a+1 ≠ 75 by omega,
      show a+2 ≠ 74 by omega,show a+2 ≠ 75 by omega]
  simp only [pushKeyTriple,eval_seq,programBoundedIn_seq_iff,h0,h1,h2,h3,h4]
  refine ⟨⟨hW,by simp [z,w,a,writeReg_diff],by simp [z],hz⟩,?_,?_,?_,?_,?_⟩
  · exact ⟨h₀.2,show 89 ≤ B by omega,by rw [h₀.1]; omega⟩
  · exact ⟨h₁.2,show 90 ≤ B by omega,by rw [h₁.1]; omega⟩
  · exact ⟨h₂.2,show 91 ≤ B by omega,by rw [h₂.1]; omega⟩
  · change 74 ≤ B ∧ 74 ≤ B ∧ 3 ≤ B ∧ v 74+3 ≤ B
    rw [hv 74 (Or.inl (by omega))]
    omega
  · change 75 ≤ B ∧ 75 ≤ B ∧ 1 ≤ B ∧ w 75+1 ≤ B
    rw [hw 75 (by decide) (Or.inl (by omega))]
    omega

theorem pushKeyTriple_append {B a : ℕ} {s : Store} {xs : List KeyTriple} {x : KeyTriple}
    (h : TripleRowsAt s a xs) (ha : s 74 = a+3*xs.length) (hbase : 95 < a)
    (hspan : s 74+3 ≤ B) (hcnt : s 75+1 ≤ B)
    (h89 : s 89 = x.1) (h90 : s 90 = x.2.1) (h91 : s 91 = x.2.2) :
    let t := pushKeyTriple.eval s
    TripleRowsAt t a (xs++[x]) ∧ t 74 = a+3*(xs++[x]).length ∧ t 75 = s 75+1 ∧
      (∀ r, TripleWriterKeeps r → (r < s 74 ∨ s 74+3 ≤ r) → t r = s r) ∧
      ProgramBoundedIn B s pushKeyTriple := by
  obtain ⟨⟨hrow,h74,h75,hframe⟩,hb⟩ :=
    pushKeyTriple_correct_bounded B s x (by omega) hspan hcnt h89 h90 h91
  refine ⟨TripleRowsAt.snoc (fun i hi => (h i hi).frame (fun j hj => ?_)) x (ha ▸ hrow),
    by rw [h74,ha]; simp; omega,h75,hframe,hb⟩
  have hj' : j < 3 := by simpa [KeyTriple.words] using hj
  apply hframe
  · exact ⟨by omega,by omega⟩
  · exact Or.inl (by omega)

end ExplicitDivision.TheoremOne
