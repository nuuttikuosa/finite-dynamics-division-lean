module

public import Mathlib
public import ExplicitDivision.StoreTriples
public import ExplicitDivision.MarkedIntervalsSpec

/-! Write a key and its two interval limits in the format read by
scanMarkedIntervals. The output preserves duplicates and insertion order. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def NumericMark.keyTriple (m : NumericMark) : KeyTriple := (m.key,m.lower,m.upper)

theorem numericMarksAt_iff_tripleRowsAt (s : Store) (a : ℕ) (ms : List NumericMark) :
    NumericMarksAt s a ms ↔ TripleRowsAt s a (ms.map NumericMark.keyTriple) := by
  constructor
  · intro hm i hi
    have h : i < ms.length := by simpa only [List.length_map] using hi
    have hm' := hm i h
    change NatWords s (a+3*i) (KeyTriple.words (ms.map NumericMark.keyTriple)[i])
    rw [List.getElem_map]
    exact hm'
  · intro hm i hi
    have h : i < (ms.map NumericMark.keyTriple).length := by simpa only [List.length_map] using hi
    have hm' := hm i h
    change NatWords s (a+3*i) (KeyTriple.words (ms.map NumericMark.keyTriple)[i]) at hm'
    rwa [List.getElem_map] at hm'

def prepareMarkWords : Program :=
  .seq (.assign 89 (.reg 78)) (.seq (.assign 90 (.reg 72)) (.assign 91 (.reg 73)))

def pushNumericMark : Program := .seq prepareMarkWords pushKeyTriple

theorem pushNumericMark_scanFree : ScanFree pushNumericMark :=
  ⟨⟨trivial,trivial,trivial⟩,pushKeyTriple_scanFree⟩

theorem pushNumericMark_correct_bounded (B : ℕ) (s : Store) (m : NumericMark)
    (hbase : 95 < s 74) (hspan : s 74+3 ≤ B) (hcnt : s 75+1 ≤ B)
    (hk : s 78 = m.key) (hl : s 72 = m.lower) (hu : s 73 = m.upper) :
    let t := pushNumericMark.eval s
    (NatWords t (s 74) m.words ∧ t 74 = s 74+3 ∧ t 75 = s 75+1 ∧
      ∀ r, TripleWriterKeeps r → r ≠ 89 → r ≠ 90 → r ≠ 91 →
        (r < s 74 ∨ s 74+3 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s pushNumericMark := by
  let t := prepareMarkWords.eval s
  have hB : 95 ≤ B := by omega
  have htF (r : ℕ) (h1 : r ≠ 89) (h2 : r ≠ 90) (h3 : r ≠ 91) : t r = s r := by
    simp [t,prepareMarkWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,h1,h2,h3]
  have ht74 : t 74 = s 74 := htF _ (by decide) (by decide) (by decide)
  have ht75 : t 75 = s 75 := htF _ (by decide) (by decide) (by decide)
  have hb : ProgramBoundedIn B s prepareMarkWords :=
    ⟨⟨show 89 ≤ B by omega,show 78 ≤ B by omega⟩,⟨show 90 ≤ B by omega,show 72 ≤ B by omega⟩,
      show 91 ≤ B by omega,show 73 ≤ B by omega⟩
  have h := pushKeyTriple_correct_bounded B t m.keyTriple (by rwa [ht74]) (by rwa [ht74])
    (by rwa [ht75]) (by simp [t,prepareMarkWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,NumericMark.keyTriple,hk])
    (by simp [t,prepareMarkWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,NumericMark.keyTriple,hl])
    (by simp [t,prepareMarkWords,eval_seq,eval_assign,Expr.eval,writeReg_diff,NumericMark.keyTriple,hu])
  simp only [pushNumericMark,eval_seq,programBoundedIn_seq_iff]
  have hd := h.1.1
  rw [ht74] at hd
  exact ⟨⟨hd,h.1.2.1.trans (congrArg (·+3) ht74),h.1.2.2.1.trans (congrArg (·+1) ht75),
    fun r hr h1 h2 h3 hout => (h.1.2.2.2 r hr (by rwa [ht74])).trans (htF r h1 h2 h3)⟩,hb,h.2⟩

theorem pushNumericMark_append {B a : ℕ} {s : Store} {xs : List NumericMark} {m : NumericMark}
    (h : NumericMarksAt s a xs) (ha : s 74 = a+3*xs.length) (hbase : 95 < a)
    (hspan : s 74+3 ≤ B) (hcnt : s 75+1 ≤ B)
    (hk : s 78 = m.key) (hl : s 72 = m.lower) (hu : s 73 = m.upper) :
    let t := pushNumericMark.eval s
    (NumericMarksAt t a (xs++[m]) ∧ t 74 = a+3*(xs++[m]).length ∧ t 75 = s 75+1 ∧
      ∀ r, TripleWriterKeeps r → r ≠ 89 → r ≠ 90 → r ≠ 91 →
        (r < s 74 ∨ s 74+3 ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s pushNumericMark := by
  have hh := pushNumericMark_correct_bounded B s m (by omega) hspan hcnt hk hl hu
  let u := pushNumericMark.eval s
  have hp : NumericMarksAt u a xs := by
    intro i hi
    apply (h i hi).frame
    intro j hj
    have hj' : j < 3 := by simpa [NumericMark.words] using hj
    exact hh.1.2.2.2 _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hx : NatWords u (a+3*(xs.map NumericMark.keyTriple).length) (KeyTriple.words m.keyTriple) := by
    simp only [List.length_map,← ha]
    exact hh.1.1
  have hp' := TripleRowsAt.snoc ((numericMarksAt_iff_tripleRowsAt _ _ _).mp hp) m.keyTriple hx
  have hf : NumericMarksAt u a (xs++[m]) := by
    apply (numericMarksAt_iff_tripleRowsAt _ _ _).mpr
    simpa only [List.map_append,List.map_cons,List.map_nil] using hp'
  exact ⟨⟨hf,by rw [hh.1.2.1,ha]; simp; omega,hh.1.2.2.1,hh.1.2.2.2⟩,hh.2⟩

end ExplicitDivision.TheoremOne
