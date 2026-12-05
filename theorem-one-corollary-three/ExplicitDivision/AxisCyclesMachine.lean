module

public import Mathlib
public import ExplicitDivision.PlanCycleWriter
public import ExplicitDivision.ExpandDescriptors

/-! Each block of the computed prime palette becomes one divisor cycle.
The last block represents the plane and has three labels. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def loadAxisSlice : Program :=
  .seq (.assign 65 (.add (.reg 83) (.mul (.reg 84) (.reg 81))))
    (.ifNZ (.eq (.add (.reg 81) (.const 1)) (.reg 82))
      (.assign 66 (.const 3)) (.assign 66 (.reg 84)))

def readAxisProduct : Program := .seq loadAxisSlice paletteProduct

def writeAxisCycle : Program := .seq readAxisProduct appendDivisorCycle

def writeAxisCycles : Program := forCnt 81 82 writeAxisCycle

theorem readAxisProduct_scanFree : ScanFree readAxisProduct :=
  ⟨⟨trivial,trivial,trivial⟩,paletteProduct_scanFree⟩

theorem writeAxisCycle_scanFree : ScanFree writeAxisCycle :=
  ⟨readAxisProduct_scanFree, appendDivisorCycle_scanFree⟩

theorem writeAxisCycles_scanFree : ScanFree writeAxisCycles := ScanFree_forCnt writeAxisCycle_scanFree

abbrev AxisProductKeeps (r : ℕ) : Prop := r ≠ 65 ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 68

theorem readAxisProduct_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hs : StoreValuesLe B s) (hbase : planScratchEnd < s 83) (hi : s 81 < s 82)
    (hlen : xs.length = if s 81+1 = s 82 then 3 else s 84)
    (hcap : s 83+s 84*s 81+xs.length ≤ B)
    (hread : NatWords s (s 83+s 84*s 81) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hprod : xs.prod ≤ B) :
    let t := readAxisProduct.eval s
    (t 67 = xs.prod ∧ ∀ r, AxisProductKeeps r → t r = s r) ∧
      ProgramBoundedIn B s readAxisProduct := by
  let base := s 83+s 84*s 81
  let t := loadAxisSlice.eval s
  have h95 : 95 ≤ B := by change 95 < s 83 at hbase; omega
  have h65 : t 65 = base := by
    by_cases h : s 81+1 = s 82 <;>
      simp [t, loadAxisSlice, eval_seq, eval_assign, Expr.eval, writeReg_diff,h,base]
  have h66 : t 66 = xs.length := by
    by_cases h : s 81+1 = s 82 <;>
      simp [t, loadAxisSlice, eval_seq, eval_assign, Expr.eval, writeReg_diff,h,hlen]
  have htF (r : ℕ) (h65 : r ≠ 65) (h66 : r ≠ 66) : t r = s r := by
    by_cases h : s 81+1 = s 82 <;>
      simp [t, loadAxisSlice,eval_seq,eval_assign,Expr.eval,writeReg_diff,h,h65,h66]
  have hthen : ProgramBoundedIn B s loadAxisSlice := by
    have h82 := hs 82
    bounded_simp [loadAxisSlice]
    omega
  have htS := program_eval_storeValuesLe s loadAxisSlice (by omega) hs hthen
    (by exact ⟨trivial,trivial,trivial⟩)
  have htRead : NatWords t (t 65) xs := by
    rw [h65]
    apply hread.frame
    intro i hi'
    have hh : 95 < base+i := by change 95 < s 83 at hbase; unfold base; omega
    exact htF _ (by omega) (by omega)
  obtain ⟨⟨he,hf⟩,hb⟩ := paletteProduct_correct_bounded B t xs htS
    (by change 95 < s 83 at hbase; rw [h65]; unfold base; omega) h66
    (by change base+xs.length ≤ B at hcap; rwa [h65]) htRead hpos hprod
  simp only [readAxisProduct, eval_seq, programBoundedIn_seq_iff]
  exact ⟨⟨he, fun r hr => (hf r hr.2.2.1 hr.2.2.2).trans (htF r hr.1 hr.2.1)⟩, hthen, hb⟩

abbrev AxisCycleKeeps (r : ℕ) : Prop := AxisProductKeeps r ∧ r ≠ 79 ∧ r ≠ 80

theorem writeAxisCycle_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hs : StoreValuesLe B s) (hbase : planScratchEnd < s 83) (hi : s 81 < s 82)
    (hlen : xs.length = if s 81+1 = s 82 then 3 else s 84)
    (hcap : s 83+s 84*s 81+xs.length ≤ B)
    (hread : NatWords s (s 83+s 84*s 81) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hprod : xs.prod ≤ B)
    (ha : planScratchEnd < s 79) (hab : s 79+1 ≤ s 80) (hb : s 80+2 ≤ B) :
    let t := writeAxisCycle.eval s
    (t 79 = s 79+1 ∧ t 80 = s 80+2 ∧ t (s 79) = xs.prod ∧
      t (s 80) = xs.prod ∧ t (s 80+1) = 1 ∧
      ∀ r, AxisCycleKeeps r → r ≠ s 79 → r ≠ s 80 → r ≠ s 80+1 → t r = s r) ∧
    ProgramBoundedIn B s writeAxisCycle := by
  let t := readAxisProduct.eval s
  obtain ⟨⟨hf,hframe⟩,htB⟩ := readAxisProduct_correct_bounded B s xs hs hbase hi hlen hcap hread hpos hprod
  have htS := program_eval_storeValuesLe s readAxisProduct (by omega) hs htB readAxisProduct_scanFree
  have ht79 : t 79 = s 79 := hframe 79 (by decide)
  have ht80 : t 80 = s 80 := hframe 80 (by decide)
  have ht67 : t 67 = xs.prod := hf
  have hh := appendDivisorCycle_correct_bounded B t htS (by omega) (by omega) (by omega)
  obtain ⟨⟨h79,h80,ha',hb',hc',hr⟩,huB⟩ := hh
  simp only [writeAxisCycle, eval_seq, programBoundedIn_seq_iff]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,htB,huB⟩
  · simpa only [ht79] using h79
  · simpa only [ht80] using h80
  · simpa only [ht79,ht67] using ha'
  · simpa only [ht80,ht67] using hb'
  · simpa only [ht80] using hc'
  · intro r hr' ha' hb' hc'
    exact (hr r hr'.2.1 hr'.2.2 (by omega) (by omega) (by omega)).trans (hframe _ hr'.1)

def CyclesAt (s : Store) (a b : ℕ) (ds : List ℕ) : Prop :=
  ∀ i (hi : i < ds.length), s (a+i) = ds[i] ∧ s (b+2*i) = ds[i] ∧ s (b+2*i+1) = 1

theorem CyclesAt.divisorData {s : Store} {a b : ℕ} {ds : List ℕ} (h : CyclesAt s a b ds) :
    DivisorData s a ds := fun _ hi => (h _ hi).1

theorem AxisCyclesMachine_private_descriptors_unit_cons (d : ℕ) (ds : List ℕ) :
    descriptorWords ((d :: ds).map fun x => (x,1)) =
      [d,1] ++ descriptorWords (ds.map fun x => (x,1)) := rfl

theorem CyclesAt.descriptorData {s : Store} {a b : ℕ} {ds : List ℕ} (h : CyclesAt s a b ds) :
    DescriptorData s b (ds.map fun d => (d,1)) := by
  induction ds generalizing a b with
  | nil => intro i hi; simp [descriptorWords] at hi
  | cons d ds ih =>
    have hhead : NatWords s b [d,1] := by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have h' := h 0 (by simp)
      interval_cases i <;> simpa using (by first | exact h'.2.1 | exact h'.2.2)
    have htail : CyclesAt s (a+1) (b+2) ds := by
      intro i hi
      have hh := h (i+1) (by simpa)
      simpa only [List.getElem_cons_succ, Nat.mul_succ,
        show a+(i+1) = a+1+i by omega, show b+(2*i+2) = b+2+2*i by omega] using hh
    change NatWords s b _
    rw [AxisCyclesMachine_private_descriptors_unit_cons]
    exact hhead.append (ih htail)

theorem cyclesAt_cons {s : Store} {a b d : ℕ} {ds : List ℕ}
    (ha : s a = d) (hb : s b = d) (h1 : s (b+1) = 1)
    (h : CyclesAt s (a+1) (b+2) ds) : CyclesAt s a b (d::ds) := by
  intro i hi
  cases i with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using ⟨ha,hb,h1⟩
  | succ i =>
    have hh := h i (by simpa using hi)
    simpa only [List.getElem_cons_succ, Nat.mul_succ,
      show a+(i+1) = a+1+i by omega, show b+(2*i+2) = b+2+2*i by omega] using hh

theorem writeAxisCycles_correct_bounded (B : ℕ) (s : Store) (gs : List (List ℕ))
    (hs : StoreValuesLe B s) (hbase : planScratchEnd < s 83) (ha : planScratchEnd < s 79)
    (hn : s 82 = gs.length) (hsep : s 79+gs.length ≤ s 80) (hcap : s 80+2*gs.length ≤ B)
    (hPrime : ∀ i (hi : i < gs.length),
      gs[i].length = (if i+1 = gs.length then 3 else s 84) ∧
      s 83 + s 84*i + gs[i].length ≤ s 79 ∧
      NatWords s (s 83+s 84*i) gs[i] ∧ (∀ x ∈ gs[i], 0 < x) ∧ gs[i].prod ≤ B) :
    let t := writeAxisCycles.eval s
    (CyclesAt t (s 79) (s 80) (gs.map List.prod) ∧
      (∀ r, AxisCycleKeeps r → r ≠ 81 →
        (r < s 79 ∨ s 79+gs.length ≤ r) → (r < s 80 ∨ s 80+2*gs.length ≤ r) → t r = s r)) ∧
      ProgramBoundedIn B s writeAxisCycles := by
  let a := s 79
  let b := s 80
  let n := gs.length
  let Q (t : Store) : Prop := ∀ r, AxisCycleKeeps r → r ≠ 81 →
    (r < a ∨ a+n ≤ r) → (r < b ∨ b+2*n ≤ r) → t r = s r
  let P (k : ℕ) (t : Store) : Prop :=
    t 79 = a+k ∧ t 80 = b+2*k ∧
      ∀ i (hi : i < gs.length), i < k →
        t (a+i) = gs[i].prod ∧ t (b+2*i) = gs[i].prod ∧ t (b+2*i+1) = 1
  have ha0 : 95 < a := ha
  have hb0 : 95 < b := by omega
  have hB : 95 ≤ B := by omega
  have hcount {t : Store} (ht : Q t) : t 82 = n :=
    (ht _ (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hn
  have h83 {t : Store} (ht : Q t) : t 83 = s 83 :=
    ht _ (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))
  have h84 {t : Store} (ht : Q t) : t 84 = s 84 :=
    ht _ (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))
  have major (i : ℕ) (hi : i < n) (t : Store) (ht81 : t 81 = i) (ht : Q t)
      (hp : P i t) (hS : StoreValuesLe B t) :
      let u := writeAxisCycle.eval t
      (u 79 = a+i+1 ∧ u 80 = b+2*i+2 ∧ u (a+i) = gs[i].prod ∧
        u (b+2*i) = gs[i].prod ∧ u (b+2*i+1) = 1 ∧
        ∀ r, AxisCycleKeeps r → r ≠ a+i → r ≠ b+2*i → r ≠ b+2*i+1 → u r = t r) ∧
        ProgramBoundedIn B t writeAxisCycle := by
    obtain ⟨hl, hm, hd, hx, hw⟩ := hPrime i hi
    have hdata : NatWords t (t 83+t 84*t 81) gs[i] := by
      rw [h83 ht, h84 ht, ht81]
      apply hd.frame
      intro j hj
      have hloc : 95 < s 83+s 84*i+j := by change 95 < s 83 at hbase; omega
      exact ht _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
        (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    have hf := writeAxisCycle_correct_bounded B t gs[i] hS (by rwa [h83 ht])
      (by rw [ht81,hcount ht]; exact hi) (by rwa [ht81,hcount ht,h84 ht])
      (by rw [h83 ht,h84 ht,ht81]; omega) hdata hx hw
      (by change 95 < t 79; omega) (by omega) (by omega)
    simpa only [hp.1,hp.2.1] using hf
  have hloop : CntStep 81 82 writeAxisCycle n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,writeAxisCycle_scanFree,
      ?_,?_,fun _ => hcount,?_,fun j hj t h81 hq hp hv => (major j hj t h81 hq hp hv).2⟩
    · intro t v ht r hr hn h1 h2
      rw [writeReg_diff _ _ _ _ hn, ht _ hr hn h1 h2]
    · intro i t v h
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans h.1,
        (writeReg_diff _ _ _ _ (by decide)).trans h.2.1, ?_⟩
      intro j hj hj'
      obtain ⟨h0,h1,h2⟩ := h.2.2 j hj hj'
      exact ⟨(writeReg_diff _ _ _ _ (by omega)).trans h0,
        (writeReg_diff _ _ _ _ (by omega)).trans h1,(writeReg_diff _ _ _ _ (by omega)).trans h2⟩
    · intro i hi t h81 ht hp hS
      obtain ⟨⟨h79,h80,ha',hb',hc',hframe⟩,_⟩ := major i hi t h81 ht hp hS
      refine ⟨?_, ?_, ⟨h79,by simpa only [Nat.mul_succ,Nat.add_assoc] using h80,?_⟩⟩
      · intro r hr hn h1 h2
        have hneA : r ≠ a+i := by rcases h1 with h|h <;> omega
        have hneB : r ≠ b+2*i := by rcases h2 with h|h <;> omega
        have hneC : r ≠ b+2*i+1 := by rcases h2 with h|h <;> omega
        exact (hframe _ hr hneA hneB hneC).trans (ht _ hr hn h1 h2)
      · exact (hframe 81 (by decide) (by omega) (by omega) (by omega)).trans h81
      · intro j hj hj'
        by_cases he : j = i
        · subst j; exact ⟨ha',hb',hc'⟩
        · obtain ⟨h0,h1,h2⟩ := hp.2.2 j hj (by omega)
          exact ⟨(hframe _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
            (by omega) (by omega) (by omega)).trans h0,
            (hframe _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
              (by omega) (by omega) (by omega)).trans h1,
            (hframe _ ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
              (by omega) (by omega) (by omega)).trans h2⟩
  have hP : P 0 s := ⟨by simp [a],by simp [b],fun _ _ h => by omega⟩
  have hQ : Q s := fun _ _ _ _ _ => rfl
  have h := forCnt_eval hloop s hQ hP hs
  have hd := forCnt_bounded hloop s hQ hP hs
  refine ⟨⟨?_, h.1⟩,hd⟩
  intro i hi
  simpa only [List.getElem_map,writeAxisCycles,a,b] using
    h.2.1.2.2 i (by simpa using hi) (by simpa using hi)

end ExplicitDivision.TheoremOne
