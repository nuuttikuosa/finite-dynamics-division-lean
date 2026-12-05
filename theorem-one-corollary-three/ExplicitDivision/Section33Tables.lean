module

public import Mathlib
public import ExplicitDivision.Section3Reduction

/-! Explicit writing of cycle blocks and the semantics of arbitrary successor tables. -/

@[expose] public section

namespace ExplicitDivision.Section33

open FinitePermutation Section3

/-- A table supports arbitrary finite maps, whether or not its entries are distinct. -/
structure SuccessorTable where
  rows : List ℕ
  inRange : ∀ i : Fin rows.length, rows[i.val]'i.isLt < rows.length
deriving Repr

namespace SuccessorTable

abbrev State (T : SuccessorTable) := Fin T.rows.length

def next (T : SuccessorTable) (i : T.State) : T.State :=
  ⟨T.rows[i.val]'i.isLt, T.inRange i⟩

/-- Synchronous product isomorphism for unrestricted successor tables. -/
def ProductIso (A X B : SuccessorTable) : Prop :=
  ∃ e : A.State × X.State ≃ B.State,
    ∀ p : A.State × X.State,
      e (A.next p.1, X.next p.2) = B.next (e p)

end SuccessorTable

/-- The state blocks have lengths given by the list, including repetitions. -/
def blockNext (lengths : List ℕ) : Equiv.Perm (Fin lengths.sum) :=
  match lengths with
  | [] => Equiv.refl _
  | d :: ds => finSumFinEquiv.symm.trans
      ((finRotate d).sumCongr (blockNext ds)) |>.trans finSumFinEquiv

def blockPermutation (lengths : List ℕ) : FinitePermutation :=
  ⟨Fin lengths.sum, blockNext lengths⟩

/-- Write one integer successor per state, in increasing order of state index. -/
def writeCycles (lengths : List ℕ) : SuccessorTable where
  rows := List.ofFn (fun k : Fin lengths.sum => (blockNext lengths k).val)
  inRange := by
    intro i
    simp only [List.length_ofFn] at i
    simp

theorem writeCycles_length (lengths : List ℕ) :
    (writeCycles lengths).rows.length = lengths.sum :=
  List.length_ofFn

theorem writeCycles_entry (lengths : List ℕ) (i : Fin lengths.sum) :
    (writeCycles lengths).rows[i.val]'(by rw [writeCycles_length]; exact i.isLt) =
      (blockNext lengths i).val := by
  simp [writeCycles]

theorem writeCycles_entry_at_offset (d : ℕ) (ds : List ℕ) (i : Fin d) :
    (writeCycles (d :: ds)).rows[i.val]'(by
      rw [writeCycles_length, List.sum_cons]
      omega) = (finRotate d i).val := by
  let k := finSumFinEquiv (m := d) (n := ds.sum) (Sum.inl i)
  have he : k.val = i.val := rfl
  change (writeCycles (d :: ds)).rows[k.val]'(by rw [he, writeCycles_length, List.sum_cons]; omega) = _
  rw [writeCycles_entry (d :: ds) k]
  change ((finSumFinEquiv.symm.trans ((finRotate d).sumCongr (blockNext ds))).trans
    finSumFinEquiv k).val = _
  simp [k, finSumFinEquiv]

/-- The explicit table is a permutation, with the blocks acted on by `finRotate`. -/
def writeCycles_asPermutation (lengths : List ℕ) : FinitePermutation :=
  let e := finCongr (writeCycles_length lengths)
  ⟨(writeCycles lengths).State, (e.trans (blockNext lengths)).trans e.symm⟩

theorem writeCycles_next_eq (lengths : List ℕ) (i : (writeCycles lengths).State) :
    (writeCycles_asPermutation lengths).next i = (writeCycles lengths).next i := by
  apply Fin.ext
  exact (writeCycles_entry lengths (finCongr (writeCycles_length lengths) i)).symm

def writeCycles_iso_blocks (lengths : List ℕ) :
    Iso (writeCycles_asPermutation lengths) (blockPermutation lengths) :=
  ⟨finCongr (writeCycles_length lengths),
    fun _ => (finCongr (writeCycles_length lengths)).apply_symm_apply _⟩

def sumPermutation (P Q : FinitePermutation) : FinitePermutation :=
  ⟨P.State ⊕ Q.State, P.next.sumCongr Q.next⟩

theorem Section33Tables_private_sum_pow_inl (P Q : FinitePermutation) (m : ℕ) (p : P.State) :
    ((sumPermutation P Q).next ^ m) (.inl p) = .inl ((P.next ^ m) p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl

theorem Section33Tables_private_sum_pow_inr (P Q : FinitePermutation) (m : ℕ) (q : Q.State) :
    ((sumPermutation P Q).next ^ m) (.inr q) = .inr ((Q.next ^ m) q) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl

def Section33Tables_private_sumFixedEquiv (P Q : FinitePermutation) (m : ℕ) :
    {x : (sumPermutation P Q).State // ((sumPermutation P Q).next ^ m) x = x} ≃
      {p : P.State // (P.next ^ m) p = p} ⊕ {q : Q.State // (Q.next ^ m) q = q} where
  toFun x := match x with
    | ⟨.inl p, h⟩ => .inl ⟨p, Sum.inl.inj ((Section33Tables_private_sum_pow_inl P Q m p).symm.trans h)⟩
    | ⟨.inr q, h⟩ => .inr ⟨q, Sum.inr.inj ((Section33Tables_private_sum_pow_inr P Q m q).symm.trans h)⟩
  invFun x := match x with
    | .inl ⟨p, h⟩ => ⟨.inl p, (Section33Tables_private_sum_pow_inl P Q m p).trans (congrArg Sum.inl h)⟩
    | .inr ⟨q, h⟩ => ⟨.inr q, (Section33Tables_private_sum_pow_inr P Q m q).trans (congrArg Sum.inr h)⟩
  left_inv x := by rcases x with ⟨p | q, h⟩ <;> rfl
  right_inv x := by rcases x with ⟨p, h⟩ | ⟨q, h⟩ <;> rfl

theorem Section33Tables_private_marks_add (X Y : CycleSum ℕ) (m : ℕ) :
    marks (X + Y) m = marks X m + marks Y m := by
  unfold marks
  exact Finsupp.sum_add_index (fun d => by split <;> simp)
    (fun d a b => by split <;> simp [mul_add])

theorem sumPermutation_cycles (P Q : FinitePermutation) :
    (sumPermutation P Q).cycles = P.cycles + Q.cycles := by
  apply eq_of_marks_eq (cycles_zero_coeff _) (by simp [Finsupp.add_apply, cycles_zero_coeff])
  intro m
  rw [Section33Tables_private_marks_add, marks_cycles, marks_cycles, marks_cycles]
  change Nat.card _ = Nat.card _ + Nat.card _
  rw [Nat.card_congr (Section33Tables_private_sumFixedEquiv P Q m), Nat.card_sum]

def singleBlock (d : ℕ) : FinitePermutation := ⟨Fin d, finRotate d⟩

def Section33Tables_private_singleBlock_iso_family (d : ℕ) :
    Iso (singleBlock d) (family fun _ : Unit => d) where
  equiv :=
    { toFun := fun i => ⟨(), i⟩
      invFun := fun x => x.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩, _⟩; rfl }
  commute := fun _ => rfl

theorem Section33Tables_private_singleBlock_cycles (d : ℕ) (h : 0 < d) :
    (singleBlock d).cycles = cycle d := by
  rw [cycles_iso (Section33Tables_private_singleBlock_iso_family d), cycles_family _ (fun _ => h)]
  ext a
  rw [familyCycles_apply]
  by_cases ha : d = a
  · simp [cycle, ha]
  · letI : IsEmpty {u : Unit // d = a} := ⟨fun z => ha z.2⟩
    simp [cycle, ha]

def Section33Tables_private_block_cons_iso (d : ℕ) (ds : List ℕ) :
    Iso (blockPermutation (d :: ds)) (sumPermutation (singleBlock d) (blockPermutation ds)) where
  equiv := finSumFinEquiv.symm
  commute i := by
    change finSumFinEquiv.symm
      (finSumFinEquiv (((finRotate d).sumCongr (blockNext ds)) (finSumFinEquiv.symm i))) = _
    rw [Equiv.symm_apply_apply]
    rfl

noncomputable def cycleBag : List ℕ → CycleSum ℕ
  | [] => 0
  | d :: ds => cycle d + cycleBag ds

theorem blockCycles (lengths : List ℕ) (h : ∀ d ∈ lengths, 0 < d) :
    (blockPermutation lengths).cycles = cycleBag lengths := by
  induction lengths with
  | nil =>
    apply eq_of_marks_eq (cycles_zero_coeff _) (by simp [cycleBag])
    intro m
    rw [marks_cycles, cycleBag]
    haveI : IsEmpty (blockPermutation []).State := inferInstanceAs (IsEmpty (Fin 0))
    haveI : IsEmpty {x : (blockPermutation []).State // ((blockPermutation []).next ^ m) x = x} :=
      ⟨fun x => isEmptyElim x.1⟩
    simp [fixedCount, marks]
  | cons d ds ih =>
    rw [cycles_iso (Section33Tables_private_block_cons_iso d ds), sumPermutation_cycles,
      Section33Tables_private_singleBlock_cycles d (h _ (by simp)), ih (fun e he => h e (by simp [he]))]
    rfl

theorem writeCycles_cycleBag (lengths : List ℕ) (h : ∀ d ∈ lengths, 0 < d) :
    (writeCycles_asPermutation lengths).cycles = cycleBag lengths :=
  (cycles_iso (writeCycles_iso_blocks lengths)).trans (blockCycles lengths h)

theorem writeCycles_correct (lengths : List ℕ) (h : ∀ d ∈ lengths, 0 < d)
    (X : CycleSum ℕ) (hX : cycleBag lengths = X) :
    Nonempty (Iso (writeCycles_asPermutation lengths) (ofCycles X)) := by
  have hc : (writeCycles_asPermutation lengths).cycles = X :=
    (writeCycles_cycleBag lengths h).trans hX
  have hz : X 0 = 0 := by rw [← hc, cycles_zero_coeff]
  exact (cycles_eq_iff_iso _ _).mp (hc.trans (cycles_ofCycles _ hz).symm)

end ExplicitDivision.Section33
