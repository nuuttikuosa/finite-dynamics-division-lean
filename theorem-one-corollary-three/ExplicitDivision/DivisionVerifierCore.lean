module

public import Mathlib
public import ExplicitDivision.BoundedChecks
public import ExplicitDivision.TheoremOneEncoding

/-! The division certificate checks on decoded tables. Registers 6–8 are the
sizes of A, B and X. Registers 9–12 are their three table bases and the
isomorphism base. Register 16 holds the number of proposed images. The two
loop indices and the acceptance flag are the only cells written here. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM
open Section33

def readCell (base : ℕ) (index : Expr) : Expr := .regInd (.add (.reg base) index)

def cell (σ : Store) (base index : ℕ) : ℕ := σ (σ base + index)

def DivisionVerifierCore_private_flatIndex (a x : Expr) : Expr := .add (.mul a (.reg 8)) x

def verifyCard : Program :=
  .seq (requireTrue (.eq (.mul (.reg 6) (.reg 8)) (.reg 7)))
    (requireTrue (.eq (.reg 16) (.reg 7)))

def verifyQuotientRange : Program :=
  forCnt 13 8 (requireTrue (.lt (readCell 11 (.reg 13)) (.reg 8)))

def verifyImages : Program :=
  forCnt 13 7 (requireTrue (.lt (readCell 12 (.reg 13)) (.reg 7)))

def verifyDistinct : Program :=
  forCnt 13 7 (forCnt 14 7 (requireTrue (.add (.eq (.reg 13) (.reg 14))
    (.eq (.eq (readCell 12 (.reg 13)) (readCell 12 (.reg 14))) (.const 0)))))

def verifyCommuting : Program :=
  forCnt 13 6 (forCnt 14 8 (requireTrue
    (.eq (readCell 12 (DivisionVerifierCore_private_flatIndex (readCell 9 (.reg 13)) (readCell 11 (.reg 14))))
      (readCell 10 (readCell 12 (DivisionVerifierCore_private_flatIndex (.reg 13) (.reg 14)))))))

def verifyLoaded : Program :=
  .seq (.assign acceptReg (.const 1)) <|
    .seq verifyCard <| .seq verifyQuotientRange <|
      .seq verifyImages <| .seq verifyDistinct verifyCommuting

def LoadedChecks (s : Store) : Prop :=
  (s 6 * s 8 = s 7 ∧ s 16 = s 7) ∧
  (∀ x < s 8, cell s 11 x < s 8) ∧
  (∀ i < s 7, cell s 12 i < s 7) ∧
  (∀ i < s 7, ∀ j < s 7, cell s 12 i = cell s 12 j → i = j) ∧
  (∀ a < s 6, ∀ x < s 8,
    cell s 12 (cell s 9 a * s 8 + cell s 11 x) =
      cell s 10 (cell s 12 (a * s 8 + x)))

structure LoadedValues (V : ℕ) (s : Store) : Prop where
  values : StoreValuesLe V s
  baseA : 16 ≤ s 9
  baseB : 16 ≤ s 10
  baseX : 16 ≤ s 11
  baseImage : 16 ≤ s 12

def loadedBound (V : ℕ) : ℕ := V * V + 3 * V + 32

def DivisionVerifierCore_private_Frame (s τ : Store) : Prop := ∀ r, r < 13 ∨ 16 ≤ r → τ r = s r

theorem DivisionVerifierCore_private_Frame.write {s τ : Store} (h : DivisionVerifierCore_private_Frame s τ)
    (r value : ℕ) (hl : 13 ≤ r) (hr : r < 16) : DivisionVerifierCore_private_Frame s (writeReg τ r value) := by
  intro i hi
  rw [writeReg_diff _ _ _ _ (by omega : i ≠ r), h i hi]

theorem DivisionVerifierCore_private_FlagFrame {Q : Store → Prop} (hq : ∀ τ, Q τ → DivisionVerifierCore_private_Frame σ τ)
    (hrest : ∀ τ, DivisionVerifierCore_private_Frame σ (writeReg τ acceptReg 0) → Q τ → Q (writeReg τ acceptReg 0))
    (τ : Store) (h : Q τ) : Q (writeReg τ acceptReg 0) :=
  hrest τ ((hq τ h).write acceptReg 0 (by decide) (by decide)) h

theorem DivisionVerifierCore_private_read_eval {s τ : Store} (frame : DivisionVerifierCore_private_Frame s τ) (base : ℕ) (e : Expr)
    (hb : base < 13) (hregion : 16 ≤ s base) :
    (readCell base e).eval τ = cell s base (e.eval τ) := by
  simp only [readCell, cell, Expr.eval_regInd, Expr.eval_add, Expr.eval_reg, frame base (Or.inl hb)]
  exact frame _ (Or.inr (by omega))

theorem DivisionVerifierCore_private_read_bounded {s τ : Store} {V : ℕ} (frame : DivisionVerifierCore_private_Frame s τ)
    (hV : LoadedValues V s) (base : ℕ) (e : Expr)
    (hb : base < 13) (he : ExprBoundedIn (loadedBound V) τ e)
    (hi : e.eval τ ≤ V * V + 2 * V) :
    ExprBoundedIn (loadedBound V) τ (readCell base e) := by
  have hh := hV.values base
  have hs := frame base (Or.inl hb)
  refine ⟨⟨show base ≤ loadedBound V by unfold loadedBound; omega, he, ?_⟩, ?_⟩
  all_goals simp only [Expr.eval, hs]; unfold loadedBound; omega

theorem DivisionVerifierCore_private_flat_eval {s τ : Store} (frame : DivisionVerifierCore_private_Frame s τ) (a x : Expr) :
    (DivisionVerifierCore_private_flatIndex a x).eval τ = a.eval τ * s 8 + x.eval τ := by
  simp only [DivisionVerifierCore_private_flatIndex, Expr.eval_add, Expr.eval_mul, Expr.eval_reg, frame 8 (by decide)]

theorem DivisionVerifierCore_private_flat_bounded {s τ : Store} {V : ℕ} (frame : DivisionVerifierCore_private_Frame s τ) (hV : LoadedValues V s)
    (a x : Expr) (ha : ExprBoundedIn (loadedBound V) τ a)
    (hx : ExprBoundedIn (loadedBound V) τ x)
    (ha' : a.eval τ ≤ V) (hx' : x.eval τ ≤ V) :
    ExprBoundedIn (loadedBound V) τ (DivisionVerifierCore_private_flatIndex a x) ∧
      (DivisionVerifierCore_private_flatIndex a x).eval τ ≤ V * V + 2 * V := by
  have hm := Nat.mul_le_mul ha' (hV.values 8)
  have he := frame 8 (Or.inl (by decide))
  refine ⟨⟨⟨ha, show 8 ≤ loadedBound V by unfold loadedBound; omega, ?_⟩, hx, ?_⟩, ?_⟩
  · simp only [Expr.eval_reg, he]; unfold loadedBound; omega
  · simp only [Expr.eval_reg, Expr.eval_mul, he]; unfold loadedBound; omega
  · rw [DivisionVerifierCore_private_flat_eval frame]; omega

theorem DivisionVerifierCore_private_Wide {V : ℕ} (n : ℕ) (hn : n ≤ V) : n < loadedBound V := by
  unfold loadedBound
  omega

theorem DivisionVerifierCore_private_reg_bound (V r : ℕ) (hr : r ≤ 32) (s : Store) :
    ExprBoundedIn (loadedBound V) s (.reg r) :=
  show r ≤ loadedBound V by unfold loadedBound; omega

theorem DivisionVerifierCore_private_const_bound (V c : ℕ) (hc : c ≤ 32) (s : Store) :
    ExprBoundedIn (loadedBound V) s (.const c) :=
  show c ≤ loadedBound V by unfold loadedBound; omega

theorem DivisionVerifierCore_private_shr (V : ℕ) : 1 ≤ loadedBound V := by unfold loadedBound; omega

theorem DivisionVerifierCore_private_base_loop {s : Store} {V : ℕ} (hV : LoadedValues V s)
    {i c : ℕ} {p : Program} {P : ℕ → Prop} (hi₁ : 13 ≤ i) (hi₂ : i < 15)
    (hc : c < 13) (hs : ScanFree p)
    (h : ∀ j < s c, Checked (loadedBound V) (fun τ => DivisionVerifierCore_private_Frame s τ ∧ τ i = j) p (P j)) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s) (forCnt i c p) (∀ j < s c, P j) := by
  apply Checked.all (by omega) (by unfold acceptReg; omega)
    (show i ≤ loadedBound V by unfold loadedBound; omega)
    (show c ≤ loadedBound V by unfold loadedBound; omega) (DivisionVerifierCore_private_Wide _ (hV.values c)) hs
    (fun τ hframe => hframe c (Or.inl hc))
    (fun _ v hframe => hframe.write i v hi₁ (by omega)) h

theorem DivisionVerifierCore_private_nested_loop {s : Store} {V : ℕ} (hV : LoadedValues V s)
    {c j : ℕ} {p : Program} {P : ℕ → Prop} (hc : c < 13) (hs : ScanFree p)
    (h : ∀ k < s c, Checked (loadedBound V)
      (fun τ => (DivisionVerifierCore_private_Frame s τ ∧ τ 13 = j) ∧ τ 14 = k) p (P k)) :
    Checked (loadedBound V) (fun τ => DivisionVerifierCore_private_Frame s τ ∧ τ 13 = j) (forCnt 14 c p)
      (∀ k < s c, P k) := by
  apply Checked.all (by omega) (by decide)
    (show 14 ≤ loadedBound V by unfold loadedBound; omega)
    (show c ≤ loadedBound V by unfold loadedBound; omega) (DivisionVerifierCore_private_Wide _ (hV.values c)) hs
    (fun τ hf => hf.1 c (Or.inl hc)) ?_ h
  intro τ v h
  exact ⟨h.1.write 14 v (by decide) (by decide),
    (writeReg_diff _ _ _ _ (by decide : (13 : ℕ) ≠ 14)).trans h.2⟩

theorem DivisionVerifierCore_private_card_check {s : Store} {V : ℕ} (hV : LoadedValues V s) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s) verifyCard (s 6 * s 8 = s 7 ∧ s 16 = s 7) := by
  apply Checked.seq (DivisionVerifierCore_private_shr V)
  · apply Checked.requireTrue (show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega)
      (fun _ h => h.write acceptReg 0 (by decide) (by decide))
    · intro τ h _
      have hm := Nat.mul_le_mul (hV.values 6) (hV.values 8)
      refine ⟨⟨DivisionVerifierCore_private_reg_bound V 6 (by decide) τ, DivisionVerifierCore_private_reg_bound V 8 (by decide) τ, ?_⟩,
        DivisionVerifierCore_private_reg_bound V 7 (by decide) τ⟩
      simp only [Expr.eval_reg, h 6 (by decide), h 8 (by decide)]
      unfold loadedBound
      omega
    · intro τ h _
      simp [Expr.eval, h 6 (by decide), h 8 (by decide), h 7 (by decide)]
  · apply Checked.requireTrue (show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega)
      (fun _ h => h.write acceptReg 0 (by decide) (by decide))
    · intro τ _ _
      exact ⟨DivisionVerifierCore_private_reg_bound V 16 (by decide) τ, DivisionVerifierCore_private_reg_bound V 7 (by decide) τ⟩
    · intro τ h _
      simp [Expr.eval, h 16 (by decide), h 7 (by decide)]

theorem DivisionVerifierCore_private_range_check {s : Store} {V limit base : ℕ} (hV : LoadedValues V s)
    (hl : limit < 13) (hb : base < 13) (hbase : 16 ≤ s base) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s)
      (forCnt 13 limit (requireTrue (.lt (readCell base (.reg 13)) (.reg limit))))
      (∀ i < s limit, cell s base i < s limit) := by
  apply DivisionVerifierCore_private_base_loop hV (by decide) (by decide) hl
    (p := requireTrue (.lt (readCell base (.reg 13)) (.reg limit))) ⟨trivial, trivial⟩
  intro i hi
  apply Checked.requireTrue (show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega)
    (DivisionVerifierCore_private_FlagFrame (fun _ h => h.1) (fun τ hf h => ⟨hf,
      (writeReg_diff _ _ _ _ (by decide : (13 : ℕ) ≠ acceptReg)).trans h.2⟩))
  · intro τ h _
    have hlim := hV.values limit
    refine ⟨DivisionVerifierCore_private_read_bounded h.1 hV base (.reg 13) hb (DivisionVerifierCore_private_reg_bound V 13 (by decide) τ) ?_,
      DivisionVerifierCore_private_reg_bound V limit (by omega) τ⟩
    simp only [Expr.eval_reg, h.2]
    omega
  · intro τ h _
    simp [Expr.eval_lt, DivisionVerifierCore_private_read_eval h.1 base (.reg 13) hb hbase, Expr.eval_reg,
      h.2, h.1 limit (Or.inl hl)]

theorem DivisionVerifierCore_private_distinct_check {s : Store} {V : ℕ} (hV : LoadedValues V s) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s) verifyDistinct
      (∀ i < s 7, ∀ j < s 7, cell s 12 i = cell s 12 j → i = j) := by
  unfold verifyDistinct
  refine DivisionVerifierCore_private_base_loop hV (by decide) (by decide) (by decide) ?_ ?_
  · exact ScanFree_forCnt ⟨trivial, trivial⟩
  intro i hi
  refine DivisionVerifierCore_private_nested_loop hV (by decide) ?_ ?_
  · exact ⟨trivial, trivial⟩
  intro j hj
  apply Checked.requireTrue (show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega)
    (DivisionVerifierCore_private_FlagFrame (fun _ h => h.1.1) (fun τ hf h => ⟨⟨hf,
      (writeReg_diff _ _ _ _ (by decide : (13 : ℕ) ≠ acceptReg)).trans h.1.2⟩,
      (writeReg_diff _ _ _ _ (by decide : (14 : ℕ) ≠ acceptReg)).trans h.2⟩))
  · intro τ h _
    have hn := hV.values 7
    have hr (k : ℕ) (hk : k ≤ 32) (hk' : τ k ≤ V) :=
      DivisionVerifierCore_private_read_bounded h.1.1 hV 12 (.reg k) (by decide) (DivisionVerifierCore_private_reg_bound V k hk τ)
        (by simp only [Expr.eval_reg]; omega)
    refine ⟨⟨DivisionVerifierCore_private_reg_bound V 13 (by decide) τ, DivisionVerifierCore_private_reg_bound V 14 (by decide) τ⟩,
      ⟨⟨hr 13 (by decide) (by rw [h.1.2]; omega),
        hr 14 (by decide) (by rw [h.2]; omega)⟩, DivisionVerifierCore_private_const_bound V 0 (by decide) τ⟩, ?_⟩
    simp only [Expr.eval_eq, Expr.eval_reg, Expr.eval_const]
    have bit_le (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ (1 : ℕ) := by
      split <;> omega
    exact (Nat.add_le_add (bit_le _) (bit_le _)).trans (by unfold loadedBound; omega)
  · intro τ h _
    simp only [Expr.eval_add, Expr.eval_eq, Expr.eval_reg, Expr.eval_const,
      DivisionVerifierCore_private_read_eval h.1.1 12 _ (by decide) hV.baseImage, Expr.eval_reg, h.1.2, h.2]
    by_cases h₁ : i = j <;> by_cases h₂ : cell s 12 i = cell s 12 j <;> simp [h₁, h₂]

theorem DivisionVerifierCore_private_commuting_check {s : Store} {V : ℕ} (hV : LoadedValues V s) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s) verifyCommuting
      (∀ a < s 6, ∀ x < s 8, cell s 12 (cell s 9 a * s 8 + cell s 11 x) =
        cell s 10 (cell s 12 (a * s 8 + x))) := by
  unfold verifyCommuting
  refine DivisionVerifierCore_private_base_loop hV (by decide) (by decide) (by decide) ?_ ?_
  · exact ScanFree_forCnt ⟨trivial, trivial⟩
  intro a ha
  refine DivisionVerifierCore_private_nested_loop hV (by decide) ?_ ?_
  · exact ⟨trivial, trivial⟩
  intro x hx
  apply Checked.requireTrue (show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega)
    (DivisionVerifierCore_private_FlagFrame (fun _ h => h.1.1) (fun τ hf h => ⟨⟨hf,
      (writeReg_diff _ _ _ _ (by decide : (13 : ℕ) ≠ acceptReg)).trans h.1.2⟩,
      (writeReg_diff _ _ _ _ (by decide : (14 : ℕ) ≠ acceptReg)).trans h.2⟩))
  · intro τ h _
    have haV : (Expr.reg 13).eval τ ≤ V := by
      simp only [Expr.eval_reg, h.1.2]; exact ha.le.trans (hV.values 6)
    have hxV : (Expr.reg 14).eval τ ≤ V := by
      simp only [Expr.eval_reg, h.2]; exact hx.le.trans (hV.values 8)
    have ar := DivisionVerifierCore_private_read_bounded h.1.1 hV 9 (.reg 13) (by decide) (DivisionVerifierCore_private_reg_bound V 13 (by decide) τ) (by omega)
    have xr := DivisionVerifierCore_private_read_bounded h.1.1 hV 11 (.reg 14) (by decide) (DivisionVerifierCore_private_reg_bound V 14 (by decide) τ) (by omega)
    have hs := DivisionVerifierCore_private_flat_bounded h.1.1 hV _ _ ar xr
      (by rw [DivisionVerifierCore_private_read_eval h.1.1 9 _ (by decide) hV.baseA]; exact hV.values _)
      (by rw [DivisionVerifierCore_private_read_eval h.1.1 11 _ (by decide) hV.baseX]; exact hV.values _)
    have hi := DivisionVerifierCore_private_flat_bounded h.1.1 hV _ _ (DivisionVerifierCore_private_reg_bound V 13 (by decide) τ)
      (DivisionVerifierCore_private_reg_bound V 14 (by decide) τ) haV hxV
    have hv := DivisionVerifierCore_private_read_bounded h.1.1 hV 12 _ (by decide) hi.1 hi.2
    have hv' : (readCell 12 (DivisionVerifierCore_private_flatIndex (.reg 13) (.reg 14))).eval τ ≤ V := by
      rw [DivisionVerifierCore_private_read_eval h.1.1 12 _ (by decide) hV.baseImage]
      exact hV.values _
    exact ⟨DivisionVerifierCore_private_read_bounded h.1.1 hV 12 _ (by decide) hs.1 hs.2,
      DivisionVerifierCore_private_read_bounded h.1.1 hV 10 _ (by decide) hv (by omega)⟩
  · intro τ h _
    simp [Expr.eval_eq, DivisionVerifierCore_private_flat_eval h.1.1, DivisionVerifierCore_private_read_eval h.1.1 9 _ (by decide) hV.baseA,
      DivisionVerifierCore_private_read_eval h.1.1 10 _ (by decide) hV.baseB, DivisionVerifierCore_private_read_eval h.1.1 11 _ (by decide) hV.baseX,
      DivisionVerifierCore_private_read_eval h.1.1 12 _ (by decide) hV.baseImage, Expr.eval_reg, h.1.2, h.2]

theorem DivisionVerifierCore_private_verifyTail_checked {V : ℕ} {s : Store} (hV : LoadedValues V s) :
    Checked (loadedBound V) (DivisionVerifierCore_private_Frame s)
      (.seq verifyCard (.seq verifyQuotientRange (.seq verifyImages (.seq verifyDistinct verifyCommuting))))
      (LoadedChecks s) :=
  (DivisionVerifierCore_private_card_check hV).seq (DivisionVerifierCore_private_shr V) ((DivisionVerifierCore_private_range_check hV (by decide) (by decide) hV.baseX).seq (DivisionVerifierCore_private_shr V)
    ((DivisionVerifierCore_private_range_check hV (by decide) (by decide) hV.baseImage).seq (DivisionVerifierCore_private_shr V)
      ((DivisionVerifierCore_private_distinct_check hV).seq (DivisionVerifierCore_private_shr V) (DivisionVerifierCore_private_commuting_check hV))))

theorem verifyLoaded_correct_bounded {V : ℕ} {s : Store} (hV : LoadedValues V s) :
    (verifyLoaded.eval s acceptReg = 1 ↔ LoadedChecks s) ∧
      ProgramBoundedIn (loadedBound V) s verifyLoaded := by
  let τ := writeReg s acceptReg 1
  have hτ : DivisionVerifierCore_private_Frame s τ := (show DivisionVerifierCore_private_Frame s s from fun _ _ => rfl).write acceptReg 1 (by decide) (by decide)
  have hs : StoreValuesLe (loadedBound V) τ :=
    storeValuesLe_writeReg (fun i => (hV.values i).trans (DivisionVerifierCore_private_Wide V le_rfl).le) acceptReg (DivisionVerifierCore_private_shr V)
  have hc := DivisionVerifierCore_private_verifyTail_checked hV
  have h := hc.accepts τ hτ hs
  have hr : τ acceptReg = 1 := writeReg_same _ _ _
  refine ⟨?_, ?_⟩
  · simpa only [verifyLoaded, eval_seq, eval_assign, Expr.eval, τ, hr, writeReg_same, true_and] using h
  · have htail := hc.bounded τ hτ hs
    exact ⟨⟨show acceptReg ≤ loadedBound V by unfold loadedBound acceptReg; omega, DivisionVerifierCore_private_shr V⟩,
      by simpa only [eval_assign, Expr.eval, τ] using htail⟩

theorem verifyLoaded_scanFree : ScanFree verifyLoaded := by
  simp [verifyLoaded, verifyCard, verifyQuotientRange, verifyImages, verifyDistinct, verifyCommuting,
    requireTrue, forCnt, incr, ScanFree]


theorem verifyLoaded_frame {V : ℕ} {s : Store} (hV : LoadedValues V s) (r : ℕ)
    (hr : r < 13 ∨ 16 ≤ r) : verifyLoaded.eval s r = s r := by
  let τ := writeReg s acceptReg 1
  have hf : DivisionVerifierCore_private_Frame s τ := (show DivisionVerifierCore_private_Frame s s from fun _ _ => rfl).write acceptReg 1 (by decide) (by decide)
  have hσ : StoreValuesLe (loadedBound V) τ :=
    storeValuesLe_writeReg (fun i => (hV.values i).trans (DivisionVerifierCore_private_Wide V le_rfl).le) acceptReg (DivisionVerifierCore_private_shr V)
  have h := (DivisionVerifierCore_private_verifyTail_checked hV).preserves τ hf hσ r hr
  simpa only [verifyLoaded, eval_seq, eval_assign, Expr.eval, τ] using h

end ExplicitDivision.TheoremOne


