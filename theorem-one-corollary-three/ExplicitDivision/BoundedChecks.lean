module

public import Mathlib
public import NPComplete.RAMToTM.Generic.Api.CountedLoop

/-! A constant flag implements conjunctions and bounded universal checks.
The contracts record the read-only information used by a verifier and
bound the instructions on every execution path. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

abbrev acceptReg : ℕ := 15

def requireTrue (e : Expr) : Program := .ifNZ e .skip (.assign acceptReg (.const 0))

structure Checked (B : ℕ) (Q : Store → Prop) (p : Program) (P : Prop) : Prop where
  scanFree : ScanFree p
  bounded : ∀ σ, Q σ → StoreValuesLe B σ → ProgramBoundedIn B σ p
  preserves : ∀ σ, Q σ → StoreValuesLe B σ → Q (p.eval σ)
  accepts : ∀ σ, Q σ → StoreValuesLe B σ → (p.eval σ acceptReg = 1 ↔ σ acceptReg = 1 ∧ P)

theorem Checked.requireTrue {B : ℕ} {Q : Store → Prop} {e : Expr} {P : Prop}
    (hr : acceptReg ≤ B)
    (hframe : ∀ σ, Q σ → Q (writeReg σ acceptReg 0))
    (hbound : ∀ σ, Q σ → StoreValuesLe B σ → ExprBoundedIn B σ e)
    (htruth : ∀ σ, Q σ → StoreValuesLe B σ → (e.eval σ ≠ 0 ↔ P)) :
    Checked B Q (requireTrue e) P := by
  refine ⟨⟨trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro σ hq hs
    exact ⟨hbound σ hq hs, trivial, hr, Nat.zero_le _⟩
  · intro σ hq _
    by_cases h : e.eval σ = 0
    · simpa [TheoremOne.requireTrue, Program.eval, Expr.eval, h] using hframe σ hq
    · simpa [TheoremOne.requireTrue, Program.eval, Expr.eval, h] using hq
  · intro σ hq hs
    by_cases h : e.eval σ = 0
    · have hp : ¬P := fun hp => (htruth σ hq hs).mpr hp h
      simp [TheoremOne.requireTrue, Program.eval, Expr.eval, h, hp]
    · simp [TheoremOne.requireTrue, h, (htruth σ hq hs).mp h]

theorem Checked.seq {B : ℕ} {Q : Store → Prop} {p q : Program} {P R : Prop}
    (hB : 1 ≤ B) (hp : Checked B Q p P) (hq : Checked B Q q R) :
    Checked B Q (.seq p q) (P ∧ R) := by
  have post σ (h₁ : Q σ) (h₂ : StoreValuesLe B σ) : StoreValuesLe B (p.eval σ) :=
    program_eval_storeValuesLe σ p hB h₂ (hp.bounded σ h₁ h₂) hp.scanFree
  refine ⟨⟨hp.scanFree, hq.scanFree⟩, ?_, ?_, ?_⟩
  · intro σ h₁ h₂
    exact ⟨hp.bounded σ h₁ h₂, hq.bounded _ (hp.preserves σ h₁ h₂) (post σ h₁ h₂)⟩
  · intro σ h₁ h₂
    simpa only [eval_seq] using hq.preserves _ (hp.preserves σ h₁ h₂) (post σ h₁ h₂)
  · intro σ h₁ h₂
    rw [eval_seq, hq.accepts _ (hp.preserves σ h₁ h₂) (post σ h₁ h₂), hp.accepts σ h₁ h₂]
    exact and_assoc

theorem Checked.all {B : ℕ} {Q : Store → Prop} {p : Program} {P : ℕ → Prop}
    {i c n : ℕ} (hic : i ≠ c) (hif : i ≠ acceptReg)
    (hi : i ≤ B) (hc : c ≤ B) (hn : n < B) (hs : ScanFree p)
    (hcount : ∀ σ, Q σ → σ c = n)
    (hwrite : ∀ σ v, Q σ → Q (writeReg σ i v))
    (htest : ∀ j < n, Checked B (fun σ => Q σ ∧ σ i = j) p (P j)) :
    Checked B Q (forCnt i c p) (∀ j < n, P j) := by
  let inv (start : Store) (j : ℕ) (τ : Store) :=
    τ acceptReg = 1 ↔ start acceptReg = 1 ∧ ∀ k < j, P k
  have hstep (start : Store) : CntStep i c p n B Q (inv start) := by
    refine ⟨hic, hi, hn, hc, hs, hwrite, ?_, hcount, ?_, ?_⟩
    · intro j τ v hv
      unfold inv at hv ⊢
      simpa only [writeReg_diff _ _ _ _ hif.symm] using hv
    · intro j hj τ hjτ hq hprev hb
      have h := htest j hj
      have hkeep := h.preserves τ ⟨hq, hjτ⟩ hb
      refine ⟨hkeep.1, hkeep.2, ?_⟩
      unfold inv at hprev ⊢
      rw [h.accepts τ ⟨hq, hjτ⟩ hb, hprev]
      constructor
      · rintro ⟨⟨hs₀, hall⟩, hj₀⟩
        refine ⟨hs₀, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff.mp hk |> Nat.lt_or_eq_of_le with hlt | he
        · exact hall k hlt
        · exact he ▸ hj₀
      · rintro ⟨hs₀, hall⟩
        exact ⟨⟨hs₀, fun k hk => hall k (by omega)⟩, hall j (by omega)⟩
    · intro j hj τ hjτ hq _ hb
      exact (htest j hj).bounded τ ⟨hq, hjτ⟩ hb
  have hstart (σ : Store) : inv σ 0 σ := by simp [inv]
  refine ⟨ScanFree_forCnt hs, ?_, ?_, ?_⟩
  · intro σ hq hb
    exact forCnt_bounded (hstep σ) σ hq (hstart σ) hb
  · intro σ hq hb
    exact (forCnt_eval (hstep σ) σ hq (hstart σ) hb).1
  · intro σ hq hb
    exact (forCnt_eval (hstep σ) σ hq (hstart σ) hb).2.1

end ExplicitDivision.TheoremOne

