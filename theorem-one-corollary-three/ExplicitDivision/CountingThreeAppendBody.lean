module

public import Mathlib
public import ExplicitDivision.CountingThreePins
public import ExplicitDivision.OutputABI

/-! Append the saved clause blocks after the header and occurrence clauses. -/

@[expose] public section

namespace ExplicitDivision.Counting
open NPComplete.BoundedWhile NPComplete.RAMToTM
open NPComplete.BitEncoding (Bits)

abbrev bodyBaseReg : ℕ := 43
abbrev bodyLenReg : ℕ := 44
abbrev bodyCopyReg : ℕ := 45

def copyBodyBit : Program :=
  .assignInd (.add (.reg outputCursorReg) (.reg bodyCopyReg))
    (.regInd (.add (.reg bodyBaseReg) (.reg bodyCopyReg)))

def appendBody : Program :=
  .seq (forCnt bodyCopyReg bodyLenReg copyBodyBit)
    (.assign outputCursorReg (.add (.reg outputCursorReg) (.reg bodyLenReg)))

theorem appendBody_scanFree : ScanFree appendBody :=
  ⟨ScanFree_forCnt trivial,trivial⟩

theorem appendBody_correct_bounded (s : Store) (B : ℕ) (bits : Bits)
    (hlen : s bodyLenReg = bits.length) (hbytes : BitsFrom s (s bodyBaseReg) bits)
    (hlo : 50 < s bodyBaseReg) (hsep : s bodyBaseReg+bits.length ≤ s outputCursorReg)
    (hbound : s outputCursorReg+bits.length ≤ B) (hV : StoreValuesLe B s) :
    let t := appendBody.eval s
    (t outputCursorReg = s outputCursorReg+bits.length ∧ BitsFrom t (s outputCursorReg) bits) ∧
    (∀ r, r ≠ outputCursorReg → r ≠ bodyCopyReg →
      (r < s outputCursorReg ∨ s outputCursorReg+bits.length ≤ r) → t r = s r) ∧
    ProgramBoundedIn B s appendBody := by
  let src := s bodyBaseReg
  let dst := s outputCursorReg
  let n := bits.length
  have hsrc : 50 < src := hlo
  have hdst : 50 < dst := by change src+n ≤ dst at hsep; omega
  have hB : 50 ≤ B := by change dst+n ≤ B at hbound; omega
  let safe (r : ℕ) := r ≠ bodyCopyReg ∧ (r < dst ∨ dst+n ≤ r)
  let Q : Store → Prop := fun t => ∀ r, safe r → t r = s r
  let P : ℕ → Store → Prop := fun j t =>
    ∀ i (hi : i < n), i < j → t (dst+i) = if bits[i] then 1 else 0
  have keep (t : Store) (h : Q t) (r : ℕ) (hr : r < 50) (he : r ≠ bodyCopyReg) : t r = s r :=
    h r ⟨he,Or.inl (by omega)⟩
  have step (j : ℕ) (hj : j < n) (t : Store) (htj : t bodyCopyReg = j) (hq : Q t) (hp : P j t) :
      let u := copyBodyBit.eval t
      Q u ∧ u bodyCopyReg = j ∧ P (j+1) u ∧ ProgramBoundedIn B t copyBodyBit := by
    have dt : t outputCursorReg = dst := keep _ hq _ (by decide) (by decide)
    have st : t bodyBaseReg = src := keep _ hq _ (by decide) (by decide)
    have hent (i : ℕ) (hi : i < n) : t (src+i) = s (src+i) :=
      hq _ ⟨by change _ ≠ 45; omega,Or.inl (by change src+n ≤ dst at hsep; omega)⟩
    have hw : copyBodyBit.eval t = writeReg t (dst+j) (t (src+j)) := by
      simp only [copyBodyBit,eval_assignInd,Expr.eval,dt,st,htj]
    refine ⟨?_,?_,?_,?_⟩
    · intro r hr
      have hh := hr.2
      rw [hw,writeReg_diff _ _ _ _ (by omega),hq _ hr]
    · rw [hw,writeReg_diff _ _ _ _ (by change 45 ≠ dst+j; omega),htj]
    · intro i hi hij
      rw [hw]
      by_cases h : i = j
      · subst i; rw [writeReg_same,hent _ hi]; exact hbytes _ hi
      · exact (writeReg_diff _ _ _ _ (by omega)).trans (hp _ hi (by omega))
    · have hsa : src+j ≤ B := by change src+n ≤ dst at hsep; change dst+n ≤ B at hbound; omega
      have hda : dst+j ≤ B := by change dst+n ≤ B at hbound; omega
      have hL : ExprBoundedIn B t (.add (.reg outputCursorReg) (.reg bodyCopyReg)) :=
        ⟨show outputCursorReg ≤ B by change 40 ≤ B; omega,show bodyCopyReg ≤ B by change 45 ≤ B; omega,
          show t outputCursorReg+t bodyCopyReg ≤ B by rwa [dt,htj]⟩
      have hR : ExprBoundedIn B t (.add (.reg bodyBaseReg) (.reg bodyCopyReg)) :=
        ⟨show bodyBaseReg ≤ B by change 43 ≤ B; omega,show bodyCopyReg ≤ B by change 45 ≤ B; omega,
          show t bodyBaseReg+t bodyCopyReg ≤ B by rwa [st,htj]⟩
      exact ⟨hL,⟨hR,by simpa only [Expr.eval,st,htj] using hsa⟩,by simpa only [Expr.eval,dt,htj] using hda⟩
  have cs : CntStep bodyCopyReg bodyLenReg copyBodyBit n B Q P := by
    refine ⟨by decide,by change 45 ≤ B; omega,by change dst+n ≤ B at hbound; omega,
      by change 44 ≤ B; omega,trivial,?_,?_,?_,?_,?_⟩
    · intro t j ht r hr
      rw [writeReg_diff _ _ _ _ hr.1,ht r hr]
    · intro j t x hp i hi hj
      exact (writeReg_diff _ _ _ _ (by change dst+i ≠ 45; omega)).trans (hp _ hi hj)
    · intro t ht
      exact (keep _ ht _ (by decide) (by decide)).trans hlen
    · intro j hj t ht hq hp _
      have h := step j hj t ht hq hp
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro j hj t ht hq hp _
      exact (step j hj t ht hq hp).2.2.2
  have h0 : P 0 s := fun i _ hi => (Nat.not_lt_zero i hi).elim
  have hq : Q s := fun _ _ => rfl
  have hRun := forCnt_eval cs s hq h0 hV
  have hb := forCnt_bounded cs s hq h0 hV
  let u := (forCnt bodyCopyReg bodyLenReg copyBodyBit).eval s
  have hu40 : u outputCursorReg = dst := keep u hRun.1 _ (by decide) (by decide)
  have hu44 : u bodyLenReg = n := (keep u hRun.1 _ (by decide) (by decide)).trans hlen
  have he : appendBody.eval s = writeReg u outputCursorReg (dst+n) := by
    simp [appendBody,eval_seq,eval_assign,Expr.eval,u,hu40,hu44]
  dsimp only
  rw [he]
  refine ⟨⟨writeReg_same ..,?_⟩,?_,⟨hb,?_⟩⟩
  · intro j hj
    rw [writeReg_diff _ _ _ _ (by change dst+j ≠ 40; omega)]
    exact hRun.2.1 _ hj hj
  · intro r h1 h2 h3
    exact (writeReg_diff _ _ _ _ h1).trans (hRun.1 _ ⟨h2,h3⟩)
  · exact ⟨show outputCursorReg ≤ B by change 40 ≤ B; omega,
      show outputCursorReg ≤ B by change 40 ≤ B; omega,show bodyLenReg ≤ B by change 44 ≤ B; omega,
      show u outputCursorReg+u bodyLenReg ≤ B by rwa [hu40,hu44]⟩

end ExplicitDivision.Counting

