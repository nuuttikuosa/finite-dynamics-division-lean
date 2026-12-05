module

public import Mathlib
public import ExplicitDivision.PaletteProduct
public import ExplicitDivision.FaceRank

/-! Rank the duplicated digits of a literal address. The input digit
vector is least significant first. To evaluate the rank with Horner's
rule the program reads it backwards. Zero denotes a free coordinate,
so a literal digit d is stored twice as d+1. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def duplicatedDigits (xs : List ℕ) : List ℕ := xs.flatMap fun d => [d+1,d+1]

def duplicatedWord (b : ℕ) (xs : List ℕ) : ℕ := encodeDigits b (duplicatedDigits xs)

theorem duplicatedWord_cons (b d : ℕ) (xs : List ℕ) :
    duplicatedWord b (d::xs) = b*b*duplicatedWord b xs+(b+1)*(d+1) := by
  simp only [duplicatedWord,duplicatedDigits,List.flatMap_cons,List.cons_append,List.nil_append,encodeDigits]
  ring

@[simp] theorem duplicatedDigits_length (xs : List ℕ) : (duplicatedDigits xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    simp [duplicatedDigits,ih,Nat.mul_succ,Nat.add_comm]
    omega

theorem duplicatedWord_lt (b : ℕ) (hb : 0 < b) (xs : List ℕ) (hx : ∀ d ∈ xs, d+1 < b) :
    duplicatedWord b xs < b^(2*xs.length) := by
  unfold duplicatedWord
  rw [← duplicatedDigits_length]
  apply encodeDigits_lt b hb
  intro d hd
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hd
  simp at hm
  rw [hm]
  exact hx _ he

def reverseDigit : Expr :=
  .regInd (.add (.reg 65) (.sub (.sub (.reg 66) (.const 1)) (.reg 68)))

def duplicateWordStep : Program :=
  .assign 69 (.add (.mul (.mul (.reg 67) (.reg 67)) (.reg 69))
    (.mul (.add (.reg 67) (.const 1)) (.add reverseDigit (.const 1))))

def duplicateWordProgram : Program :=
  .seq (.assign 69 (.const 0)) (forCnt 68 66 duplicateWordStep)

theorem duplicateWordProgram_scanFree : ScanFree duplicateWordProgram :=
  ⟨trivial,ScanFree_forCnt trivial⟩

theorem duplicateWordProgram_correct_bounded (B : ℕ) (s : Store) (xs : List ℕ)
    (hs : StoreValuesLe B s) (hbase : 69 < s 65) (hlen : s 66 = xs.length)
    (hspan : s 65+xs.length ≤ B) (hdata : NatWords s (s 65) xs)
    (hradix : 2 ≤ s 67) (hxs : ∀ d ∈ xs, d+1 < s 67)
    (hprod : s 67^(2*max 1 xs.length) ≤ B) :
    let t := duplicateWordProgram.eval s
    (t 69 = duplicatedWord (s 67) xs ∧ ∀ r, r ≠ 68 → r ≠ 69 → t r = s r) ∧
      ProgramBoundedIn B s duplicateWordProgram := by
  let base := s 65
  let b := s 67
  let n := xs.length
  let Q (t : Store) : Prop := ∀ r, r ≠ 68 → r ≠ 69 → t r = s r
  let P (k : ℕ) (t : Store) : Prop := t 69 = duplicatedWord b (xs.drop (n-k))
  have hB : 69 ≤ B := by omega
  have ht65 {t : Store} (ht : Q t) : t 65 = s 65 := ht _ (by decide) (by decide)
  have ht66 {t : Store} (ht : Q t) : t 66 = n := (ht _ (by decide) (by decide)).trans hlen
  have ht67 {t : Store} (ht : Q t) : t 67 = b := ht _ (by decide) (by decide)
  have hb2 : b*b ≤ B := by
    have h : b^2 ≤ b^(2*max 1 n) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_two] at h
    exact h.trans hprod
  have hUpdate (k : ℕ) (hk : k < n) :
      let j := n-1-k
      duplicatedWord b (xs.drop (n-(k+1))) =
        b*b*duplicatedWord b (xs.drop (n-k))+(b+1)*(xs[j]'(by omega)+1) := by
    dsimp only
    have he : n-(k+1) = n-1-k := by omega
    have h' : n-1-k+1 = n-k := by omega
    rw [he,List.drop_eq_getElem_cons (by omega),h',duplicatedWord_cons]
  have hKey (k : ℕ) (hk : k < n) : duplicatedWord b (xs.drop (n-(k+1))) ≤ B := by
    have h := duplicatedWord_lt b (by omega) (xs.drop (n-(k+1)))
      (fun x hx => hxs x (List.mem_of_mem_drop hx))
    have he : (xs.drop (n-(k+1))).length ≤ max 1 n := by simp [n]
    exact h.le.trans ((Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 he)).trans hprod)
  have hRead (t : Store) (ht : Q t) (k : ℕ) (hk : k < n) (h68 : t 68 = k) :
      reverseDigit.eval t = xs[n-1-k]'(by omega) := by
    simp only [reverseDigit,Expr.eval,ht65 ht,ht66 ht,h68]
    rw [ht _ (by omega) (by omega)]
    exact hdata _ (by omega)
  have hloop : CntStep 68 66 duplicateWordStep n B Q P := by
    refine ⟨by decide,by omega,by omega,by omega,trivial,?_,?_,fun _ => ht66,?_,?_⟩
    · intro t v ht r hr hr'
      rw [writeReg_diff _ _ _ _ hr,ht _ hr hr']
    · intro k t v hp
      change (writeReg t 68 v) 69 = _
      rw [writeReg_diff _ _ _ _ (by decide : (69 : ℕ) ≠ 68)]
      exact hp
    · intro k hk t h68 ht hp _
      have h : duplicateWordStep.eval t = writeReg t 69 (duplicatedWord b (xs.drop (n-(k+1)))) := by
        have h69 : t 69 = duplicatedWord b (xs.drop (n-k)) := hp
        simp only [duplicateWordStep,eval_assign,Expr.eval,ht67 ht,h69,hRead t ht k hk h68,hUpdate k hk]
      rw [h]
      exact ⟨fun r hr hr' => (writeReg_diff _ _ _ _ hr').trans (ht _ hr hr'),
        (writeReg_diff _ _ _ _ (by decide)).trans h68, writeReg_same _ _ _⟩
    · intro k hk t h68 ht hp hS
      have h69 : t 69 = duplicatedWord b (xs.drop (n-k)) := hp
      have hTotal : t 67*t 67*t 69 + (t 67+1)*(reverseDigit.eval t+1) ≤ B := by
        rw [ht67 ht,h69,hRead t ht k hk h68,← hUpdate k hk]
        exact hKey k hk
      have ht67' : t 67*t 67 ≤ B := by rw [ht67 ht]; exact hb2
      have h67' : t 67+1 ≤ B := by
        have hle : b+1 ≤ b*b := by nlinarith
        rw [ht67 ht]
        exact hle.trans hb2
      have hD : reverseDigit.eval t+1 ≤ B := by
        rw [hRead t ht k hk h68]
        exact (hxs _ (List.getElem_mem (by omega))).le.trans (hs 67)
      have hA : t 65+(t 66-1-t 68) ≤ B := by rw [ht65 ht,ht66 ht,h68]; omega
      have hReadB : ExprBoundedIn B t reverseDigit := by
        exact ⟨⟨show 65 ≤ B by omega, ⟨⟨show 66 ≤ B by omega,show 1 ≤ B by omega, hS 66⟩,
          show 68 ≤ B by omega,show t 66-1 ≤ B by have := hS 66; omega⟩,hA⟩,hA⟩
      exact ⟨show 69 ≤ B by omega,
        ⟨⟨show 67 ≤ B by omega,show 67 ≤ B by omega,ht67'⟩,show 69 ≤ B by omega,
          show t 67*t 67*t 69 ≤ B by omega⟩,
        ⟨⟨show 67 ≤ B by omega,show 1 ≤ B by omega,h67'⟩,⟨hReadB,show 1 ≤ B by omega,hD⟩,
          show (t 67+1)*(reverseDigit.eval t+1) ≤ B by omega⟩,hTotal⟩
  let t := writeReg s 69 0
  have htQ : Q t := fun _ _ hr => writeReg_diff _ _ _ _ hr
  have htP : P 0 t := by simp [P,t,n,duplicatedWord,duplicatedDigits,encodeDigits]
  have htS := storeValuesLe_writeReg hs 69 (Nat.zero_le B)
  have h := forCnt_eval hloop t htQ htP htS
  have hcost := forCnt_bounded hloop t htQ htP htS
  have hval := h.2.1
  change _ = duplicatedWord b (xs.drop (n-n)) at hval
  simp only [Nat.sub_self,List.drop_zero] at hval
  simp only [duplicateWordProgram,eval_seq,eval_assign,Expr.eval,programBoundedIn_seq_iff]
  exact ⟨⟨hval,h.1⟩,⟨hB,Nat.zero_le _⟩,hcost⟩

end ExplicitDivision.TheoremOne
