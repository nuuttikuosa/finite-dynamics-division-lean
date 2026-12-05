module

public import Mathlib
public import ExplicitDivision.DirectFaceWeight
public import ExplicitDivision.FaceRank

/-! Test whether a site's own plane is a literal and all duplicated
digit pairs belong to their paths. Read pairs in reverse order so
Horner's rule reconstructs the little-endian literal identifier. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open NPComplete.BoundedWhile NPComplete.RAMToTM

def pairAdmissible (plane : ℕ) (x : CopySlot) : Prop :=
  x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ x.2.1+1 ∧ (x.1 = plane → x.2.1 = x.2.2)

instance (plane : ℕ) (x : CopySlot) : Decidable (pairAdmissible plane x) := by
  unfold pairAdmissible
  infer_instance

def literalDigits (plane : ℕ) (xs : List CopySlot) : List ℕ :=
  (xs.filter fun x => x.1 == plane).map fun x => x.2.1

def sitePairAddr (j : ℕ) : Expr :=
  .add (.add (.reg 53) (.mul (.const 3) (.sub (.sub (.reg 54) (.const 1)) (.reg 56)))) (.const j)

def sitePairWord (j : ℕ) : Expr := .regInd (sitePairAddr j)

def checkPairShape : Program :=
  .ifNZ (.lt (sitePairWord 2) (sitePairWord 1)) (.assign 87 (.const 0))
    (.ifNZ (.lt (.add (sitePairWord 1) (.const 1)) (sitePairWord 2))
      (.assign 87 (.const 0)) .skip)

def checkOwnPair : Program :=
  .ifNZ (.eq (sitePairWord 0) (.reg 55))
    (.seq (.ifNZ (.eq (sitePairWord 1) (sitePairWord 2)) .skip (.assign 87 (.const 0)))
      (.assign 85 (.add (sitePairWord 1) (.mul (.reg 84) (.reg 85)))))
    .skip

def activeSiteStep : Program := .seq checkPairShape checkOwnPair

def checkActiveSite : Program :=
  .seq (.assign 85 (.const 0)) (.seq (.assign 87 (.const 1))
    (.seq (forCnt 56 54 activeSiteStep)
      (.ifNZ (.lt (.reg 85) (.mul (.const 2) (.reg 2))) .skip (.assign 87 (.const 0)))))

theorem ActiveSiteMachine_private_activeSiteStep_scanFree : ScanFree activeSiteStep :=
  ⟨⟨trivial,trivial,trivial⟩,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩⟩

theorem checkActiveSite_scanFree : ScanFree checkActiveSite :=
  ⟨trivial,trivial,ScanFree_forCnt ActiveSiteMachine_private_activeSiteStep_scanFree,trivial,trivial⟩

theorem ActiveSiteMachine_private_activeSiteStep_eval (t : Store) (x : CopySlot)
    (hread : ∀ s : Store, (∀ r, r ≠ 87 → s r = t r) →
      (∀ j, j < 3 → (sitePairWord j).eval s =
        if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2)) :
    activeSiteStep.eval t = writeReg
      (if x.1 = t 55 then writeReg t 85 (x.2.1+t 84*t 85) else t) 87
      (if pairAdmissible (t 55) x then t 87 else 0) := by
  have hr := hread t (fun _ _ => rfl)
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  norm_num at h0 h1 h2
  have hshape : checkPairShape.eval t =
      if x.2.2 < x.2.1 ∨ x.2.1+1 < x.2.2 then writeReg t 87 0 else t := by
    by_cases h : x.2.2 < x.2.1 <;> by_cases h' : x.2.1+1 < x.2.2 <;>
      simp [checkPairShape,Program.eval,Expr.eval,h1,h2,h,h']
  have hw : ∀ j, j < 3 → (sitePairWord j).eval (writeReg t 87 0) =
      if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2 :=
    hread _ (fun r hr => writeReg_diff _ _ _ _ hr)
  have hw0 := hw 0 (by decide)
  have hw1 := hw 1 (by decide)
  have hw2 := hw 2 (by decide)
  norm_num at hw0 hw1 hw2
  rw [activeSiteStep,eval_seq,hshape]
  by_cases h : x.2.2 < x.2.1 ∨ x.2.1+1 < x.2.2
  · have hinvalid : ¬ pairAdmissible (t 55) x := by unfold pairAdmissible; omega
    rw [if_pos h,if_neg hinvalid]
    by_cases ho : x.1 = t 55 <;> by_cases hd : x.2.1 = x.2.2 <;>
      simp [checkOwnPair,Program.eval,Expr.eval,hw0,hw1,hw2,ho,hd,writeReg_diff,
        writeReg_same]
    all_goals funext r
    all_goals by_cases hr : r = 87
    all_goals try subst r
    all_goals try by_cases hr' : r = 85
    all_goals try subst r
    all_goals simp_all [writeReg_diff,writeReg_same]
  · have hvalid : pairAdmissible (t 55) x ↔ (x.1 = t 55 → x.2.1 = x.2.2) := by
      unfold pairAdmissible
      omega
    rw [if_neg h]
    by_cases ho : x.1 = t 55 <;> by_cases hd : x.2.1 = x.2.2 <;>
      simp [checkOwnPair,Program.eval,Expr.eval,h0,h1,h2,ho,hd,hvalid,writeReg_diff,
        writeReg_same]
    all_goals funext r
    all_goals by_cases hr : r = 87
    all_goals try subst r
    all_goals try by_cases hr' : r = 85
    all_goals try subst r
    all_goals simp_all [writeReg_diff,writeReg_same]

theorem checkActiveSite_correct_bounded (B : ℕ) (s : Store) (xs : List CopySlot)
    (hS : StoreValuesLe B s) (hbase : 95 < s 53) (hlen : s 54 = xs.length)
    (hspan : s 53+3*xs.length ≤ B) (hdata : SlotData s (s 53) xs)
    (hbits : 2*s 2 ≤ B) (hshape : ∀ x ∈ xs, x.2.1+1 ≤ B)
    (horner : ∀ i (hi : i < xs.length),
      xs[i].2.1+s 84*encodeDigits (s 84) (literalDigits (s 55) (xs.drop (i+1))) ≤ B) :
    let t := checkActiveSite.eval s
    (t 85 = encodeDigits (s 84) (literalDigits (s 55) xs) ∧
      (t 87 = 1 ↔ (∀ x ∈ xs, pairAdmissible (s 55) x) ∧ t 85 < 2*s 2) ∧
      (∀ r, r ≠ 56 → r ≠ 85 → r ≠ 87 → t r = s r)) ∧
    ProgramBoundedIn B s checkActiveSite := by
  let base := s 53
  let n := xs.length
  let plane := s 55
  let radix := s 84
  let Q (t : Store) : Prop := ∀ r, r ≠ 56 → r ≠ 85 → r ≠ 87 → t r = s r
  let P (k : ℕ) (t : Store) : Prop :=
    t 85 = encodeDigits radix (literalDigits plane (xs.drop (n-k))) ∧
      t 87 = if ∀ x ∈ xs.drop (n-k), pairAdmissible plane x then 1 else 0
  have hB : 95 ≤ B := by omega
  have hn : n < B := by dsimp [n]; omega
  have h54 {t : Store} (ht : Q t) : t 54 = n := (ht _ (by decide) (by decide) (by decide)).trans hlen
  have h53 {t : Store} (ht : Q t) : t 53 = base := ht _ (by decide) (by decide) (by decide)
  have h55 {t : Store} (ht : Q t) : t 55 = plane := ht _ (by decide) (by decide) (by decide)
  have h84 {t : Store} (ht : Q t) : t 84 = radix := ht _ (by decide) (by decide) (by decide)
  have hloop : CntStep 56 54 activeSiteStep n B Q P := by
    refine ⟨by decide,by omega,hn,by omega,ActiveSiteMachine_private_activeSiteStep_scanFree,?_,?_,fun _ => h54,?_,?_⟩
    · intro t j ht r h1 h2 h3
      rw [writeReg_diff _ _ _ _ h1,ht _ h1 h2 h3]
    · intro k t v ht
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans ht.1,
        (writeReg_diff _ _ _ _ (by decide)).trans ht.2⟩
    · intro i hi t h56 ht hP _
      let j := n-1-i
      have hj : j < n := by omega
      let x := xs[j]'hj
      have read (u : Store) (hu : ∀ r, r ≠ 87 → u r = t r) (k : ℕ) (hk : k < 3) :
          (sitePairWord k).eval u =
            if k = 0 then x.1 else if k = 1 then x.2.1 else x.2.2 := by
        have he : (sitePairAddr k).eval u = base+3*j+k := by
          simp only [sitePairAddr,Expr.eval,hu 53 (by decide),hu 54 (by decide),hu 56 (by decide),
            h53 ht,h54 ht,h56,j]
        simp only [sitePairWord,Expr.eval,he]
        rw [hu _ (by dsimp [base]; omega),ht _ (by dsimp [base]; omega)
          (by dsimp [base]; omega) (by dsimp [base]; omega)]
        have hx := hdata j hj
        change (s (base+3*j),s (base+3*j+1),s (base+3*j+2)) = x at hx
        have h0 := congrArg Prod.fst hx
        have h1 := congrArg (Prod.fst ∘ Prod.snd) hx
        have h2 := congrArg (Prod.snd ∘ Prod.snd) hx
        interval_cases k
        · simpa using h0
        · simpa using h1
        · simpa using h2
      have he := ActiveSiteMachine_private_activeSiteStep_eval t x read
      rw [h55 ht,h84 ht] at he
      rw [he]
      let u := if x.1 = plane then writeReg t 85 (x.2.1+radix*t 85) else t
      have hu (r : ℕ) (hr : r ≠ 85) : u r = t r := by
        by_cases h : x.1 = plane <;> simp [u,h,writeReg_diff,hr]
      have hnxt : xs.drop (n-(i+1)) = x::xs.drop (n-i) := by
        have h0 : n-(i+1) = j := by omega
        have h1 : j+1 = n-i := by omega
        rw [h0,List.drop_eq_getElem_cons hj,h1]
      have hterm : encodeDigits radix (literalDigits plane (xs.drop (n-(i+1)))) =
          u 85 := by
        rw [hnxt]
        by_cases h : x.1 = plane <;>
          simp [literalDigits,encodeDigits,h,u,hP.1]
      have oldFlag : t 87 = if ∀ y ∈ xs.drop (n-i), pairAdmissible plane y then 1 else 0 := hP.2
      refine ⟨fun r h1 h2 h3 => (writeReg_diff _ _ _ _ h3).trans ((hu _ h2).trans (ht _ h1 h2 h3)),
        (writeReg_diff _ _ _ _ (by decide)).trans ((hu _ (by decide)).trans h56),?_⟩
      change (writeReg u 87 _ 85 = _) ∧ (writeReg u 87 _ 87 = _)
      rw [writeReg_diff _ _ _ _ (by decide : (85 : ℕ) ≠ 87),writeReg_same,hterm,hnxt,oldFlag]
      have hjoin : (∀ y ∈ x::xs.drop (n-i), pairAdmissible plane y) ↔
          pairAdmissible plane x ∧ (∀ y ∈ xs.drop (n-i), pairAdmissible plane y) := by
        constructor
        · exact fun hz => ⟨hz x List.mem_cons_self,fun y hy => hz y (List.mem_cons_of_mem _ hy)⟩
        · rintro ⟨hx,htail⟩ y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact htail y hy
      simp only [hjoin]
      by_cases h : pairAdmissible plane x <;>
        by_cases h' : ∀ y ∈ xs.drop (n-i), pairAdmissible plane y <;>
          simp only [h,h',and_true,and_false,true_and,false_and,if_true,if_false]
    · intro i hi t h56 ht hP _
      let j := n-1-i
      have hj : j < n := by omega
      let x := xs[j]'hj
      have addr (u : Store) (hu : ∀ r, r ≠ 87 → u r = t r) (k : ℕ) (hk : k < 3) :
          ExprBoundedIn B u (sitePairWord k) := by
        have hj' : j < xs.length := hj
        have hel : base+3*j+k ≤ B := by dsimp [base]; omega
        change ExprBoundedIn B u (sitePairAddr k) ∧ (sitePairAddr k).eval u ≤ B
        have he : u 54-1-u 56 = j := by rw [hu _ (by decide),hu _ (by decide),h54 ht,h56]
        have hs53 : u 53 = base := (hu _ (by decide)).trans (h53 ht)
        have hs54 : u 54 = n := (hu _ (by decide)).trans (h54 ht)
        have hd : ExprBoundedIn B u (.sub (.sub (.reg 54) (.const 1)) (.reg 56)) := by
          exact ⟨⟨show 54 ≤ B by omega,show 1 ≤ B by omega,show u 54 ≤ B by omega⟩,
            show 56 ≤ B by omega,show u 54-1 ≤ B by omega⟩
        have hs : (sitePairAddr k).eval u = base+3*j+k := by
          simp only [sitePairAddr,Expr.eval,hs53,he]
        exact ⟨⟨⟨show 53 ≤ B by omega,⟨show 3 ≤ B by omega,hd,
          show 3*(u 54-1-u 56) ≤ B by rw [he]; omega⟩,
          show u 53+3*(u 54-1-u 56) ≤ B by rw [hs53,he]; omega⟩,
          show k ≤ B by omega,show (sitePairAddr k).eval u ≤ B by rwa [hs]⟩,hs.trans_le hel⟩
      have hword (u : Store) (hu : ∀ r, r ≠ 87 → u r = t r) (k : ℕ) (hk : k < 3) :
          (sitePairWord k).eval u = s (base+3*j+k) := by
        simp only [sitePairWord,sitePairAddr,Expr.eval,hu 53 (by decide),hu 54 (by decide),
          hu 56 (by decide),h53 ht,h54 ht,h56,j]
        rw [hu _ (by dsimp [base]; omega),ht _ (by dsimp [base]; omega)
          (by dsimp [base]; omega) (by dsimp [base]; omega)]
      have h1 (u : Store) (hu : ∀ r, r ≠ 87 → u r = t r) :
          (sitePairWord 1).eval u = x.2.1 := by
        rw [hword u hu 1 (by decide)]
        exact congrArg (Prod.fst ∘ Prod.snd) (hdata j hj)
      have h87 : ProgramBoundedIn B t (.assign 87 (.const 0)) :=
        ⟨show 87 ≤ B by omega,Nat.zero_le B⟩
      have hshapeB : ProgramBoundedIn B t checkPairShape :=
        ⟨⟨addr t (fun _ _ => rfl) 2 (by decide),addr t (fun _ _ => rfl) 1 (by decide)⟩,
          h87,⟨⟨⟨addr t (fun _ _ => rfl) 1 (by decide),show 1 ≤ B by omega,
              by rw [h1 t (fun _ _ => rfl)]; exact hshape x (List.getElem_mem hj)⟩,
            addr t (fun _ _ => rfl) 2 (by decide)⟩,h87,trivial⟩⟩
      let u := checkPairShape.eval t
      have hu (r : ℕ) (hr : r ≠ 87) : u r = t r := by
        simp only [u,checkPairShape,Program.eval]
        split <;> try exact writeReg_diff _ _ _ _ hr
        split <;> simp [writeReg_diff,hr]
      refine ⟨hshapeB,⟨addr u hu 0 (by decide),show 55 ≤ B by omega⟩,⟨?_,?_⟩,trivial⟩
      · exact ⟨⟨addr u hu 1 (by decide),addr u hu 2 (by decide)⟩,trivial,
          ⟨show 87 ≤ B by omega,Nat.zero_le B⟩⟩
      · let v := (Program.ifNZ (.eq (sitePairWord 1) (sitePairWord 2)) .skip
          (.assign 87 (.const 0))).eval u
        have hv (r : ℕ) (hr : r ≠ 87) : v r = t r := by
          simp only [v,Program.eval]
          split <;> simp [hu _ hr,writeReg_diff,hr]
        have hp : (sitePairWord 1).eval v + v 84*v 85 ≤ B := by
          rw [h1 v hv,hv _ (by decide : (84 : ℕ) ≠ 87),hv _ (by decide : (85 : ℕ) ≠ 87),h84 ht,hP.1]
          have he : n-i = j+1 := by omega
          rw [he]
          exact horner j hj
        exact ⟨show 85 ≤ B by omega,addr v hv 1 (by decide),
          ⟨show 84 ≤ B by omega,show 85 ≤ B by omega,
            (Nat.le_add_left (v 84*v 85) ((sitePairWord 1).eval v)).trans hp⟩,hp⟩
  let u := writeReg (writeReg s 85 0) 87 1
  have huS : StoreValuesLe B u :=
    storeValuesLe_writeReg (storeValuesLe_writeReg hS _ (Nat.zero_le B)) _ (by omega)
  have huQ : Q u := fun r _ h2 h3 =>
    (writeReg_diff _ _ _ _ h3).trans (writeReg_diff _ _ _ _ h2)
  have huP : P 0 u := by simp [P,u,n,literalDigits,encodeDigits,writeReg_diff]
  obtain ⟨hq,hp,_,_⟩ := forCnt_eval hloop u huQ huP huS
  have hfor := forCnt_bounded hloop u huQ huP huS
  let v := (forCnt 56 54 activeSiteStep).eval u
  have hvQ : Q v := hq
  have hv85 : v 85 = encodeDigits radix (literalDigits plane xs) := by simpa [P] using hp.1
  have hv87 : v 87 = if ∀ x ∈ xs, pairAdmissible plane x then 1 else 0 := by
    have h := hp.2
    change v 87 = (if ∀ x ∈ xs.drop (n-n), pairAdmissible plane x then 1 else 0) at h
    simpa only [Nat.sub_self,List.drop_zero] using h
  have hv2 : v 2 = s 2 := hvQ _ (by decide) (by decide) (by decide)
  simp only [checkActiveSite,eval_seq,eval_assign,programBoundedIn_seq_iff,Expr.eval]
  change _ ∧ ProgramBoundedIn B s (.assign 85 (.const 0)) ∧
    ProgramBoundedIn B (writeReg s 85 0) (.assign 87 (.const 1)) ∧
    ProgramBoundedIn B u (forCnt 56 54 activeSiteStep) ∧ _
  refine ⟨?_,⟨show 85 ≤ B by omega,Nat.zero_le B⟩,⟨show 87 ≤ B by omega,show 1 ≤ B by omega⟩,hfor,?_⟩
  · let finalize := Program.ifNZ (.lt (.reg 85) (.mul (.const 2) (.reg 2))) .skip
        (.assign 87 (.const 0))
    change (finalize.eval v 85 = _ ∧ (_ ↔ _ ∧ finalize.eval v 85 < 2*s 2) ∧ _)
    by_cases h : v 85 < 2*s 2
    · have he : finalize.eval v = v := by simp [finalize,Program.eval,Expr.eval,hv2,h]
      rw [he]
      exact ⟨hv85,by simp [hv87,h,plane],hvQ⟩
    · have he : finalize.eval v = writeReg v 87 0 := by simp [finalize,Program.eval,Expr.eval,hv2,h]
      rw [he]
      refine ⟨(writeReg_diff _ _ _ _ (by decide)).trans hv85,?_,?_⟩
      · simp [writeReg_diff,h]
      · intro r h1 h2 h3
        exact (writeReg_diff _ _ _ _ h3).trans (hvQ _ h1 h2 h3)
  · rw [← hv2] at hbits
    exact ⟨⟨show 85 ≤ B by omega,show 2 ≤ B by omega,show 2 ≤ B by omega,hbits⟩,trivial,
      ⟨show 87 ≤ B by omega,Nat.zero_le B⟩⟩

end ExplicitDivision.TheoremOne
