module

public import Mathlib
public import ExplicitDivision.CountingDouble
public import ExplicitDivision.FaceRank

/-! A canonical binary certificate for every quotient isomorphism class. -/

@[expose] public section

namespace ExplicitDivision.Counting

open Section3 Section33 FinitePermutation TheoremOne

def Histogram (N : ℕ) := Fin N → Fin (N+1)

noncomputable def histogramCycles {N : ℕ} (a : Histogram N) : CycleSum ℕ :=
  fromCycles Finset.univ (fun i : Fin N => i.val+1) (fun i => (a i).val)

theorem histogramCycles_read {N : ℕ} (a : Histogram N) (i : Fin N) :
    histogramCycles a (i.val+1) = (a i).val := by
  rw [histogramCycles,fromCycles_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : j.val+1 ≠ i.val+1 := fun h => hj (Fin.ext (by omega))
    rw [if_neg hne]
  · simp

theorem histogramCycles_zero {N : ℕ} (a : Histogram N) {d : ℕ} (h : d = 0 ∨ N < d) :
    histogramCycles a d = 0 := by
  rw [histogramCycles,fromCycles_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := j.isLt
  have hn : j.val+1 ≠ d := by omega
  simp [hn]

theorem cycle_coefficient_size_bound (X : CycleSum ℕ) (d : ℕ) : d*X d ≤ stateCount X := by
  classical
  by_cases hd : X d = 0
  · simp [hd]
  · exact Finset.single_le_sum (f := fun j => j*X j) (fun j _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hd)

noncomputable def histogramOfCycles {N : ℕ} (X : CycleSum ℕ) (hX : stateCount X ≤ N) :
    Histogram N :=
  fun i => ⟨X (i.val+1), by
    have h := cycle_coefficient_size_bound X (i.val+1)
    have hle : X (i.val+1) ≤ (i.val+1)*X (i.val+1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega⟩

theorem histogram_recovery {N : ℕ} (X : CycleSum ℕ) (h0 : X 0 = 0) (hX : stateCount X ≤ N) :
    histogramCycles (histogramOfCycles X hX) = X := by
  ext d
  by_cases hd : 0 < d ∧ d ≤ N
  · let i : Fin N := ⟨d-1, by omega⟩
    have hi : i.val+1 = d := by dsimp [i]; omega
    rw [← hi,histogramCycles_read]
    rfl
  · by_cases hz : d = 0
    · subst d
      rw [histogramCycles_zero _ (Or.inl rfl),h0]
    · have hlt : N < d := by omega
      rw [histogramCycles_zero _ (Or.inr hlt)]
      by_contra hn
      have hp : 0 < X d := by omega
      have hh := Nat.le_mul_of_pos_right d hp
      have hc := cycle_coefficient_size_bound X d
      omega

theorem quotientStateCount_le (p : PermutationInstance) (Q : QuotientClasses p.divisor p.target) :
    stateCount (classEquiv Q.val).val ≤ p.val.B.size := by
  have h := congrArg (fun c : IsoClass => stateCount (classEquiv c).val) Q.property
  simp only [classEquiv_classOf,classEquiv_classProduct,stateCount_multiply,stateCount_cycles] at h
  have hcard (T : SuccessorTable) (hT : IsPermutation T) :
      Nat.card (asPermutation T hT).State = T.size := by
    change Nat.card (Fin T.size) = T.size
    simp
  change Nat.card (asPermutation p.val.A p.property.1).State * _ = Nat.card (asPermutation p.val.B p.property.2).State at h
  rw [hcard,hcard] at h
  rw [← h]
  exact Nat.le_mul_of_pos_left _ p.val.A_pos

abbrev ValidHistogram (p : PermutationInstance) :=
  { a : Histogram p.val.B.size //
    multiplyCycles p.divisor.cycles (histogramCycles a) = p.target.cycles }

noncomputable def quotientHistogramEquiv (p : PermutationInstance) :
    QuotientClasses p.divisor p.target ≃ ValidHistogram p where
  toFun Q := ⟨histogramOfCycles (classEquiv Q.val).val (quotientStateCount_le p Q),by
    rw [histogram_recovery _ (classEquiv Q.val).property]
    simpa using congrArg (fun c : IsoClass => (classEquiv c).val) Q.property⟩
  invFun a := ⟨classEquiv.symm ⟨histogramCycles a.val,histogramCycles_zero _ (Or.inl rfl)⟩,by
    apply classEquiv.injective
    apply Subtype.ext
    simpa using a.property⟩
  left_inv Q := by
    apply Subtype.ext
    apply classEquiv.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact histogram_recovery _ (classEquiv Q.val).property _
  right_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (classEquiv (classEquiv.symm ⟨histogramCycles a.val,_⟩)).val (i.val+1) = _
    rw [Equiv.apply_symm_apply,histogramCycles_read]

/-- A field of exactly `N` binary digits, least significant digit first. -/
def histogramField (N m : ℕ) : List Bool :=
  (fixedRadixDigits 2 m N).map (fun d => decide (d = 1))

theorem histogramField_length (N m : ℕ) : (histogramField N m).length = N := by
  simp [histogramField]

theorem histogramField_roundtrip {N m : ℕ} (hm : m < 2^N) :
    encodeDigits 2 ((histogramField N m).map fun b => if b then 1 else 0) = m := by
  unfold histogramField
  rw [List.map_map]
  have hz : ∀ k x : ℕ, ∀ d ∈ fixedRadixDigits 2 x k, d < 2 := by
    intro k
    induction k with
    | zero => simp [fixedRadixDigits]
    | succ k ih =>
      intro x d hd
      simp only [fixedRadixDigits,List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ _ hd
  have hh (ds : List ℕ) (hds : ∀ d ∈ ds, d < 2) :
      List.map ((fun b : Bool => if b then 1 else 0) ∘ fun d => decide (d = 1)) ds = ds := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have hl := hds d (by simp)
      rw [List.map_cons,ih (by intro k hk; exact hds k (by simp [hk]))]
      simp only [Function.comp_apply,decide_eq_true_eq,List.cons.injEq,and_true]
      split <;> omega
  rw [hh _ (hz N m)]
  exact encodeDigits_fixedRadixDigits 2 m N (by decide) hm

theorem histogramField_injective {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : histogramField N a = histogramField N b) : a = b := by
  have hp : ∀ n : ℕ, n < 2^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hh := congrArg (fun w : List Bool => encodeDigits 2 (w.map fun b => if b then 1 else 0)) h
  simpa only [histogramField_roundtrip (ha.trans_lt (hp N)),
    histogramField_roundtrip (hb.trans_lt (hp N))] using hh

def histogramCode {N : ℕ} (a : Histogram N) : List Bool :=
  (List.ofFn fun i : Fin N => histogramField N (a i).val).flatten

theorem histogramCode_length {N : ℕ} (a : Histogram N) : (histogramCode a).length = N*N := by
  unfold histogramCode
  have h (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = N) :
      ws.flatten.length = ws.length*N := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hw w (by simp),ih (fun u hu => hw u (by simp [hu]))]
      exact Nat.add_comm _ _
  rw [h]
  · simp
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact histogramField_length _ _

theorem CountingCertificate_private_eq_of_flatten_eq {N : ℕ} {u v : List (List Bool)}
    (hu : ∀ w ∈ u, w.length = N) (hv : ∀ w ∈ v, w.length = N)
    (hlen : u.length = v.length) (h : u.flatten = v.flatten) : u = v := by
  induction u generalizing v with
  | nil => simpa using hlen.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have ha := hu a (by simp)
      have hb := hv b (by simp)
      have hab : a = b := by
        have htake := congrArg (List.take N) h
        simpa [List.take_append,ha,hb] using htake
      subst b
      simp only [List.flatten_cons,List.append_cancel_left_eq] at h
      rw [ih (fun w hw => hu w (by simp [hw])) (fun w hw => hv w (by simp [hw]))
        (by simpa using hlen) h]

theorem histogramCode_injective (N : ℕ) : Function.Injective (@histogramCode N) := by
  intro a b h
  have hfields := CountingCertificate_private_eq_of_flatten_eq
    (u := List.ofFn fun i : Fin N => histogramField N (a i).val)
    (v := List.ofFn fun i : Fin N => histogramField N (b i).val)
    (by intro w hw; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact histogramField_length _ _)
    (by intro w hw; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact histogramField_length _ _)
    (by simp) h
  funext i
  apply Fin.ext
  apply histogramField_injective (Nat.le_of_lt_succ (a i).isLt) (Nat.le_of_lt_succ (b i).isLt)
  have he := congrArg (fun ws : List (List Bool) => ws[i.val]?) hfields
  simpa [i.isLt] using he

def CanonicalCertificate (p : PermutationInstance) :=
  { w : List Bool // ∃ a : ValidHistogram p, histogramCode a.val = w }

noncomputable def histogramCertificateEquiv (p : PermutationInstance) :
    ValidHistogram p ≃ CanonicalCertificate p :=
  Equiv.ofBijective (fun a => ⟨histogramCode a.val,⟨a,rfl⟩⟩) (by
    constructor
    · intro a b he
      exact Subtype.ext (histogramCode_injective _ (congrArg Subtype.val he))
    · rintro ⟨w, a, rfl⟩
      exact ⟨a,rfl⟩)

noncomputable def quotientCertificateEquiv (p : PermutationInstance) :
    QuotientClasses p.divisor p.target ≃ CanonicalCertificate p :=
  (quotientHistogramEquiv p).trans (histogramCertificateEquiv p)

theorem canonicalCertificate_length (p : PermutationInstance) (w : CanonicalCertificate p) :
    w.val.length = p.val.B.size^2 ∧ w.val.length ≤ p.encode.length^2 := by
  obtain ⟨a,ha⟩ := w.property
  have hw : w.val.length = p.val.B.size^2 := by
    rw [← ha,histogramCode_length,pow_two]
  have hb : p.val.B.size ≤ p.encode.length :=
    (table_size_le_bits p.val.B).trans (by simp [PermutationInstance.encode,Instance.encode])
  exact ⟨hw,hw.le.trans (Nat.pow_le_pow_left hb _)⟩

theorem canonicalCertificate_count (p : PermutationInstance) :
    countPermutationQuotients p = Nat.card (CanonicalCertificate p) :=
  Nat.card_congr (quotientCertificateEquiv p)


theorem arbitraryQuotient_unique_certificate (p : PermutationInstance)
    {S : Type*} [Finite S] (g : S → S)
    (e : p.divisor.State × S ≃ p.target.State)
    (he : ∀ x : p.divisor.State × S, e (p.divisor.next x.1,g x.2) = p.target.next (e x)) :
    ∃! w : CanonicalCertificate p,
      ∃ P : FinitePermutation, classOf P = ((quotientCertificateEquiv p).symm w).val ∧
        ∃ k : S ≃ P.State, ∀ s, k (g s) = P.next (k s) := by
  have hn : Nonempty p.divisor.State := ⟨⟨0,p.val.A_pos⟩⟩
  letI := Fintype.ofFinite S
  let r := Fintype.equivFin S
  let gPerm := Equiv.ofBijective g (finite_map_bijective_of_product hn g e he)
  let Q : FinitePermutation := ⟨_,(r.symm.trans gPerm).trans r⟩
  have hr (q : Q.State) : r.symm (Q.next q) = g (r.symm q) := r.symm_apply_apply _
  have hQr (s : S) : Q.next (r s) = r (g s) := by
    apply r.symm.injective
    rw [hr,r.symm_apply_apply,r.symm_apply_apply]
  let i : Iso (p.divisor.prod Q) p.target :=
    ⟨((Equiv.refl p.divisor.State).prodCongr r.symm).trans e,fun x => by
      change e (p.divisor.next x.1,r.symm (Q.next x.2)) = p.target.next (e (x.1,r.symm x.2))
      rw [hr]
      exact he (x.1,r.symm x.2)⟩
  let C : QuotientClasses p.divisor p.target := ⟨classOf Q,
    (classProduct_classOf _ _).trans ((classOf_eq_iff _ _).mpr ⟨i⟩)⟩
  let H := quotientCertificateEquiv p
  refine ⟨H C,⟨Q,?_,r,fun s => (hQr s).symm⟩,?_⟩
  · change classOf Q = (H.symm (H C)).val
    rw [H.symm_apply_apply]
  · rintro w ⟨P,hP,k,hk⟩
    let j : Iso Q P := ⟨r.symm.trans k,fun q => by
      change k (r.symm (Q.next q)) = P.next (k (r.symm q))
      rw [hr]
      exact hk _⟩
    have hc : classOf P = classOf Q := (classOf_eq_iff _ _).mpr ⟨j.symm⟩
    apply H.symm.injective
    rw [H.symm_apply_apply]
    apply Subtype.ext
    exact hP.symm.trans hc

end ExplicitDivision.Counting





