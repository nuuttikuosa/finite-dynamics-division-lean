module

public import Mathlib
public import ExplicitDivision.CopySlotSpec
public import ExplicitDivision.CopyMarkWriter

/-! The changed digit is the upper digit of the chosen pair in value.
It decreases by one. The pair is diagonal exactly when the first copy
of the digit is the one changed. -/

@[expose] public section

namespace ExplicitDivision.TheoremOne

open Section3 Section3.Addresses Compiler

theorem copyParent_digits {n u g : ℕ} (a : Addresses n u g)
    (v : Node u g) (l : Lit n) (hv : a.InCopy v l) (hr : v ≠ a.root v.1 l) :
    let w := a.parent v l hv hr
    let d := w.coordinate.1
    let j := some w.coordinate
    (w.coordinate.2.toNat = 1 - (decide ((v.2 d).1 = (v.2 d).2)).toNat) ∧
      (get v j).val = (v.2 d).2.val ∧
      (get w.node j).val + 1 = (v.2 d).2.val := by
  intro w d j
  have hOther (e : Place g) (he : e ≠ d) : w.node.2 e = v.2 e := by
    have ne (b : Bool) : some (e,b) ≠ j := by
      intro h
      exact he (congrArg Prod.fst (Option.some.inj h))
    exact Prod.ext (Fin.ext (w.agree _ (ne false)).symm) (Fin.ext (w.agree _ (ne true)).symm)
  have he : w.node.2 = Function.update v.2 d (w.node.2 d) := by
    funext e
    by_cases h : e = d
    · subst e; simp
    · rw [Function.update_of_ne h,hOther e h]
  have hR := rank_update v.2 d (w.node.2 d)
  rw [← he] at hR
  have hd := w.descends
  have hPos : position (w.node.2 d)+1 = position (v.2 d) := by omega
  have hV := hv.1 d
  have hW := w.copy.1 d
  unfold position at hPos
  unfold Section3.Path at hV hW
  cases hTag : w.coordinate.2
  · have hJ : j = some (d,false) := congrArg some (Prod.ext rfl hTag)
    have hFix := w.agree (some (d,true)) (by change some (d,true) ≠ j; rw [hJ]; simp)
    change (v.2 d).2.val = (w.node.2 d).2.val at hFix
    have hEq : (v.2 d).1 = (v.2 d).2 := Fin.ext (by omega)
    rw [hJ]
    exact ⟨by simp [hEq],by change (v.2 d).1.val = _; omega,
      by change (w.node.2 d).1.val+1 = _; omega⟩
  · have hJ : j = some (d,true) := congrArg some (Prod.ext rfl hTag)
    have hFix := w.agree (some (d,false)) (by change some (d,false) ≠ j; rw [hJ]; simp)
    change (v.2 d).1.val = (w.node.2 d).1.val at hFix
    have hNe : (v.2 d).1 ≠ (v.2 d).2 := by
      intro h
      have hh := congrArg Fin.val h
      omega
    rw [hJ]
    exact ⟨by simp [hNe],rfl,by change (w.node.2 d).2.val+1 = _; omega⟩

theorem packedCopyAxis_number {g : ℕ} (i : ℕ) (hi : i < (places g).length) (b : Bool) :
    (axisNumber g (some ((places g)[i],b))).val = 2*i+b.toNat := by
  let d := (places g)[i]
  have h := congrArg (fun xs : List ℕ => xs[i]?) (placeIndices_eq_range g)
  have hi' : i < (List.range (3*g)).length := by simpa [places_length] using hi
  have hd : d.1.val*g+d.2.val = i := by
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
      Option.map_some,Option.some.injEq,List.getElem_range,d] using h
  suffices (axisNumber g (some (d,b))).val = 2*(d.1.val*g+d.2.val)+b.toNat by rwa [hd] at this
  rcases d with ⟨j,k⟩
  cases b <;> simp [axisNumber,addressAxes,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  · rfl
  · change (k.val+g*j.val)*2+1 = 1+(k.val+g*j.val)*2
    omega

theorem copySlot_none_at_root {n u g : ℕ} (a : Addresses n u g) (j : Fin 3) (l : Lit n) (i : ℕ)
    (h : IsFirstCopySlot (packedSitePairs (a.root j l)) j.val i) :
    i = (packedSitePairs (a.root j l)).length := by
  rcases h with ⟨he,_⟩|⟨hi,hp,_⟩
  · exact he
  · have hi' : i < (places g).length := by simpa [packedSitePairs] using hi
    have hP := (packedCopySlot_eligible (a.root j l) i hi').mp hp
    have hn : (places g)[i].1 ≠ j := hP.1
    have hzero := hP.2
    simp [root,hn,position] at hzero

end ExplicitDivision.TheoremOne
