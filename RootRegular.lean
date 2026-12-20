import RootWiring
import TriangleDistinct
import ShoreCuts

/-!
# Regular shore after removal of one label

The zero extension gives each shore cut as a cut of the full graph.
Each nonempty internal component has a minimum of four incidences at the root.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def dartSplit (R : Equiv.Perm (I × Bool)) (r : I) :
    Inner R r ⊕ Fin 4 → I × Bool
  | .inl p => p.1
  | .inr 0 => (r,false)
  | .inr 1 => R (R (r,false))
  | .inr 2 => (r,true)
  | .inr 3 => R (R (r,true))

private def dartJoin (R : Equiv.Perm (I × Bool)) (r : I)
    (p : I × Bool) : Inner R r ⊕ Fin 4 :=
  if h1 : p.1 = r then
    .inr (if p.2 then 2 else 0)
  else if h2 : (R p).1 = r then
    .inr (if (R p).2 then 3 else 1)
  else
    .inl ⟨p,h1,h2⟩

omit [Fintype I] in
private def dartEquiv (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p) :
    Inner R r ⊕ Fin 4 ≃ I × Bool where
  toFun := dartSplit R r
  invFun := dartJoin R r
  left_inv x := by
    rcases x with ⟨p,h1,h2⟩ | j
    · simp [dartSplit,dartJoin,h1,h2]
    · fin_cases j
      · simp [dartSplit,dartJoin]
      · have hne : (R (R (r,false))).1 ≠ r := fun h =>
          hR (R (R (r,false))) (h.trans (congrArg Prod.fst (htri (r,false))).symm)
        simp [dartSplit,dartJoin,hne,htri]
      · simp [dartSplit,dartJoin]
      · have hne : (R (R (r,true))).1 ≠ r := fun h =>
          hR (R (R (r,true))) (h.trans (congrArg Prod.fst (htri (r,true))).symm)
        simp [dartSplit,dartJoin,hne,htri]
  right_inv p := by
    unfold dartJoin
    by_cases h1 : p.1 = r
    · cases hb : p.2 <;> simp [dartSplit,h1,hb] <;> exact Prod.ext h1.symm hb.symm
    · by_cases h2 : (R p).1 = r
      · cases hb : (R p).2
        · have hRp : R p = (r,false) := Prod.ext h2 hb
          simp only [h1,↓reduceDIte,h2,hb,Bool.false_eq_true,↓reduceIte,dartSplit]
          rw [← hRp,htri]
        · have hRp : R p = (r,true) := Prod.ext h2 hb
          simp only [h1,↓reduceDIte,h2,hb,↓reduceIte,dartSplit]
          rw [← hRp,htri]
      · simp [h1,h2,dartSplit]

private def extZero (r : I) (f : Child r → Bool) (i : I) : Bool :=
  if h : i = r then false else f ⟨i,h⟩

private theorem outlet_eq_full_cut (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (ρ : Child r → Equiv.Perm (Fin 4)) (f : Child r → Bool) :
    outlet (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR htri ρ) f =
      (univ.filter fun p : I × Bool => extZero r f p.1 ≠ extZero r f (R p).1).card := by
  rw [card_filter,← Equiv.sum_comp (dartEquiv R r hR htri),Fintype.sum_sum_type]
  unfold outlet crossing
  congr 1
  · apply sum_congr rfl
    intro p _
    simp only [dartEquiv,Equiv.coe_fn_mk,dartSplit,lower,openWire,extZero,p.2.1,p.2.2,↓reduceDIte]
  · apply sum_congr rfl
    intro j _
    fin_cases j
    · have hne : (R (r,false)).1 ≠ r := (hR (r,false)).symm
      change (f ⟨(R (r,false)).1,hne⟩).toNat = _
      simp only [dartEquiv,Equiv.coe_fn_mk,dartSplit,extZero,↓reduceDIte,hne]
      cases f ⟨(R (r,false)).1,hne⟩ <;> rfl
    · have hne : (R (R (r,false))).1 ≠ r := fun h =>
        hR (R (R (r,false))) (h.trans (congrArg Prod.fst (htri (r,false))).symm)
      change (f ⟨(R (R (r,false))).1,hne⟩).toNat = _
      simp only [dartEquiv,Equiv.coe_fn_mk,dartSplit,htri,extZero,hne,↓reduceDIte]
      cases f ⟨(R (R (r,false))).1,hne⟩ <;> rfl
    · have hne : (R (r,true)).1 ≠ r := (hR (r,true)).symm
      change (f ⟨(R (r,true)).1,hne⟩).toNat = _
      simp only [dartEquiv,Equiv.coe_fn_mk,dartSplit,extZero,↓reduceDIte,hne]
      cases f ⟨(R (r,true)).1,hne⟩ <;> rfl
    · have hne : (R (R (r,true))).1 ≠ r := fun h =>
        hR (R (R (r,true))) (h.trans (congrArg Prod.fst (htri (r,true))).symm)
      change (f ⟨(R (R (r,true))).1,hne⟩).toNat = _
      simp only [dartEquiv,Equiv.coe_fn_mk,dartSplit,htri,extZero,hne,↓reduceDIte]
      cases f ⟨(R (R (r,true))).1,hne⟩ <;> rfl

/-- The open shore after removal of one label is regular and connected. -/
theorem open_regular {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I) (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR htri ρ) ∧
    Connected (lower (openWire R r ρ)) univ := by
  have hreg : RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR htri ρ) := by
    refine ⟨?_,?_,?_⟩
    · intro p he
      exact hR p.1 (congrArg Subtype.val he)
    · intro v f hf
      rw [outlet_eq_full_cut R r hR htri ρ f,card_filter]
      have hext (i : I) : extZero r f i = decide (i = v.1) := by
        unfold extZero
        split_ifs with hr
        · subst hr
          simp [v.2.symm]
        · rw [Bool.eq_iff_iff]
          simp [hf,Subtype.ext_iff]
      have hterm (p : I × Bool) :
          (if extZero r f p.1 ≠ extZero r f (R p).1 then 1 else 0) =
            (if p.1 = v.1 then 1 else 0) + (if (R p).1 = v.1 then 1 else 0) := by
        rw [hext,hext]
        by_cases h1 : p.1 = v.1 <;> by_cases h2 : (R p).1 = v.1
        · exact (hR p (h1.trans h2.symm)).elim
        · simp [h1,h2]
        · simp [h1,h2]
        · simp [h1,h2]
      simp_rw [hterm]
      rw [sum_add_distrib,Equiv.sum_comp R (fun p => if p.1 = v.1 then 1 else 0)]
      have htwo : (∑ p : I × Bool, if p.1 = v.1 then 1 else 0) = 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [sum_add_distrib]
        simp
      omega
    · intro f ⟨v,hv⟩
      rw [outlet_eq_full_cut R r hR htri ρ f]
      apply four_of_min_cut htri h3 (by decide) (extZero r f)
      refine ⟨v.1,r,?_⟩
      simp [extZero,v.2,hv]
  refine ⟨hreg,?_⟩
  intro f hf i j
  by_contra hij
  have hpos : ∃ v, f v = true := by
    rcases Bool.eq_false_or_eq_true (f i) with hi | hi
    · exact ⟨i,hi⟩
    · rcases Bool.eq_false_or_eq_true (f j) with hj | hj
      · exact ⟨j,hj⟩
      · exact (hij (hi.trans hj.symm)).elim
  have hneg : ∃ v, (!f v) = true := by
    rcases Bool.eq_false_or_eq_true (f i) with hi | hi
    · rcases Bool.eq_false_or_eq_true (f j) with hj | hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact ⟨j,by simp [hj]⟩
    · exact ⟨i,by simp [hi]⟩
  have hc1 := hreg.cut f hpos
  have hc2 := hreg.cut (fun u => !f u) hneg
  have hz1 : crossing (lower (openWire R r ρ)) (fun _ => 1) f = 0 := by
    unfold crossing
    apply sum_eq_zero
    intro e _
    simp [hf e (mem_univ e)]
  have hz2 : crossing (lower (openWire R r ρ)) (fun _ => 1) (fun u => !f u) = 0 := by
    unfold crossing
    apply sum_eq_zero
    intro e _
    simp [hf e (mem_univ e)]
  rw [outlet,hz1,zero_add] at hc1
  rw [outlet,hz2,zero_add] at hc2
  have hsum : (∑ k : Fin 4, (f ((Prod.fst ∘ openPorts R r hR htri ρ) k)).toNat) +
      (∑ k : Fin 4, (!f ((Prod.fst ∘ openPorts R r hR htri ρ) k)).toNat) = 4 := by
    rw [← sum_add_distrib]
    have hbit (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
    simp [hbit]
  omega

#print axioms open_regular

end
end CutParityLaw.Triangles
