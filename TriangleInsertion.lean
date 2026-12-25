import SingleRotation
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# A triangle and a second odd cycle from one Euler circuit

At one visit to a label, replace that occurrence by two new labels.
Their other two ports and the vacant port give a triangle. The first
cycle gains one port. Contraction of the three labels restores the input.
-/

namespace RailBridge.Subdivision

open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One cap has three ports. The other cap contains all remaining ports. -/
def TriangleAndCycle (R : Perm (I × Bool)) : Prop :=
  ∃ A : Finset (I × Bool), A.card = 3 ∧ R.IsCycleOn A ∧ R.IsCycleOn (Aᶜ : Finset _)

/-- Each of the two cycles has odd length. -/
theorem TriangleAndCycle.odd {R : Perm (I × Bool)} (h : TriangleAndCycle R) (p : I × Bool) :
    ∃ m : ℕ, Odd m ∧ (R ^ m) p = p := by
  obtain ⟨A,ha,h₁,h₂⟩ := h
  by_cases hp : p ∈ A
  · exact ⟨_,by rw [ha]; exact ⟨1,rfl⟩,h₁.pow_card_apply hp⟩
  refine ⟨_,?_,h₂.pow_card_apply (mem_compl.mpr hp)⟩
  rw [card_compl,ha,Fintype.card_prod,Fintype.card_bool]
  have hh := card_le_univ A
  rw [ha,Fintype.card_prod,Fintype.card_bool] at hh
  exact ⟨Fintype.card I - 2,by omega⟩

namespace Insertion

variable (r : I) (R : Perm (I × Bool))

/-- The two new labels and the old label contract to the same vertex. -/
def fold : I ⊕ Bool → I := Sum.elim id (fun _ => r)

/-- The new port before the specified visit has index `none`.
The remaining three indices describe the triangle. -/
noncomputable def ports : Option (I × Bool) ⊕ Fin 3 ≃ (I ⊕ Bool) × Bool :=
  let a : Option (I × Bool) ⊕ Fin 3 → (I ⊕ Bool) × Bool
    | .inl none => (.inr false,false)
    | .inl (some p) => if p = (r,false) then (.inr true,false) else (.inl p.1,p.2)
    | .inr i => if i = 0 then (.inl r,false) else (.inr (decide (i = 2)),true)
  Equiv.ofBijective a (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by simp; omega⟩
    rintro ⟨i,b⟩
    cases i with
    | inl i =>
      by_cases h : (i,b) = (r,false)
      · exact ⟨.inr 0,by simp only [Prod.mk.injEq] at h; simp [a,h]⟩
      exact ⟨.inl (some (i,b)),by simp [a,h]⟩
    | inr t =>
      cases t <;> cases b
      · exact ⟨.inl none,rfl⟩
      · exact ⟨.inr 1,rfl⟩
      · exact ⟨.inl (some (r,false)),by simp [a]⟩
      exact ⟨.inr 2,rfl⟩)

/-- Insert a port into the original cycle. Rotate the other three together. -/
noncomputable def rotation : Perm ((I ⊕ Bool) × Bool) :=
  (ports r).permCongr (Perm.sumCongr
    (Equiv.swap none (some (r,false)) * R.optionCongr) (finRotate 3))

theorem long_step (p : I × Bool) :
    rotation r R (ports r (.inl (some p))) =
      if R p = (r,false) then ports r (.inl none) else ports r (.inl (some (R p))) := by
  by_cases h : R p = (r,false)
  · simp [rotation,Perm.sumCongr,h]
  simp [rotation,Perm.sumCongr,h,swap_apply_of_ne_of_ne]

theorem new_step :
    rotation r R (ports r (.inl none)) = ports r (.inl (some (r,false))) := by
  simp [rotation,Perm.sumCongr]

theorem triangle_step (i : Fin 3) :
    rotation r R (ports r (.inr i)) = ports r (.inr (finRotate 3 i)) := by
  simp [rotation,Perm.sumCongr]

theorem old_label (p : I × Bool) :
    (ports r (.inl (some p))).1 =
      if p = (r,false) then .inr true else .inl p.1 := by
  by_cases h : p = (r,false) <;> simp [ports,h]

theorem next_label (p : I × Bool) :
    (rotation r R (ports r (.inl (some p)))).1 =
      if R p = (r,false) then .inr false else .inl (R p).1 := by
  rw [long_step]
  split
  · rfl
  rename_i h
  rw [old_label,if_neg h]

/-- The long cycle has one more visit. The three spare ports form the other cycle. -/
theorem two_cycles (hs : ∀ z : I × Bool → Bool,
    (∀ p, z p = z (R p)) → ∀ p q, z p = z q) : TriangleAndCycle (rotation r R) := by
  classical
  let T := rotation r R
  let u (p) := ports r (.inl p)
  let v (i) := ports r (.inr i)
  let A := univ.image v
  have hi : Function.Injective v := (ports r).injective.comp Sum.inr_injective
  have hm (i) : v i ∈ A := mem_image_of_mem v (mem_univ i)
  have hn (p) : u p ∉ A := by
    rintro h
    obtain ⟨i,_,h⟩ := mem_image.mp h
    exact Sum.noConfusion ((ports r).injective h)
  have hout (x) (hx : x ∈ (Aᶜ : Finset _)) : ∃ p, u p = x := by
    obtain ⟨p,rfl⟩ := (ports r).surjective x
    rcases p with p|i
    · exact ⟨p,rfl⟩
    exact (mem_compl.mp hx (hm i)).elim
  have hstep (x) : T.SameCycle x (T x) := Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  have htri (i) : T (v i) = v (finRotate 3 i) := triangle_step r R i
  have hcy (i : Fin 3) : T.SameCycle (v 0) (v i) := by
    have ha := hstep (v 0)
    have hb := hstep (v 1)
    rw [htri] at ha hb
    fin_cases i
    · exact Perm.SameCycle.rfl
    · exact ha
    exact ha.trans hb
  have hold : T.SameCycle (u none) (u (some (r,false))) := by
    rw [show u (some (r,false)) = T (u none) from (new_step r R).symm]
    exact hstep _
  have hlong (p) : T (u (some p)) =
      if R p = (r,false) then u none else u (some (R p)) := long_step r R p
  have hall (o) : T.SameCycle (u none) (u o) := by
    cases o with
    | none => exact Perm.SameCycle.rfl
    | some q =>
      let z (p) := decide (T.SameCycle (u none) (u (some p)))
      have hz (p) : z p = z (R p) := by
        have h : T.SameCycle (u (some p)) (u (some (R p))) := by
          have h := hstep (u (some p))
          rw [hlong] at h
          split at h
          · rename_i hp
            rw [hp]
            exact h.trans hold
          exact h
        simp only [z,decide_eq_decide]
        exact ⟨fun h' => h'.trans h,fun h' => h'.trans h.symm⟩
      have he : z q = true := (hs z hz q (r,false)).trans (decide_eq_true hold)
      exact of_decide_eq_true he
  refine ⟨A,by simp [A,card_image_of_injective _ hi],⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply ((finite_toSet A).injOn_iff_bijOn_of_mapsTo _).mp T.injective.injOn
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [htri]
    exact hm _
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (hcy i).symm.trans (hcy j)
  · apply ((finite_toSet Aᶜ).injOn_iff_bijOn_of_mapsTo _).mp T.injective.injOn
    intro x hx
    obtain ⟨o,rfl⟩ := hout x hx
    cases o with
    | none =>
      rw [show rotation r R (u none) = u (some (r,false)) from new_step r R]
      exact mem_compl.mpr (hn _)
    | some p =>
      rw [hlong]
      split <;> exact mem_compl.mpr (hn _)
  · intro x hx y hy
    obtain ⟨p,rfl⟩ := hout x hx
    obtain ⟨q,rfl⟩ := hout y hy
    exact (hall p).symm.trans (hall q)

#print axioms two_cycles

end Insertion
end RailBridge.Subdivision
