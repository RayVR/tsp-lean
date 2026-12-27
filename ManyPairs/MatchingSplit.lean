import FourComplements
import FirstTour
import CycleMidpoint.Contacts

/-!
# A matching split from wide cuts

Add two copies of each edge in C. Each cut then has at least six edges.
A parity split gives two sets that cross every cut outside C at least twice.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Both parts cross each nontrivial cut disjoint from C at least twice. -/
theorem matching_split (hg : Quartic g)
    (C : Finset E)
    (h6 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 6 ≤ boundary g f) :
    ∃ R : Finset E, ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) →
      (2 ≤ ∑ e ∈ R, jump (f (g e).1) (f (g e).2)) ∧
      (2 ≤ ∑ e ∈ Rᶜ, jump (f (g e).1) (f (g e).2)) := by
  let F := E ⊕ (Bool × ↥C)
  let G : F → V × V := Sum.elim g (fun a ↦ g a.2.val)
  have hboundary (f : V → Bool) :
      boundary G f = boundary g f + 2 * ∑ e ∈ C, jump (f (g e).1) (f (g e).2) := by
    unfold boundary G F
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have hs : (∑ x : ↥C, jump (f (g x.val).1) (f (g x.val).2)) =
        ∑ x ∈ C, jump (f (g x).1) (f (g x).2) :=
      (sum_subtype C (fun _ ↦ Iff.rfl)
        (fun x : E ↦ jump (f (g x).1) (f (g x).2))).symm
    rw [hs]
    ring
  have hwide (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 6 ≤ boundary G f := by
    by_cases hc : ∀ e ∈ C, f (g e).1 = f (g e).2
    · rw [hboundary]
      exact le_add_right (h6 f hf hc)
    push_neg at hc
    obtain ⟨e,heC,he⟩ := hc
    have hcut := hg.cuts f hf
    have hpos : 1 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2) := by
      apply le_trans (show 1 ≤ jump (f (g e).1) (f (g e).2) by simp [jump,he])
      exact single_le_sum (s := C)
        (f := fun d ↦ jump (f (g d).1) (f (g d).2)) (fun _ _ ↦ Nat.zero_le _) heC
    rw [hboundary]
    omega
  have hall : Connected G univ := by
    intro f hflat u v
    apply Classical.byContradiction
    intro huv
    have hw := hwide f ⟨u,v,huv⟩
    have hz : boundary G f = 0 := sum_eq_zero fun e _ ↦ by
      simp [jump,hflat e (mem_univ _)]
    omega
  have heven : EvenState G univ := by
    intro f
    unfold G F
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have hs : (∑ x : ↥C, (f (g x.val).1 + f (g x.val).2)) =
        ∑ x ∈ C, (f (g x).1 + f (g x).2) :=
      (sum_subtype C (fun _ ↦ Iff.rfl)
        (fun x : E ↦ f (g x).1 + f (g x).2)).symm
    rw [hs]
    have hgzero : (∑ x : E, (f (g x).1 + f (g x).2)) = 0 := by
      simpa using CycleMidpoint.quartic_even hg f
    rw [hgzero]
    simp only [zero_add]
    exact zmod_two_double (∑ e ∈ C, (f (g e).1 + f (g e).2))
  have hshore (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) :
      6 ≤ (border G U).card := by
    rw [card_border_eq_boundary]
    apply hwide
    obtain ⟨u,huU⟩ := hn
    have hproper : ¬univ ⊆ U := fun h ↦ hu (eq_univ_of_forall fun v ↦ h (mem_univ v))
    obtain ⟨v,_,hvU⟩ := not_subset.mp hproper
    exact ⟨u,v,by simp [huU,hvU]⟩
  obtain ⟨W,hW,huse⟩ := Uniform.spare_rank hall (fun _ ↦ 0) (by simp)
    (fun U hn hu ↦ by simpa using hshore U hn hu)
  obtain ⟨S,_,_,hSconn,hSeven,hTconn,hTeven⟩ := Uniform.spare_parity heven W hW huse
  let R := univ.filter fun e : E ↦ Sum.inl e ∈ S
  refine ⟨R,?_⟩
  intro f hf hC
  let U := univ.filter fun v ↦ f v = true
  have hUmem (v : V) : v ∈ U ↔ f v = true := by simp [U]
  have hborder (e : E) : e ∈ border g U ↔ f (g e).1 ≠ f (g e).2 := by
    simp only [mem_border,hUmem]
    cases h₁ : f (g e).1 <;> cases h₂ : f (g e).2 <;> simp [h₁,h₂]
  have hnoextra (a : Bool × ↥C) : Sum.inr a ∉ border G U := by
    simp only [mem_border,G,Sum.elim_inr,hUmem]
    exact fun h ↦ h (by rw [hC a.2.val a.2.property])
  have hcard (T : Finset F) :
      (T ∩ border G U).card =
        ∑ e ∈ univ.filter (fun e : E ↦ Sum.inl e ∈ T), jump (f (g e).1) (f (g e).2) := by
    rw [← filter_mem_eq_inter,card_filter,sum_filter]
    conv_lhs =>
      arg 1
      rw [show T = univ.filter (fun x => x ∈ T) by ext; simp]
    rw [sum_filter]
    simp only [F,Fintype.sum_sum_type]
    have hz : (∑ e : Bool × ↥C, if Sum.inr e ∈ T then
        (if Sum.inr e ∈ border G U then 1 else 0) else 0) = (0 : ℕ) := by
      simp [hnoextra]
    rw [hz,add_zero]
    refine sum_congr rfl fun e _ => ?_
    have h : Sum.inl e ∈ border G U ↔ f (g e).1 ≠ f (g e).2 := by
      simpa only [mem_border,G,Sum.elim_inl] using hborder e
    simp [h,jump,ne_eq]
  have hUnonempty : U.Nonempty := by
    obtain ⟨u,v,huv⟩ := hf
    by_cases hu : f u = true
    · exact ⟨u,by simp [U,hu]⟩
    have huf : f u = false := Bool.eq_false_of_not_eq_true hu
    have hv : f v = true := by
      cases hfv : f v <;> simp_all
    exact ⟨v,by simp [U,hv]⟩
  have hUproper : U ≠ univ := by
    obtain ⟨u,v,huv⟩ := hf
    intro hU
    have hu : f u = true := hUmem u |>.mp (hU ▸ mem_univ u)
    have hv : f v = true := hUmem v |>.mp (hU ▸ mem_univ v)
    exact huv (hu.trans hv.symm)
  have htwice (T : Finset F) (ht : Connected G T) (he : EvenState G T) :
      2 ≤ ∑ e ∈ univ.filter (fun e : E ↦ Sum.inl e ∈ T), jump (f (g e).1) (f (g e).2) := by
    rw [← hcard T]
    have hpos := Uniform.connected_border_pos ht U hUnonempty hUproper
    obtain ⟨k,hk⟩ := Uniform.even_inter_border he U
    omega
  have hRc : univ.filter (fun e : E ↦ Sum.inl e ∈ Sᶜ) = Rᶜ := by
    ext e
    simp [R]
  exact ⟨htwice S hSconn hSeven,hRc ▸ htwice Sᶜ hTconn hTeven⟩

#print axioms matching_split

end
end RailBridge.Paired
