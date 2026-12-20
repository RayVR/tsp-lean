import TriangleEightCut
import TriangleUniformPorts

/-!
# Distinct marked labels

At minimum cut three, only one label is common to its two triangles.
At minimum cut two, a cut of the labels has four or more edges.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem same_mark (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (p : I × Bool) : Same R p (mark R D p) := by
  unfold mark
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

omit [Fintype I] [DecidableEq I] in
theorem same_rotates {R : Equiv.Perm (I × Bool)} (htri : ∀ p, R (R (R p)) = p)
    (p q : I × Bool) : Same R p (R q) ↔ Same R p q := by
  have h : Same R q (R q) := Or.inr (Or.inl rfl)
  exact ⟨fun a => same_trans htri a (same_symm htri h),fun a => same_trans htri a h⟩

theorem separate_ends {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (i : I) {p q : I × Bool} (hp : Same R (i,false) p) (hq : Same R (i,true) q)
    (hi : i ≠ p.1) : p.1 ≠ q.1 := by
  classical
  intro he
  let U : Finset (I × Bool) := { (i,false),R (i,false),R (R (i,false)),
    (i,true),R (i,true),R (R (i,true)) }
  have hm (z) : z ∈ U ↔ Same R (i,false) z ∨ Same R (i,true) z := by
    simp only [U,mem_insert,mem_singleton,Same]
    simp only [eq_comm (a := z)]
    tauto
  have hc : U.card ≤ 6 := by
    unfold U
    repeat apply card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
    simp
  let f (z) := decide (z ∈ U)
  have hf (z) : f (R z) = f z := by
    simp only [f,decide_eq_decide,hm,same_rotates htri]
  have hfi (b) : f (i,b) = true := by
    cases b <;> simp [f,hm,Same]
  have hpq : p ≠ q := by
    rintro rfl
    exact Bool.false_ne_true (congrArg Prod.snd (same_fst hR htri
      (same_trans htri hp (same_symm htri hq)) rfl))
  have hfp (b) : f (p.1,b) = true := by
    have hh : (p.1,b) = p ∨ (p.1,b) = q := by
      rcases p with ⟨p,u⟩
      rcases q with ⟨q,v⟩
      cases u <;> cases v <;> cases b <;> simp_all only [Prod.mk.injEq] <;> simp_all
    rcases hh with h | h
    · rw [h]
      exact decide_eq_true ((hm _).mpr (Or.inl hp))
    · rw [h]
      exact decide_eq_true ((hm _).mpr (Or.inr hq))
  obtain ⟨z,_,hz⟩ := exists_mem_not_mem_of_card_lt_card
    (s := U) (t := univ) (by rw [card_univ,Fintype.card_prod,Fintype.card_bool]; omega)
  have ht := h3 f hf ⟨(i,false),z,by rw [hfi]; simp [f,hz]⟩
  have hbound : (univ.filter fun u => f (u,false) ≠ f (u,true)).card +
      ∑ u, (if u = i then 2 else 0) + ∑ u, (if u = p.1 then 2 else 0) ≤ U.card := by
    have hcount : (∑ v, if f v then 1 else 0) = U.card := by
      rw [← sum_filter]
      simp [f]
    rw [← hcount,Fintype.sum_prod_type,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [Fintype.sum_bool]
    by_cases hu : u = i
    · subst u; simp [Fintype.sum_bool,hfi,hi]
    by_cases hv : u = p.1
    · subst u; simp [Fintype.sum_bool,hfp,hu]
    cases h₀ : f (u,false) <;> cases h₁ : f (u,true) <;>
      simp [Fintype.sum_bool,h₀,h₁,hu,hv]
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at hbound
  omega

/-- Two triangles at an unmarked label have different marked labels. -/
theorem distinct_marks {R : Equiv.Perm (I × Bool)} {k : ℕ}
    {D : Fin (3 * k) → Finset I}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (hd : ∀ j, Matching R (D j)) :
    ∀ j i, i ∉ D j →
      (mark R (D j) (i,false)).1 ≠ (mark R (D j) (i,true)).1 := by
  classical
  intro j i hi
  apply separate_ends hR htri h3 hsize i (same_mark _ _ _) (same_mark _ _ _)
  exact fun h => hi (h.symm ▸ mark_mem (hd j) (i,false))

omit [DecidableEq I] in
theorem four_of_min_cut {R : Equiv.Perm (I × Bool)} {d : ℕ}
    (htri : ∀ p, R (R (R p)) = p)
    (hcut : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      d ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) (hd : 2 ≤ d) :
    ∀ z : I → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p : I × Bool => z p.1 ≠ z (R p).1).card := by
  classical
  intro z hn
  rw [minority_count R z htri]
  let g : I × Bool → Bool := fun p => majority R z p
  let M := univ.filter fun p : I × Bool => z p.1 ≠ g p
  change 4 ≤ 2 * M.card
  by_contra! hlt
  have hM : M.card ≤ 1 := by omega
  have hg (p : I × Bool) : g (R p) = g p :=
    (majority_rotate R z htri p).symm
  have hconstant : ∀ p q, g p = g q := by
    by_contra hnconst
    push_neg at hnconst
    obtain ⟨p,q,hpq⟩ := hnconst
    have hsep := hcut g hg ⟨p,q,hpq⟩
    let S := univ.filter fun i => g (i,false) ≠ g (i,true)
    let side (i : I) : Bool := if z i ≠ g (i,false) then false else true
    have hside (i : ↑S) : z i.1 ≠ g (i.1,side i.1) := by
      by_cases hi : z i.1 ≠ g (i.1,false)
      · have hs : side i.1 = false := if_pos hi
        rw [hs]
        exact hi
      · have hs := (mem_filter.mp i.2).2
        have hi' : z i.1 = g (i.1,false) := not_ne_iff.mp hi
        have ht : z i.1 ≠ g (i.1,true) := by
          intro ht
          exact hs (hi'.symm.trans ht)
        have hside : side i.1 = true := if_neg hi
        rw [hside]
        exact ht
    let φ : ↑S → ↑M := fun i => ⟨(i.1,side i.1), by
      simp only [M, mem_filter, mem_univ, true_and, g]
      exact hside i⟩
    have hφ : Function.Injective φ := by
      intro i j hij
      exact Subtype.ext (congrArg (fun p => p.1.1) hij)
    have hc := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_coe, Fintype.card_coe] at hc
    change d ≤ S.card at hsep
    omega
  obtain ⟨a,b,hab⟩ := hn
  have ha : z a ≠ g (a,false) ∨ z b ≠ g (b,false) := by
    by_cases ha : z a ≠ g (a,false)
    · exact Or.inl ha
    · right
      intro hb
      have ha' : z a = g (a,false) := not_ne_iff.mp ha
      exact hab (ha'.trans ((hconstant (a,false) (b,false)).trans hb.symm))
  rcases ha with ha | hb
  · have hfalse : (a,false) ∈ M := by simp [M, ha]
    have htrue : (a,true) ∈ M := by
      simp only [M, mem_filter, mem_univ, true_and]
      exact fun h => ha (h.trans (hconstant (a,true) (a,false)))
    have := card_le_one.mp hM (a,false) hfalse (a,true) htrue
    simp at this
  · have hfalse : (b,false) ∈ M := by simp [M, hb]
    have htrue : (b,true) ∈ M := by
      simp only [M, mem_filter, mem_univ, true_and]
      exact fun h => hb (h.trans (hconstant (b,true) (b,false)))
    have := card_le_one.mp hM (b,false) hfalse (b,true) htrue
    simp at this

#print axioms distinct_marks
#print axioms four_of_min_cut

end
end CutParityLaw.Triangles
