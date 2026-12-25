import TriangleInsertion
import ConnectedParityCut

/-!
# Minimum cut and projection after the triangle insertion

Each changed end can remove one crossing. An edge of the triangle pays
for that crossing. If all original labels have one color, the four new
edges and the two changed ends give the lower bound directly.
-/

namespace RailBridge.Subdivision.Insertion

open Finset Equiv CutParityLaw

variable {I : Type} [Fintype I] [DecidableEq I] (r : I) {R : Perm (I × Bool)}

theorem loopless (hR : ∀ p, p.1 ≠ (R p).1) :
    ∀ q, q.1 ≠ (rotation r R q).1 := by
  intro q
  obtain ⟨o,rfl⟩ := (ports r).surjective q
  rcases o with (_|p)|i
  · rw [new_step,old_label,if_pos rfl]
    exact Sum.inr.inj.mt (by decide : false ≠ true)
  · rw [old_label,next_label]
    split <;> split <;> simp [hR p]
  rw [triangle_step]
  fin_cases i
  · exact Sum.inl_ne_inr
  · exact Sum.inr.inj.mt (by decide : false ≠ true)
  exact Sum.inr_ne_inl

private theorem cut_sum (R : Perm (I × Bool)) (z : I ⊕ Bool → Bool) :
    (univ.filter fun q => z q.1 ≠ z (rotation r R q).1).card =
      (∑ p, jump (z (if p = (r,false) then .inr true else .inl p.1))
        (z (if R p = (r,false) then .inr false else .inl (R p).1))) +
      jump (z (.inl r)) (z (.inr false)) + jump (z (.inr true)) (z (.inl r)) +
      2 * jump (z (.inr false)) (z (.inr true)) := by
  rw [card_filter,← Equiv.sum_comp (ports r),Fintype.sum_sum_type,Fintype.sum_option,
    Fin.sum_univ_three,new_step,old_label,if_pos rfl]
  simp only [old_label,next_label,triangle_step,jump,ite_not]
  change (if z (.inr false) = z (.inr true) then 0 else 1) + _ +
    ((if z (.inl r) = z (.inr false) then 0 else 1) +
    (if z (.inr false) = z (.inr true) then 0 else 1) +
    (if z (.inr true) = z (.inl r) then 0 else 1)) = _
  omega

/-- No cut of size two appears in the larger rotation. -/
theorem four_cut (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) :
    ∀ z : I ⊕ Bool → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p => z p.1 ≠ z (rotation r R p).1).card := by
  intro z hz
  rw [cut_sum]
  let f (i : I) := z (.inl i)
  let a := z (.inr false)
  let b := z (.inr true)
  let d (p : I × Bool) := jump (if p = (r,false) then b else f p.1)
    (if R p = (r,false) then a else f (R p).1)
  let l (p : I × Bool) := if p = (r,false) then jump b (f r) else 0
  let u (p : I × Bool) := if p = (r,false) then jump (f r) a else 0
  have he : (∑ p, (d p + l p + u (R p))) =
      (∑ p, d p) + jump b (f r) + jump (f r) a := by
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp R u]
    simp [l,u]
  simp only [apply_ite z]
  change 4 ≤ (∑ p, d p) + jump (f r) a + jump b (f r) + 2 * jump a b
  by_cases hf : PathSubtour.Nonconstant f
  · have h := h4 f hf
    rw [card_filter] at h
    have hc : 4 ≤ ∑ p, (d p + l p + u (R p)) := by
      apply le_trans h
      refine sum_le_sum fun p _ => ?_
      have ht : ∀ x y w, jump x y ≤ jump x w + jump w y := by decide
      simp only [ite_not]
      change jump (f p.1) (f (R p).1) ≤ _
      dsimp only [d,l,u]
      by_cases hp : p = (r,false)
      · subst p
        have hn : R (r,false) ≠ (r,false) :=
          fun h => hR _ (congrArg Prod.fst h.symm)
        simp only [if_true,if_neg hn,add_zero]
        have hj : jump b (f r) = jump (f r) b := by simp [jump,eq_comm]
        rw [hj,add_comm]
        exact ht _ _ _
      by_cases hq : R p = (r,false)
      · simp only [hp,hq,if_false,if_true,add_zero]
        rw [show jump (f r) a = jump a (f r) by simp [jump,eq_comm]]
        exact ht _ _ _
      simp [hp,hq]
    omega
  have heq (i : I) : f i = f r := not_ne_iff.mp (fun hn => hf ⟨i,r,hn⟩)
  have hd (p) : d p = l p + u (R p) := by
    have hn : p = (r,false) → R p ≠ (r,false) :=
      fun hp hq => hR p (by rw [hq,hp])
    by_cases hp : p = (r,false)
    · simp only [d,l,u,if_neg (hn hp),if_pos hp,heq,add_zero]
    simp only [d,l,u,heq,if_neg hp,zero_add]
    split <;> simp [jump]
  have hs : (∑ p, d p) = jump b (f r) + jump (f r) a := by
    simp only [hd,sum_add_distrib,Equiv.sum_comp R u]
    simp [l,u]
  have hn : a ≠ f r ∨ b ≠ f r := by
    apply Classical.byContradiction
    intro hn
    have h := not_or.mp hn
    have hsame (i : I ⊕ Bool) : z i = f r := by
      rcases i with i|(_|_)
      · exact heq i
      · exact not_ne_iff.mp h.1
      exact not_ne_iff.mp h.2
    obtain ⟨x,y,hxy⟩ := hz
    exact hxy ((hsame x).trans (hsame y).symm)
  rw [hs]
  have hlocal : ∀ u v w, v ≠ u ∨ w ≠ u →
      4 ≤ jump w u + jump u v + jump u v + jump w u + 2 * jump v w := by decide
  exact hlocal _ _ _ hn

/-- Each old arc has one representative. The other four arcs contract to loops. -/
theorem fold_sum {M : Type} [AddCommMonoid M] (R : Perm (I × Bool))
    (c : (I ⊕ Bool) × Bool → I → I → M) (hz : ∀ q i, c q i i = 0) :
    (∑ q, c q (fold r q.1) (fold r (rotation r R q).1)) =
      ∑ p, c (ports r (.inl (some p))) p.1 (R p).1 := by
  have ht (p : I × Bool) : fold r (ports r (.inl (some p))).1 = p.1 := by
    rw [old_label]
    split
    · rename_i h
      rw [h]; rfl
    rfl
  have hh (p : I × Bool) : fold r (rotation r R (ports r (.inl (some p)))).1 = (R p).1 := by
    rw [next_label]
    split
    · rename_i h
      rw [h]; rfl
    rfl
  have htri (i : Fin 3) : fold r (ports r (.inr i)).1 = r := by fin_cases i <;> rfl
  have hnew : fold r (ports r (.inl none)).1 = r := rfl
  rw [← Equiv.sum_comp (ports r),Fintype.sum_sum_type,Fintype.sum_option]
  simp only [new_step,triangle_step,ht,hh,htri,hnew,hz,zero_add,sum_const_zero,add_zero]

/-- A cover of the new graph gives one with the same multiplier on the old graph. -/
theorem project_cover {k : ℕ}
    (h : SimpleCover (fun q => (q.1,(rotation r R q).1)) k) :
    SimpleCover (fun p => (p.1,(R p).1)) k := by
  obtain ⟨f,hf,hb,hc⟩ := h
  refine ⟨fun j p => f j (ports r (.inl (some p))),fun j p => hf j _,fun p => hb _,?_⟩
  rintro j z ⟨u,v,hne⟩
  have he := hc j (z ∘ fold r) ⟨.inl u,.inl v,hne⟩
  simp only [crossing,Function.comp_apply] at he
  rw [fold_sum r R (fun q i l => if z i ≠ z l then f j q else 0) (by simp)] at he
  exact he

#print axioms four_cut
#print axioms fold_sum
#print axioms project_cover

end RailBridge.Subdivision.Insertion
