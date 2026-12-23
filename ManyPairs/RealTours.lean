import RailFold.Contacts
import EndCycle
import ManyPairs.Support

/-!
# Tour bounds for points with at most four positive entries per row
-/

namespace RailBridge.Paired
open Finset TSPRealTours
open scoped Classical
noncomputable section

open FractionalCuts

/-- The positive entries of a real subtour point give one weighted edge for each support pair. -/
theorem positive_presentation {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V) (y : E → ℝ),
      x = RailFold.edges g y ∧
      (∀ e, (g e).1 ≠ (g e).2) ∧
      (∀ e, 0 < y e ∧ y e ≤ 1) ∧
      (∀ v, (star g v).card =
        (univ.filter fun u => 0 < x v u).card) ∧
      ∀ e, y e = x (g e).1 (g e).2 := by
  let o := Fintype.equivFin V
  let S := (univ : Finset (V × V)).filter fun e =>
    o e.1 < o e.2 ∧ 0 < x e.1 e.2
  let E := ↥S
  let g : E → V × V := fun e => e.val
  let y : E → ℝ := fun e => x (g e).1 (g e).2
  have hne : ∀ e, (g e).1 ≠ (g e).2 := by
    intro e he
    have hlt := (mem_filter.mp e.property).2.1
    simp [g, he] at hlt
  have hedge (v w : V) :
      RailFold.edges g y v w =
        (if (v,w) ∈ S then x v w else 0) + (if (w,v) ∈ S then x w v else 0) := by
    unfold RailFold.edges
    change (∑ e : ↥S, x e.val.1 e.val.2 * edgeInd e.val.1 e.val.2 v w) = _
    rw [sum_coe_sort S (fun e => x e.1 e.2 * edgeInd e.1 e.2 v w)]
    have he (e : V × V) : x e.1 e.2 * edgeInd e.1 e.2 v w =
        (if (v,w) = e then x e.1 e.2 else 0) +
          (if (w,v) = e then x e.1 e.2 else 0) := by
      rcases e with ⟨s,t⟩
      simp [edgeInd, Prod.mk.injEq, mul_add, mul_ite, and_comm]
    simp_rw [he]
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  have hpoint : x = RailFold.edges g y := by
    funext v w
    rw [hedge]
    by_cases hvw : v = w
    · subst w
      simp [S, hx.diag_zero]
    by_cases hp : 0 < x v w
    · have ho : o v < o w ∨ o w < o v := lt_or_gt_of_ne (fun h => hvw (o.injective h))
      rcases ho with ho | ho
      · simp [S, hp, hx.symm, ho, not_lt_of_ge ho.le]
      · simp [S, hp, hx.symm, ho, not_lt_of_ge ho.le]
    · have hz : x v w = 0 := le_antisymm (not_lt.mp hp) (hx.nonneg v w)
      have hz' : x w v = 0 := by rw [← hx.symm]; exact hz
      simp [S, hz, hz']
  have hy : ∀ e, 0 < y e ∧ y e ≤ 1 := by
    intro e
    refine ⟨(mem_filter.mp e.property).2.2, HalfCuts.subtour_edge_le_one hn hx (hne e)⟩
  refine ⟨E, inferInstance, g, y, hpoint, hne, hy, ?_, fun _ => rfl⟩
  intro v
  let U := univ.filter fun u => 0 < x v u
  let other (e : E) := if (g e).1 = v then (g e).2 else (g e).1
  have other_left {e : E} (he : (g e).1 = v) : other e = (g e).2 := by
    simp [other, he]
  have other_right {e : E} (he : (g e).2 = v) : other e = (g e).1 := by
    have hfirst : (g e).1 ≠ v := fun h => hne e (h.trans he.symm)
    simp [other, hfirst]
  change (RailBridge.Paired.star g v).card = U.card
  apply card_bij (fun e _ => other e)
  · intro e he
    have hi := (CycleMidpoint.star_iff hne).mp he
    rcases hi with hi | hi
    · have hp := (mem_filter.mp e.property).2.2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [other_left hi, ← hi]
      exact hp
    · have hp := (mem_filter.mp e.property).2.2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [other_right hi, hx.symm, ← hi]
      exact hp
  · intro a ha b hb hab
    have ha' := (CycleMidpoint.star_iff hne).mp ha
    have hb' := (CycleMidpoint.star_iff hne).mp hb
    apply Subtype.ext
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · apply Prod.ext
      · exact ha'.trans hb'.symm
      · rw [other_left ha', other_left hb'] at hab
        exact hab
    · have hla := (mem_filter.mp a.property).2.1
      have hlb := (mem_filter.mp b.property).2.1
      change o (g a).1 < o (g a).2 at hla
      change o (g b).1 < o (g b).2 at hlb
      rw [other_left ha', other_right hb'] at hab
      rw [ha'] at hla
      rw [hb', ← hab] at hlb
      exfalso
      exact (lt_asymm hla hlb).elim
    · have hla := (mem_filter.mp a.property).2.1
      have hlb := (mem_filter.mp b.property).2.1
      change o (g a).1 < o (g a).2 at hla
      change o (g b).1 < o (g b).2 at hlb
      rw [other_right ha', other_left hb'] at hab
      rw [ha', hab] at hla
      rw [hb'] at hlb
      exfalso
      exact (lt_asymm hlb hla).elim
    · apply Prod.ext
      · rw [other_right ha', other_right hb'] at hab
        exact hab
      · exact ha'.trans hb'.symm
  · intro u hu
    have hp := (mem_filter.mp hu).2
    have huv : v ≠ u := by
      intro h
      subst u
      rw [hx.diag_zero] at hp
      linarith
    have ho : o v < o u ∨ o u < o v := lt_or_gt_of_ne (fun h => huv (o.injective h))
    rcases ho with ho | ho
    · let e : E := ⟨(v,u), mem_filter.mpr ⟨mem_univ _, ho, hp⟩⟩
      have he : e ∈ star g v := (CycleMidpoint.star_iff hne).mpr (Or.inl rfl)
      exact ⟨e, he, by simp [other, e, g]⟩
    · let e : E := ⟨(u,v), mem_filter.mpr ⟨mem_univ _, ho, by rwa [hx.symm]⟩⟩
      have he : e ∈ star g v := (CycleMidpoint.star_iff hne).mpr (Or.inr rfl)
      exact ⟨e, he, by simp [other, e, g, huv, Ne.symm huv]⟩

#print axioms positive_presentation

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}

/-- Unit edges can have higher prices. Edges of weight at most a quarter
can have lower prices. The estimate saves two thirds of the base price. -/
theorem real_subquartic_tour (hn : 3 ≤ Fintype.card V)
    (hx : SubtourFeasible x) (hd : ∀ v, (univ.filter fun u => 0 < x v u).card ≤ 4)
    (o : V)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i j, 0 < x i j →
      c i j = a ∨ (x i j ≤ 1/4 ∧ c i j ≤ a) ∨ (x i j = 1 ∧ a ≤ c i j)) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*a ≤ 4 * objective c x := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨E,_,g,y,hxy,hl,hy,hcard,hval⟩ := positive_presentation hn hx
  have hdeg (v : V) : (star g v).card ≤ 4 := (hcard v).trans_le (hd v)
  obtain ⟨l,ht,hw⟩ := tour_of_fractional_support g hl hdeg (hxy ▸ hx) hy o cs cz ct ha
  refine ⟨l,ht,hw.trans ?_⟩
  rw [← hxy]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun e _ => sub_nonpos.mpr ?_
  have hc := hp (g e).1 (g e).2 (by rw [← hval e]; exact (hy e).1)
  rw [← hval e] at hc
  rcases hc with h|⟨hy',h⟩|⟨hy',h⟩
  · simp [h]
  · rw [max_eq_left (by linarith)]
    have hmul := mul_le_mul_of_nonpos_right (show 4*y e ≤ 1 by linarith)
      (show c (g e).1 (g e).2 - a ≤ 0 by linarith)
    rwa [one_mul] at hmul
  · rw [hy',mul_one,max_eq_right (by linarith)]

#print axioms real_subquartic_tour

end
end RailBridge.Paired
