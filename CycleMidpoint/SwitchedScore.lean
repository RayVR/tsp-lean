import CycleMidpoint.CrossingArcs
import CycleMidpoint.Hidden

/-!
# The two new cycles have smaller total label count
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r x y : V} {a b z : ↥P} {U : Finset V} {X Y : Finset E}

theorem Exchange.four (p : Exchange g r a b z v x y U)
    (hx : X ⊆ a.val) (hy : Y ⊆ z.val) (ex : Ends g X x y) (ey : Ends g Y x y)
    (hz : (vertices g Y ∩ (U \ (vertices g a.val ∪ vertices g b.val))).Nonempty)
    (hc : Circuit g (X ∪ Y)) : 4 ≤ (X ∪ Y).card := by
  obtain ⟨u,hu,hR,hux,huy⟩ := p.third hx hy ex ey
  obtain ⟨w,hw⟩ := hz
  obtain ⟨hwy,hwZ⟩ := mem_inter.mp hw
  have hwR := (mem_sdiff.mp hwZ).2
  have hn : w ≠ u := fun h => hwR (h.symm ▸ hR)
  have hxa := ex.first p.xy p.loopless
  have hya := ex.symm.first p.xy.symm p.loopless
  have hnt : w ≠ x := fun h => hwR (mem_union_left _ (h.symm ▸ vertices_mono hx hxa))
  have hnu : w ≠ y := fun h => hwR (mem_union_left _ (h.symm ▸ vertices_mono hx hya))
  have hsub : {w,u,x,y} ⊆ vertices g (X ∪ Y) := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨vertices_mono subset_union_right hwy, hu,
      vertices_mono subset_union_left hxa, vertices_mono subset_union_left hya⟩
  rw [hc.card p.loopless]
  have hcard : ({w,u,x,y} : Finset V).card = 4 := by
    rw [card_insert_of_not_mem (by simp [hn,hnt,hnu]), card_insert_of_not_mem
      (by simp [hux,huy]), card_pair p.xy]
  exact hcard ▸ card_le_card hsub


/-- The opposite new cycle forces two previously independent vertex labels to agree. -/
theorem Exchange.half (p : Exchange g r a b z v x y U) {N : Finset E}
    (hx : X ⊆ a.val) (hy : Y ⊆ z.val) (ex : Ends g X x y) (ey : Ends g Y x y)
    (hz : (vertices g Y ∩ (U \ (vertices g a.val ∪ vertices g b.val))).Nonempty)
    (hc : Circuit g (X ∪ Y)) (hs : N ⊆ a.val ∪ z.val) (hd : Disjoint N (X ∪ Y)) :
    2 * labelCount g N ≤ labelCount g z.val := by
  let R := vertices g a.val ∪ vertices g b.val
  obtain ⟨u,hu,hR,hux,huy⟩ := p.third hx hy ex ey
  obtain ⟨w,hw⟩ := hz
  obtain ⟨hwy,hwZ⟩ := mem_inter.mp hw
  refine two_mul_labelCount_le g N z.val v w ?_ ?_
  · intro f hf
    have hp (t : V) := p.mobile (t := t) f (fun e h => hf e (fun he => h (hs he)))
    have hjoin (q) (hq : q ∈ vertices g (X ∪ Y)) : f q = f v :=
      (hc.constant f (fun e he => hf e (disjoint_right.mp hd he)) hq hu).trans (hp _ hR hux huy)
    have all (q) (hq : q ∈ vertices g a.val) : f q = f v := by
      by_cases he : q = x
      · exact he.symm ▸ hjoin _ (vertices_mono subset_union_left (ex.first p.xy p.loopless))
      by_cases he' : q = y
      · exact he'.symm ▸ hjoin _ (vertices_mono subset_union_left (ex.symm.first p.xy.symm p.loopless))
      exact hp _ (mem_union_left _ hq) he he'
    refine ⟨?_,(hjoin _ (vertices_mono subset_union_right hwy)).symm⟩
    intro e he
    by_cases hn : e ∈ N
    · have ha := (mem_union.mp (hs hn)).resolve_right he
      exact (all _ (ends_mem ha).1).trans (all _ (ends_mem ha).2).symm
    · exact hf e hn
  · have hv : v ∉ U \ R := fun h => (mem_sdiff.mp h).2 (mem_union_left _ p.left)
    refine ⟨fun t => decide (t ∈ U \ R), fun e he => p.hidden_flat e he, ?_⟩
    change decide (v ∈ U \ R) ≠ decide (w ∈ U \ R)
    rw [decide_eq_false hv, decide_eq_true hwZ]
    decide


theorem Exchange.impossible (p : Exchange g r a b z v x y U)
    (hy : Y ⊆ z.val) (ey : Ends g Y x y)
    (hz : (vertices g Y ∩ (U \ (vertices g a.val ∪ vertices g b.val))).Nonempty)
    (hz' : (vertices g (z.val \ Y) ∩ (U \ (vertices g a.val ∪ vertices g b.val))).Nonempty) :
    False := by
  have hne := val_ne p.za.symm
  have hd := p.best.separate a.prop z.prop hne
  have hpar : a.val.card % 2 ≠ z.val.card % 2 := by
    intro he
    have h := p.best.odd_contacts a.prop z.prop hne p.ao (he ▸ p.ao)
    rw [p.both,card_pair p.xy] at h
    omega
  obtain ⟨X,hx,ex⟩ := (p.best.circuit a.prop).arc
    (mem_inter.mp (mem_inter.mp p.xc).1).1 (mem_inter.mp (mem_inter.mp p.yc).1).1
  obtain ⟨Q,hQ,hm,_,hk,hf⟩ := p.best.switch_arcs a.prop z.prop hne p.xy hx hy ex ey
  have ex' := ex.rest hx (p.best.even a.prop)
  have ey' := ey.rest hy (p.best.even z.prop)
  have heq : (∑ Z ∈ Q, evenScore Z) = ∑ Z ∈ P, evenScore Z :=
    Nat.add_right_cancel (by
      have h := hf evenScore
      rw [← arc_scores hd hx hy hpar] at h
      exact h)
  have hn : 4 ≤ (X ∪ Y).card := p.four hx hy ex ey hz (hQ.circuit hm)
  have hn' := p.four sdiff_subset sdiff_subset ex' ey' hz' (hQ.circuit hk)
  have htri : (∑ Z ∈ Q, triangleScore g r Z) = ∑ Z ∈ P, triangleScore g r Z := by
    have h := hf (triangleScore g r)
    have hu (A : Finset E) (ha : 4 ≤ A.card) : triangleScore g r A = 0 :=
      if_neg (fun h => by omega)
    rw [hu _ hn,hu _ hn'] at h
    have := p.best.few hQ heq
    omega
  have hdis : Disjoint (X ∪ Y) ((a.val \ X) ∪ (z.val \ Y)) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨sdiff_disjoint.symm, hd.mono hx sdiff_subset⟩,
       disjoint_union_right.mpr ⟨hd.symm.mono hy sdiff_subset, sdiff_disjoint.symm⟩⟩
  have hnew := p.half hx hy ex ey hz (hQ.circuit hm)
    (union_subset_union sdiff_subset sdiff_subset) hdis.symm
  have hnew' := p.half sdiff_subset sdiff_subset ex' ey' hz' (hQ.circuit hk)
    (union_subset_union hx hy) hdis
  have hid := hf (labelCount g)
  have hle := p.best.cost hQ heq htri
  have hpos := labelCount_pos g a.val
  omega

#print axioms Exchange.impossible

end CycleMidpoint
