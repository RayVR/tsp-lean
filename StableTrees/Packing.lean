import StableTrees.Distance
import LayerExpansion

/-!
# How many connectors can touch a shore

Count the vertices of a connected shore in disjoint balls.
An edge that touches the shore at distance one contributes at least
the radius or the whole shore. Expansion then bounds the lost edges.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

def contacts (g : E → V × V) (S : Finset E) (U : Finset V) :=
  S.filter fun e => (zone g 1 e ∩ U).Nonempty

theorem incident (hl : ∀ e, (g e).1 ≠ (g e).2)
    (he : e ∈ S) (hf : f ∈ near g e) (hw : f ∈ border g W) : e ∈ contacts g S W := by
  have hv := ends_mem (g := g) (next (center hl 0 e) hf)
  refine mem_filter.mpr ⟨he,?_⟩
  by_cases h : (g f).1 ∈ W
  · exact ⟨_,mem_inter.mpr ⟨hv.1,h⟩⟩
  exact ⟨_,mem_inter.mpr ⟨hv.2,by_contra fun h' => mem_border.mp hw (iff_of_false h h')⟩⟩

theorem grow (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : Joins g univ W)
    (he : (zone g 1 e ∩ W).Nonempty) (r : ℕ) :
    W ⊆ zone g r e ∨ r ≤ (zone g r e ∩ W).card := by
  induction r with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ r ih =>
    have hstep : zone g r e ⊆ zone g (r+1) e :=
      vertices_mono (nested hl (Nat.le_succ _))
    by_cases h : W ⊆ zone g r e
    · exact Or.inl (h.trans hstep)
    right
    have hr := ih.resolve_left h
    by_cases hn : r = 0
    · subst r; exact card_pos.mpr he
    have hs : zone g r e ∩ W ⊂ W :=
      ⟨inter_subset_right,fun h' => h (h'.trans inter_subset_left)⟩
    obtain ⟨a,_,ha⟩ := not_disjoint_iff.mp
      (joins_iff_cut.mp hc _ (card_pos.mp (by omega)) hs)
    obtain ⟨hu,hv,hd⟩ := mem_across.mp ha
    have hm : a ∈ ball g (r+1) e := by
      by_cases hu' : (g a).1 ∈ zone g r e ∩ W
      · exact reach hl (mem_inter.mp hu').1 (star_left hl a)
      have hv' : (g a).2 ∈ zone g r e ∩ W :=
        by_contra fun h' => hd (iff_of_false hu' h')
      exact reach hl (mem_inter.mp hv').1 (star_right hl a)
    have ht := ends_mem (g := g) hm
    apply Nat.succ_le_of_lt
    exact hr.trans_lt (card_lt_card (show zone g r e ∩ W ⊂ zone g (r+1) e ∩ W from
      ⟨inter_subset_inter hstep Subset.rfl, fun h' => hd (iff_of_true
        (h' (mem_inter.mpr ⟨ht.1,hu⟩)) (h' (mem_inter.mpr ⟨ht.2,hv⟩)))⟩))

theorem pack (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : Joins g univ W)
    (hr : 1 ≤ r) (hs : Apart g r S) (hm : 1 < (contacts g S W).card) :
    (contacts g S W).card * r ≤ W.card := by
  let T := contacts g S W
  let F (e) := zone g r e ∩ W
  have hd : Set.PairwiseDisjoint (↑T) F := by
    intro e he f hf hn
    exact (hs e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hn).mono
      inter_subset_left inter_subset_left
  have hmin (e) (he : e ∈ T) : r ≤ (F e).card := by
    refine (grow hl hc (mem_filter.mp he).2 r).resolve_left fun h => ?_
    obtain ⟨f,hf,hn⟩ := exists_ne_of_one_lt_card (s := T) hm e
    obtain ⟨v,hv⟩ := (mem_filter.mp hf).2
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact disjoint_left.mp (hs f (mem_filter.mp hf).1 e (mem_filter.mp he).1 hn)
      (vertices_mono (nested hl hr) ha) (h hb)
  have h : T.biUnion F ⊆ W := biUnion_subset.mpr (fun _ _ => inter_subset_right)
  have hh := card_le_card h
  rw [card_biUnion hd] at hh
  simpa [T] using (sum_le_sum hmin).trans hh

variable [Fintype V]

omit [DecidableEq E] in
theorem expand (hx : Layers.Expands g K) (hu : W.card ≤ Wᶜ.card) :
    W.card ≤ K * (border g W).card := by
  obtain ⟨b,hb⟩ := hx (fun v => decide (v ∈ W))
  rw [card_border_boundary]
  apply le_trans _ hb
  cases b
  · simp [jump]
  · refine hu.trans_eq ?_
    rw [← univ_inter Wᶜ,← filter_mem_eq_inter,card_filter]
    exact sum_congr rfl fun v _ => by by_cases h : v ∈ W <;> simp [jump,h]

/-- A connected shore with at most four unaffected exits touches at most one connector. -/
theorem at_most_one (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Layers.Expands g K) (hr : 10*K < r) (hs : Apart g r S)
    (hc : Joins g univ W) (hu : W.card ≤ Wᶜ.card)
    (hb : (border g W \ S.biUnion (near g)).card ≤ 4) :
    (contacts g S W).card ≤ 1 := by
  by_contra! hm
  have hp := pack hl hc (by omega) hs hm
  let T := contacts g S W
  have hsub : border g W ⊆ (border g W \ S.biUnion (near g)) ∪ T.biUnion (near g) := by
    intro a ha
    by_cases hh : a ∈ S.biUnion (near g)
    · obtain ⟨e,he,hf⟩ := mem_biUnion.mp hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,incident hl he hf ha,hf⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hh⟩)
  have hm' : (T.biUnion (near g)).card ≤ T.card * 8 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := T) (f := fun e => (near g e).card)
      (g := fun _ => 8) (fun e _ => (card_union_le _ _).trans (by rw [hg.degree,hg.degree]))
  have hbound : (border g W).card ≤ T.card * 10 := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    change 1 < T.card at hm
    omega
  have h := hp.trans ((expand hx hu).trans (Nat.mul_le_mul_left _ hbound))
  rw [← mul_assoc,mul_comm K,mul_assoc,mul_comm K] at h
  exact absurd h (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hr (Nat.zero_lt_one.trans hm)))

#print axioms at_most_one

end
end RailBridge.StableTrees
