import TenCutTree

/-!
# A pair of factors through all large laminar cuts of size ten

Color each edge by the class of its head. If a cut has only one color,
its incoming edges are exactly the ports of that class on the shore.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

private theorem head_map (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {H : V → Finset E} (hu : univ.biUnion H = univ) (ht : ∀ v, (H v).card = 2) :
    ∃ f : E → V, ∀ e v, e ∈ H v ↔ f e = v := by
  have hc (e) : ∃ v, e ∈ H v := by
    obtain ⟨v,_,he⟩ := mem_biUnion.mp (show e ∈ univ.biUnion H by rw [hu]; exact mem_univ _)
    exact ⟨v,he⟩
  choose f hf using hc
  let D (v) := univ.filter fun e => f e = v
  have hs (v) : D v ⊆ H v := fun e h => (mem_filter.mp h).2 ▸ hf e
  have hle (v) (_ : v ∈ univ) : (D v).card ≤ (H v).card := card_le_card (hs v)
  have he : ∑ v, (D v).card = ∑ v, (H v).card := by
    have hd := paid_counts hg hl univ
    simp [inside,border] at hd
    simp only [D,card_filter,ht]
    rw [sum_comm]
    simp
    omega
  have hd (v) : D v = H v := eq_of_subset_of_card_le (hs v)
    ((sum_eq_sum_iff_of_le hle).mp he v (mem_univ _)).ge
  exact ⟨f,fun e v => by simp [← hd,D]⟩

omit [Fintype V] [DecidableEq E] in
private theorem star_color (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {f : E → V} (hf : ∀ e, e ∈ star g (f e)) {e : E} {v : V} (hv : e ∈ star g v) :
    z (f e) = z v ↔ f e = v := by
  refine ⟨fun h => ?_,fun h => congrArg z h⟩
  rcases (star_ends.mp (hf e)).2 with ha|ha <;>
    rcases (star_ends.mp hv).2 with hb|hb
  · exact ha.symm.trans hb
  · exact (hz e (by rw [ha,hb,h])).elim
  · exact (hz e (by rw [ha,hb,h])).elim
  exact ha.symm.trans hb

private theorem constant_border (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {H : V → Finset E} (hs : ∀ v, H v ⊆ star g v ∧ (H v).card = 2)
    {f : E → V} (hf : ∀ e v, e ∈ H v ↔ f e = v) (hA : Large g A) (hr : r ∉ A)
    {b : Bool} (hc : ∀ e ∈ border g A, z (f e) = b) :
    Relevant g z r A ∧ A.biUnion H ∩ border g A = ports g z A b := by
  have hit (e) : e ∈ star g (f e) := (hs _).1 ((hf e _).mpr rfl)
  have hu (e) : e ∈ A.biUnion H ↔ f e ∈ A := by
    simp only [mem_biUnion,hf]
    exact ⟨by rintro ⟨v,hv,h⟩; exact h.symm ▸ hv,fun h => ⟨_,h,rfl⟩⟩
  have he : A.biUnion H ∩ border g A = ports g z A b := by
    ext e
    by_cases h : e ∈ border g A
    · simp only [mem_inter,hu,ports,mem_filter,h,true_and,and_true,← hc e h]
      have hm := mem_border.mp h
      unfold shade
      rcases (star_ends.mp (hit e)).2 with ha|ha
      · rw [← ha]
        by_cases h : (g e).1 ∈ A <;> simp [h,Ne.symm (hz e)]
      rw [← ha]
      by_cases h : (g e).1 ∈ A
      · simp [h,hz e,show (g e).2 ∉ A from fun k => hm (iff_of_true h k)]
      simp [h,show (g e).2 ∈ A by tauto]
    simp [ports,h]
  have hd : (A : Set V).PairwiseDisjoint H := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun e ha hb => huv (((hf e u).mp ha).symm.trans ((hf e v).mp hb))
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hk : (A.biUnion H).card = 2 * A.card := by
    rw [card_biUnion hd]
    simp [fun v => (hs v).2,mul_comm]
  have ha : inside g A ⊆ A.biUnion H := by
    intro e h
    apply (hu e).mpr
    rcases (star_ends.mp (hit e)).2 with ha|ha
    · exact ha ▸ (mem_inside.mp h).1
    exact ha ▸ (mem_inside.mp h).2
  have ht : inside g A ∪ (A.biUnion H ∩ border g A) = A.biUnion H := by
    refine Subset.antisymm (union_subset ha inter_subset_left) fun e h => ?_
    have hh : e ∈ contacts g A := mem_biUnion.mpr ⟨f e,(hu e).mp h,hit e⟩
    rw [contacts_eq hl] at hh
    exact (mem_union.mp hh).elim (mem_union_left _) fun h' => mem_union_right _ (mem_inter.mpr ⟨h,h'⟩)
  have hp := congrArg Finset.card ht
  rw [card_union_of_disjoint ((border_disjoint g A).mono_right inter_subset_right),he] at hp
  have hw := paid_counts hg hl A
  have hb := hA.2.2
  refine ⟨⟨hA,hr,?_⟩,he⟩
  have ht := filter_card_add_filter_neg_card_eq_card (s := border g A)
    (fun e => shade g z A e = true)
  simp only [Bool.not_eq_true] at ht
  unfold ports at *
  cases b <;> rintro (_|_) <;> omega

variable [Nontrivial V]

/-- Each large ten-edge cut contains both colors, with two edges
of each color at every vertex. -/
theorem nested_factors (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hn : Nested g r) :
    ∃ S : Bool → Finset E, (∀ e, ∃! b, e ∈ S b) ∧
      (∀ b v, (S b ∩ star g v).card = 2) ∧
      ∀ b X, Large g X → r ∉ X → ∃ e ∈ border g X, e ∈ S b := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨H,hu,hH,hm⟩ := nested_heads (z := z) (C := univ) (T := ∅) hg hl hw hn
    (.inl ⟨rfl,rfl⟩)
  simp [inside] at hu
  have h (v) := hH v (mem_univ _)
  obtain ⟨f,hf⟩ := head_map hg hl hu (fun v => (h v).2)
  have hit (e) : e ∈ star g (f e) := (h _).1 ((hf e _).mpr rfl)
  let S (b : Bool) := univ.filter fun e => z (f e) = b
  refine ⟨S,fun e => ⟨_,mem_filter.mpr ⟨mem_univ _,rfl⟩,
    fun _ h => (mem_filter.mp h).2.symm⟩,?_,?_⟩
  · intro b v
    have hv : S (z v) ∩ star g v = H v := by
      ext e
      simp only [S,mem_inter,mem_filter,mem_univ,true_and]
      exact ⟨fun h => (hf _ _).mpr ((star_color hz hit h.2).mp h.1),
        fun he => ⟨congrArg z ((hf _ _).mp he),(h v).1 he⟩⟩
    have hx := filter_card_add_filter_neg_card_eq_card (s := star g v)
      (fun e => z (f e) = true)
    have hh := congrArg Finset.card hv
    simp only [S,filter_inter,univ_inter,(h v).2,Bool.not_eq_true,hg.degree] at hh hx ⊢
    cases hzv : z v <;> cases b <;> rw [hzv] at hh <;> omega
  intro b A ha hr
  by_contra! h'
  have hc (e) (he : e ∈ border g A) : z (f e) = !b := by
    have : z (f e) ≠ b := fun ht => h' e he (mem_filter.mpr ⟨mem_univ _,ht⟩)
    cases hd : z (f e) <;> cases b <;> simp_all only [Bool.not_true,Bool.not_false,
      ne_eq,not_true_eq_false,not_false_eq_true]
  obtain ⟨hA,he⟩ := constant_border hg hz h hf ha hr hc
  exact (hm A (subset_univ _) hA).2.2 (!b) he

#print axioms nested_factors

end
end RailBridge.Paired.Ten
