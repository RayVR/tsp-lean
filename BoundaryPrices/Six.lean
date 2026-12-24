import BoundaryPrices.Glue
import BoundaryPrices.Root

/-!
# The two color counts on a clean six-edge cut
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}
  {d : Row E} {R : Finset (Row E)}

omit [Fintype V] in
theorem active_of_clean (hs : ∀ e ∈ border g S, (g e).1 ≠ u ∧ (g e).2 ≠ u)
    (hh : Disjoint d.H (border g S)) (b : Bool) :
    active g u S (d.edges b) = color d.x b ∩ border g S := by
  ext e
  by_cases h : e ∈ border g S
  · have hn : e ∉ d.H := fun h' => disjoint_left.mp hh h' h
    simp only [mem_active,Row.edges,mem_union,mem_inter,hn,h,(hs e h).1,(hs e h).2]
    simp [show ¬(g e).1 = u from (hs e h).1,show ¬(g e).2 = u from (hs e h).2]
  · simp only [mem_active,mem_inter,h,and_false,false_and]

omit [Fintype V] in
theorem color_count (g : E → V × V) (S : Finset V) (x : E → Bool) (b : Bool) :
    (color x b ∩ border g S).card + (color x (!b) ∩ border g S).card = (border g S).card := by
  have he : color x b ∩ border g S ∪ color x (!b) ∩ border g S = border g S := by
    ext e
    cases hv : x e <;> cases b <;> simp [color,hv]
  have hd : Disjoint (color x b ∩ border g S) (color x (!b) ∩ border g S) := by
    refine disjoint_left.mpr fun e h h' => ?_
    have a := (mem_filter.mp (mem_inter.mp h).1).2
    have a' := (mem_filter.mp (mem_inter.mp h').1).2
    cases b <;> simp_all
  rw [← card_union_of_disjoint hd,he]

/-- If both colors connect after deletion, exactly two and four edges cross. -/
theorem six_counts (hg : Quartic g)
    (hs : ∀ e ∈ border g S, (g e).1 ≠ u ∧ (g e).2 ≠ u)
    (h6 : (border g S).card = 6) (hh : Disjoint d.H (border g S))
    (hv : Valid g u d) :
    ∃ b, (color d.x b ∩ border g S).card = 4 ∧ (color d.x (!b) ∩ border g S).card = 2 := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g S).card by omega)
  have hp (b : Bool) : 0 < (color d.x b ∩ border g S).card := by
    rw [← active_of_clean hs hh]
    by_contra! h
    have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    let f := fun v => decide (v ∈ S)
    have heq : ∀ k ∈ d.edges b, (g k).1 ≠ u → (g k).2 ≠ u → f (g k).1 = f (g k).2 := by
      intro k hk h1 h2
      by_contra hn
      have hB : k ∈ border g S := mem_border.mpr (fun h' => hn (decide_eq_decide.mpr h'))
      have hk' := mem_active.mpr (And.intro (And.intro hk hB) (And.intro h1 h2))
      simp [hempty] at hk'
    exact mem_border.mp he (decide_eq_decide.mp (hv.2 b f heq _ _ (hs e he).1 (hs e he).2))
  have ht := hp true
  have hf := hp false
  have h := color_count g S d.x true
  simp only [Bool.not_true] at h
  obtain ⟨k,hk⟩ := even_inter_border (even_color hv.1 hg true) S
  by_cases ha : (color d.x true ∩ border g S).card = 4
  · exact ⟨true,ha,by simp only [Bool.not_true]; omega⟩
  · exact ⟨false,by omega,by simp only [Bool.not_false]; omega⟩

/-- Three fixed interior choices suffice at fixed prices. Only two are needed
unless the four edges at the root have the more frequent crossing color. -/
theorem six_representatives (hg : Quartic g) (hu : u ∉ S)
    (hs : ∀ e ∈ border g S, (g e).1 ≠ u ∧ (g e).2 ≠ u)
    (h6 : (border g S).card = 6) (hh : Disjoint d.H (border g S))
    (b : Bool) (hb : (color d.x b ∩ border g S).card = 4)
    (hl : ∀ r ∈ R, Local g u S r ∧ Same g S r d)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v)) :
    ∃ K ⊆ R, ∃ L ⊆ R, K ⊆ L ∧ K.card ≤ 2 ∧ L.card ≤ 3 ∧
      Represents g u S d w C R (fun s => if star g u ⊆ color s.x b then L else K) := by
  classical
  let A (a : Bool) := color d.x a ∩ border g S
  have hsml : (A (!b)).card = 2 := by
    have := color_count g S d.x b
    dsimp [A]
    omega
  have ha : ∀ a, active g u S (d.edges a) = A a := active_of_clean hs hh
  have hpos (a) : (A a).Nonempty := by
    rw [← card_pos]
    rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) a b with rfl|rfl
    · change 0 < (color d.x _ ∩ border g S).card
      omega
    · omega
  choose p hp using hpos
  have he (a : Bool) (r) (hr : r ∈ R) (T) (ht : Trace g u S (r.edges a) (A a) (p a) T) :
      Even T.card := by
    have hown : color r.x a ∩ border g S = A a := (hl _ hr).2.own a
    have hv := ht.even_own hu ((hl _ hr).1.1 a) subset_union_left (by rw [hown])
    rwa [hown,inter_eq_left.mpr ht.1] at hv
  obtain ⟨K,hK,D,hD,hk,hd,hbest⟩ :=
    retain_pairs (Y' := fun r => r.edges b) (hp b) hb (he b) (bill g S w C)
  have hU := union_subset hK hD
  refine ⟨K,hK,K ∪ D,hU,subset_union_left,hk,(card_union_le _ _).trans (by omega),?_⟩
  have hsub (s : Row E) : (if star g u ⊆ color s.x b then K ∪ D else K) ⊆ R := by
    split <;> assumption
  refine represents_of_fits hc hl ha hp hsub ?_
  intro s hsd hv r hr hf
  obtain ⟨j,hj,hfit,hcost⟩ := hbest _ _ hr (hf b)
  have hj' : j ∈ (if star g u ⊆ color s.x b then K ∪ D else K) := by
    rcases hj with h|⟨h,hsep⟩
    · split
      · exact mem_union_left _ h
      · exact h
    · have h4 := hsep.root_edges (hp b) hb (even_color hv.1 hg b) subset_union_left
        (hsd.own b) (fun e hA => hs _ (mem_inter.mp hA).2)
      have hroot : star g u ⊆ color s.x b := by
        have eq : color s.x b ∩ star g u = star g u :=
          eq_of_subset_of_card_le inter_subset_right ((hg.degree u).le.trans h4)
        exact inter_eq_right.mp eq
      rw [if_pos hroot]
      exact mem_union_right _ h
  refine ⟨j,hj',?_,hcost⟩
  intro a
  rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) a b with e|e
  · exact e.symm ▸ hfit
  subst a
  intro T ht _
  apply card_eq_zero.mp
  obtain ⟨k,hk'⟩ := he _ j (hsub s hj') _ ht
  have hm := card_le_card ht.erase_subset
  rw [card_erase_of_mem (hp _),hsml] at hm
  omega

#print axioms six_counts
#print axioms six_representatives

end
end RailBridge.ShorePrice
