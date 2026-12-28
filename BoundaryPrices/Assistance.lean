import BoundaryPrices.Shared
import BoundaryPrices.Excess
import BoundaryPrices.Cells
import BoundaryPrices.Outside
import BoundaryPrices.Coordinates

/-!
# A common repair allowance on the two shores

The exterior can pay for one specified conflict. The other conflicts
use the interior. The two marginal laws stay fixed.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {cap : E → ℝ} {α : ℝ}

omit [Fintype V] in
theorem split_nontrivial {W : Finset V} (ha : A ⊆ border g S) (h4 : A.card = 4)
    (hw : W ⊆ S) (he : (A ∩ border g W).card = 2) :
    W.Nonempty ∧ (S \ W).Nonempty := by
  constructor
  · by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at he
    have h0 : border g ∅ = ∅ := by ext; simp
    simp [h0] at he
  · apply sdiff_nonempty.mpr
    intro ht
    rw [Subset.antisymm hw ht,inter_eq_left.mpr ha,h4] at he
    contradiction

omit [DecidableEq E] in
private theorem disjoint_edges {e : E} (h₁ : e ∈ inside g S)
    (h₂ : e ∈ inside g (Sᶜ.erase u)) : False :=
  mem_compl.mp (mem_erase.mp (mem_inside.mp h₂).1).2 (mem_inside.mp h₁).1

/-- For a single conflict add the two bounds on cuts with a split. For a conflict with
different splits twice the interior bound suffices. Each necessary
new edge changes one bit in a common choice of coordinates. -/
theorem two_shores (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e)
    (hmin : ∀ W ⊆ S, W.Nonempty → (S \ W).Nonempty →
      α ≤ ∑ e ∈ across g S W, cap e)
    (hs : ∀ k : ↥((A.erase o).powersetCard 2),
      ∀ W ⊆ S, A ∩ border g W = k.val →
      ∀ Z ⊆ Sᶜ.erase u, A ∩ border g Z = k.val →
      (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        (∑ j, q j) + ((∑ e ∈ across g S W, cap e) + ∑ e ∈ across g (Sᶜ.erase u) Z, cap e))
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        (∑ j, q j) + 2*α) :
    ∃ s : ↥((A.erase o).powersetCard 2),
      Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
        (fun i j e => e ∈ inside g S ∪ inside g (Sᶜ.erase u) ∧
          Valid g u ((glue g S (f i) (h j)).addEdges {e}) ∧
          ¬ Valid g u (glue g S (f i) (h j)) ∧
          bitChanges g u S b A o s (f i) e + bitChanges g u Sᶜ b A o s (h j) e = 1) cap := by
  let R := Sᶜ.erase u
  letI : Nonempty ↥((A.erase o).powersetCard 2) :=
    Fintype.card_pos_iff.mp (by rw [three_splits h4 ho]; decide)
  obtain ⟨s,hs'⟩ := one_excess hp hq (split_unique hu ha h4 ho hl) (split_all h4 ho) hm
  let P (i : X) (e : E) := permits g u S b A o f (inside g S) i e ∨
    (e ∈ inside g R ∧ splitAt g u S b A o f i s)
  let Q (j : Y) (e : E) := e ∈ inside g S ∨
    ¬ Trace g u Sᶜ (((h j).addEdges {e}).edges b) A o s.val
  have hA : A ⊆ border g S := ha ▸ inter_subset_right
  have hP (e) (hi : e ∈ inside g S) : e ∉ border g S :=
    fun h => mem_border.mp h (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
  have hQ (e) (hi : e ∈ inside g R) : e ∉ border g S := by
    obtain ⟨h1,h2⟩ := mem_inside.mp hi
    exact fun h => mem_border.mp h (iff_of_false (mem_compl.mp (mem_erase.mp h1).2)
      (mem_compl.mp (mem_erase.mp h2).2))
  have cut {D : Finset E} {i : X} {j : Y} {k}
      (hk : splitAt g u S b A o f i k) (hi : ∀ e, P i e → Q j e → e ∈ D) :=
    split_cut hu hd ha h4 ho hl hk (D := D) (fun e he' => hi e (.inl he') (.inl he'.1))
  refine ⟨s,?_⟩
  refine Routed.change (route_of_two (P := P) (Q := Q) hp hq he hc
    (split_unique hu ha h4 ho hl) (split_all h4 ho)
    (six_split_iff hu hd ha h4 ho hl hr) ?_ ?_) ?_
  · intro D i j k hk hj hi
    obtain ⟨W,hw,hw',hW,_⟩ := cut hk hi
    have hcard : (A ∩ border g W).card = 2 :=
      hw' ▸ (mem_powersetCard.mp k.property).2
    obtain ⟨hw1,hw2⟩ := split_nontrivial hA h4 hw hcard
    have hle := hmin W hw hw1 hw2
    by_cases heq : k = s
    · subst k
      obtain ⟨Z,hz,hz',hZ⟩ := outside_cut hd ha hr hj (D := D)
        (fun e he' hn => hi e (.inr ⟨he',hk⟩) (.inr hn))
      have hdis : Disjoint (across g S W) (across g R Z) :=
        disjoint_left.mpr fun e he₁ he₂ =>
          disjoint_edges (mem_inter.mp he₁).1 (mem_inter.mp he₂).1
      have hsum := hs s W hw hw' Z hz hz'
      rw [← sum_union hdis] at hsum
      exact hsum.trans (add_le_add_left (sum_le_sum_of_subset_of_nonneg
        (union_subset hW hZ) (fun e _ _ => hc e)) _)
    exact (hs' k heq).trans (add_le_add_left (hle.trans
      (sum_le_sum_of_subset_of_nonneg hW (fun e _ _ => hc e))) _)
  · intro D i a j k t hk ht hne hi ha'
    obtain ⟨B,hb,hk',hB,_⟩ := cut hk hi
    obtain ⟨C,hc',ht',hC,_⟩ := cut ht ha'
    have hle := four_cells hA h4 ho hne hb hc' hk' ht' hB hC hc hmin
    exact hm.trans (add_le_add_left hle _)
  · intro i j e hh
    by_cases hv : Valid g u (glue g S (f i) (h j))
    · exact .inl hv
    have ha' := mt (six_split_iff hu hd ha h4 ho hl hr i j).mpr hv
    unfold Join.Compatible at ha'
    push_neg at ha'
    obtain ⟨t,ht,ht'⟩ := ha'
    rcases hh.1 with hv'|⟨he',hk⟩
    · have hne : e ∉ inside g Sᶜ :=
        fun ht => mem_compl.mp (mem_inside.mp ht).1 (mem_inside.mp hv'.1).1
      refine Or.inr ⟨mem_union_left _ hv'.1,repair_of_permits hu hd ha h4 ho hl hr hP i j hv'
        ⟨hv'.1,fun ht => (hne ht).elim⟩,hv,?_⟩
      rw [no_change s hne,add_zero]
      exact interior_bit hu ha h4 ho hl s ht (hv'.2 hv'.1)
    have hn := hh.2.resolve_left fun h => disjoint_edges h he'
    have heq := split_unique hu ha h4 ho hl i s t hk ht
    subst t
    refine Or.inr ⟨mem_union_right _ he',?_,hv,?_⟩
    · have hne : ∀ a ∈ ({e} : Finset E), a ∉ border g S := by simpa using hQ e he'
      apply (six_add_iff hu hd ha h4 ho hl hr hne i j).mpr
      intro t ht ht'
      have heq := split_unique hu ha h4 ho hl i s t hk (trace_sub ht)
      subst t
      exact hn ht'
    rw [no_change s (fun h => disjoint_edges h he'),zero_add]
    exact exterior_bit h4 ho s ht' hn

#print axioms two_shores

end
end RailBridge.ShorePrice
