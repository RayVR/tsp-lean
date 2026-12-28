import StableTrees.Divide

/-!
# Separate the shores after deletion of an arbitrary edge set

In a quartic graph, suppose that cuts between two large shores have width at least sixteen.
After deletion of a set of edges, split each remaining region at cuts of width at most seven
if both new regions are large. Count each edge of a split once.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

/-- Every cut of width at most seven after deletion of the specified edges
has a small side in the region. -/
def SmallSide (g : E → V × V) (t : ℕ) (P : Finset E) (J : Finset V) :=
  ∀ W : Finset V, (border g W \ P).card ≤ 7 → (J ∩ W).card < t ∨ (J \ W).card < t

/-- The extra deleted edges separate the regions of a vertex set. -/
def Regions (g : E → V × V) (t : ℕ) (P X : Finset E) (U : Finset V) :=
  ∀ v ∈ U, ∃ J ⊆ U, v ∈ J ∧ SmallSide g t P J ∧
    ∀ e ∈ inside g U, e ∉ P → e ∉ X → ((g e).1 ∈ J ↔ (g e).2 ∈ J)

omit [DecidableEq E] in
theorem region_cross {e : E} (he : e ∈ inside g U) (h : e ∉ border g W) :
    e ∈ inside g (U ∩ W) ∨ e ∈ inside g (U \ W) := by
  simp only [mem_inside,mem_inter,mem_sdiff,mem_border] at *
  tauto

theorem Regions.merge {Y : Finset E}
    (hx : Regions g t P X (U ∩ W)) (hy : Regions g t P Y (U \ W)) :
    Regions g t P (X ∪ Y ∪ (border g W \ P)) U := by
  intro v hv
  by_cases hw : v ∈ W
  · obtain ⟨J,hj,hv,hs,h⟩ := hx _ (mem_inter.mpr ⟨hv,hw⟩)
    refine ⟨J,hj.trans inter_subset_left,hv,hs,?_⟩
    intro e he hp hn
    simp only [mem_union,mem_sdiff,hp,not_false_eq_true,and_true,not_or] at hn
    rcases region_cross he hn.2 with ha|ha
    · exact h _ ha hp hn.1.1
    exact iff_of_false (fun he => (mem_sdiff.mp (mem_inside.mp ha).1).2 (mem_inter.mp (hj he)).2)
      (fun he => (mem_sdiff.mp (mem_inside.mp ha).2).2 (mem_inter.mp (hj he)).2)
  obtain ⟨J,hj,hv,hs,h⟩ := hy _ (mem_sdiff.mpr ⟨hv,hw⟩)
  refine ⟨J,hj.trans sdiff_subset,hv,hs,?_⟩
  intro e he hp hn
  simp only [mem_union,mem_sdiff,hp,not_false_eq_true,and_true,not_or] at hn
  rcases region_cross he hn.2 with ha|ha
  · exact iff_of_false (fun he => (mem_sdiff.mp (hj he)).2 (mem_inter.mp (mem_inside.mp ha).1).2)
      (fun he => (mem_sdiff.mp (hj he)).2 (mem_inter.mp (mem_inside.mp ha).2).2)
  exact h _ ha hp hn.1.2

theorem remaining (g : E → V × V) (P : Finset E) (U W : Finset V) :
    (inside g U \ P).card ≤ (inside g (U ∩ W) \ P).card +
      (inside g (U \ W) \ P).card + (border g W \ P).card := by
  have hp : inside g U \ P ⊆ (inside g (U ∩ W) \ P) ∪
      (inside g (U \ W) \ P) ∪ (border g W \ P) := by
    intro e he
    obtain ⟨hm,hp⟩ := mem_sdiff.mp he
    by_cases h : e ∈ border g W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hp⟩)
    rcases region_cross hm h with hu|hu
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hu,hp⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hu,hp⟩))
  exact (card_le_card hp).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

variable [Fintype V]

def Width (g : E → V × V) (t k : ℕ) :=
  ∀ U : Finset V, t ≤ U.card → t ≤ Uᶜ.card → k ≤ (border g U).card

omit [Fintype V] in
theorem split_count (U W : Finset V) : (U ∩ W).card + (U \ W).card = U.card := by
  have hv : U ∩ W ∪ (U \ W) = U := by ext; simp; tauto
  rw [← card_union_of_disjoint, hv]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2

/-- Each split costs at most seven edges. The quantity on the left
has a reserve of fifty-six for a proper region. -/
theorem partition (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : 0 < t) (hw : Width g t 16) (P : Finset E) (U : Finset V) :
    ∃ X, Regions g t P X U ∧ X.card + 7 * (inside g U \ P).card +
      (if t ≤ U.card ∧ t ≤ Uᶜ.card then 56 else 0) ≤ 14 * U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hs : SmallSide g t P U
    · refine ⟨∅,fun v hv => ⟨U,Subset.rfl,hv,hs,
        fun e he _ _ => iff_of_true (mem_inside.mp he).1 (mem_inside.mp he).2⟩,?_⟩
      have := StableTrees.count hg hl U
      have := card_le_card (sdiff_subset : inside g U \ P ⊆ inside g U)
      rw [card_empty]
      split
      · rename_i he
        have := hw U he.1 he.2
        omega
      omega
    have hx : ∃ W, (border g W \ P).card ≤ 7 ∧ t ≤ (U ∩ W).card ∧ t ≤ (U \ W).card := by
      by_contra! h
      exact hs fun W hw => or_iff_not_imp_left.mpr fun hn => h W hw (not_lt.mp hn)
    obtain ⟨W,hb,hr,hs⟩ := hx
    have ht' := split_count U W
    have h1 : U ∩ W ⊂ U := ⟨inter_subset_left,fun h => by have := card_le_card h; omega⟩
    have h2 : U \ W ⊂ U := ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
    obtain ⟨X,hx,hX⟩ := ih _ h1
    obtain ⟨Y,hy,hY⟩ := ih _ h2
    have hd := fun v (hv : v ∈ U ∩ W) (hv' : v ∈ U \ W) =>
      (mem_sdiff.mp hv').2 (mem_inter.mp hv).2
    have h3 : U ∩ W ⊆ (U \ W)ᶜ := fun v hv => mem_compl.mpr (hd v hv)
    have h4 : U \ W ⊆ (U ∩ W)ᶜ := fun v hv =>
      mem_compl.mpr (fun h => hd v h hv)
    rw [if_pos ⟨hr,hs.trans (card_le_card h4)⟩] at hX
    rw [if_pos ⟨hs,hr.trans (card_le_card h3)⟩] at hY
    refine ⟨_,hx.merge hy,?_⟩
    have := remaining g P U W
    have := card_union_le (X ∪ Y) (border g W \ P)
    have := card_union_le X Y
    split <;> omega

#print axioms partition

/-- The deleted edges, including the extra separations, cost at most
eight times the size of the initial set. -/
theorem regions (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : 0 < t) (hw : Width g t 16) (P : Finset E) :
    ∃ X, P ⊆ X ∧ X.card ≤ 8 * P.card ∧ ∀ v, ∃ J, v ∈ J ∧ SmallSide g t P J ∧ border g J ⊆ X := by
  obtain ⟨Y,hy,he⟩ := partition hg hl ht hw P univ
  refine ⟨P ∪ Y,subset_union_left,?_,?_⟩
  · have h := StableTrees.count hg hl univ
    rw [show border g univ = ∅ by ext; simp,card_empty] at h
    have hh := split_count (inside g univ) P
    have := card_le_card (inter_subset_right : inside g univ ∩ P ⊆ P)
    have := card_union_le P Y
    omega
  intro v
  obtain ⟨J,_,hv,hs,hh⟩ := hy v (mem_univ v)
  refine ⟨J,hv,hs,?_⟩
  intro e he
  exact by_contra fun hn => mem_border.mp he
    (hh e (by simp) (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h)))

#print axioms regions

end
end RailBridge.SparseCuts
