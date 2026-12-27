import FactorSwaps.ColorPairs
import TenCutHeads

/-!
# The union of the large free parts

A free part is large if it has four or more vertices.
The other parts have one, two or three vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

def large (g : E → V × V) (D : Finset E) : Finset V :=
  univ.filter fun v => 4 ≤ (cell g D v).card

theorem in_large : v ∈ large g D ↔ 4 ≤ (cell g D v).card := by simp [large]

theorem part_closed (ha : A ∈ (clusters g D univ).parts) : Closed g D A := by
  obtain ⟨v,hv⟩ := (clusters g D univ).nonempty_of_mem_parts ha
  rw [← (clusters g D univ).part_eq_of_mem ha hv]
  exact cell_closed _ _ _

theorem part_large (ha : A ∈ (clusters g D univ).parts) (hv : v ∈ A) :
    v ∈ large g D ↔ 4 ≤ A.card := by
  rw [in_large,cell,(clusters g D univ).part_eq_of_mem ha hv]

theorem large_closed (g : E → V × V) (D : Finset E) : Closed g D (large g D) := by
  intro e he
  let A := cell g D (g e).1
  have h₁ : (g e).1 ∈ A := mem_cell _ _ _
  have h₂ : (g e).2 ∈ A := (cell_closed _ _ _ e he).mp h₁
  rw [part_large (cell_mem _ _ _) h₁,part_large (cell_mem _ _ _) h₂]

theorem large_parts (g : E → V × V) (D : Finset E) :
    (clusters g D (large g D)).parts = (clusters g D univ).parts.filter fun A => 4 ≤ A.card := by
  ext A
  constructor
  · intro h
    obtain ⟨hn,hs,hj,hd⟩ := mem_clusters.mp h
    have ha : A ∈ (clusters g D univ).parts := by
      refine mem_clusters.mpr ⟨hn,subset_univ _,hj,disjoint_left.mpr fun e he hb => ?_⟩
      rw [across_full] at hb
      have hi := (large_closed g D).inside_of_border hs he hb
      exact disjoint_left.mp hd he (mem_inter.mpr ⟨hi,hb⟩)
    obtain ⟨v,hv⟩ := hn
    exact mem_filter.mpr ⟨ha,(part_large ha hv).mp (hs hv)⟩
  intro h
  obtain ⟨ha,h₄⟩ := mem_filter.mp h
  obtain ⟨hn,_,hj,hd⟩ := mem_clusters.mp ha
  rw [across_full] at hd
  exact mem_clusters.mpr ⟨hn,fun v hv => (part_large ha hv).mpr h₄,hj,
    hd.mono_right inter_subset_right⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Closed.restrict (ha : Closed g X A) (hs : D ⊆ X) : Closed g D A :=
  fun e he => ha e (hs he)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Closed.inter (ha : Closed g D A) (hb : Closed g D B) : Closed g D (A ∩ B) :=
  fun e he => by simp [ha e he,hb e he]

omit [Fintype V] in
theorem colors_inj (hp : Proper g k) (v : V) : Set.InjOn k (star g v) := by
  intro e he f hf h
  exact card_le_one_iff.mp (hp.star v (k e)).le
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,he⟩)
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.symm⟩,hf⟩)

omit [Fintype V] [DecidableEq E] in
theorem star_tip {e : E} (he : e ∈ star g v) :
    g e = (v,tip g v e) ∨ g e = (tip g v e,v) :=
  (tip_edge (v := v) (a := e) (g := g) (by simpa [Paired.star] using he)).2

omit [Fintype V] [DecidableEq E] in
theorem tip_in {e : E} (hv : v ∉ A) (he : e ∈ star g v) :
    e ∈ border g A ↔ tip g v e ∈ A := by
  rw [mem_border]
  rcases star_tip he with h|h <;> rw [h] <;> simp [hv]

omit [Fintype V] [DecidableEq E] in
theorem Closed.tip_iff {e : E} (h : Closed g X A) (he : e ∈ star g v) (hx : e ∈ X) :
    v ∈ A ↔ tip g v e ∈ A := by
  have hh := h e hx
  rcases star_tip he with h'|h'
  · rw [h'] at hh; exact hh
  rw [h'] at hh
  exact hh.symm

/-- The exits from a free part to large parts at a vertex outside their union. -/
def portsTo (g : E → V × V) (L : Finset V) (v : V) : Finset E := border g L ∩ star g v

omit [Fintype V] in
theorem ports_le (hg : Quartic g) (L : Finset V) (v : V) : (portsTo g L v).card ≤ 4 :=
  (card_le_card inter_subset_right).trans_eq (hg.degree v)

omit [Fintype V] in
theorem ports_inj (hp : Proper g k) (L : Finset V) (v : V) : Set.InjOn k (portsTo g L v) :=
  (colors_inj hp v).mono (show (↑(portsTo g L v) : Set E) ⊆ ↑(star g v) from
    fun _ h => (mem_inter.mp h).2)

omit [Fintype V] in
theorem ports_filter (hs : A ⊆ B) (hv : v ∉ B) :
    ((portsTo g B v).filter fun e => tip g v e ∈ A) = portsTo g A v := by
  have ha : v ∉ A := fun h => hv (hs h)
  ext e
  by_cases he : e ∈ star g v
  · simp [portsTo,he,tip_in ha he,tip_in hv he]
    exact fun h => hs h
  simp [portsTo,he]

theorem ports_sum (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2) (L : Finset V) :
    ∑ v ∈ Lᶜ, (portsTo g L v).card = (border g L).card := by
  have he : border g L ∩ inside g Lᶜ = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e
    simp only [mem_inter,mem_border,mem_inside,mem_compl]
    tauto
  have hc : border g Lᶜ = border g L := by
    ext; simp; tauto
  simpa [portsTo,hc,he] using CycleMidpoint.shore_degrees hl (border g L) Lᶜ

#print axioms large_parts

end
end RailBridge.FactorSwap
