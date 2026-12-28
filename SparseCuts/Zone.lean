import SparseCuts.Regions

/-!
# A region around a candidate edge

When the ball avoids the edges of the partition, all its vertices
belong to one region. A connected shore that touches the edge and
meets the region in fewer than the radius many vertices lies in this ball.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] in
theorem within (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : (g e).1 ∈ J)
    (h : Disjoint (ball g t e) (border g J)) : zone g t e ⊆ J := by
  have hs (f) (hf : f ∈ ball g t e) : (g f).1 ∈ J ↔ (g f).2 ∈ J :=
    by_contra fun hn => disjoint_left.mp h hf (mem_border.mpr hn)
  have h' (i) (hi : i ≤ t) (a) (ha : a ∈ ball g i e) : (g a).1 ∈ J ∧ (g a).2 ∈ J := by
    induction i generalizing a with
    | zero =>
      obtain rfl : a = e := by simpa [ball] using ha
      exact ⟨hv,(hs _ (center hl _ a)).mp hv⟩
    | succ i ih =>
      have he := hs a (nested hl hi ha)
      obtain ⟨b,hb,hc⟩ := mem_biUnion.mp ha
      obtain ⟨hx,hy⟩ := ih (Nat.le_of_succ_le hi) _ hb
      simp only [near,mem_union,star_iff hl] at hc
      rcases hc with (h₁|h₁)|(h₁|h₁)
      · exact ⟨h₁.symm ▸ hx,he.mp (h₁.symm ▸ hx)⟩
      · exact ⟨he.mpr (h₁.symm ▸ hx),h₁.symm ▸ hx⟩
      · exact ⟨h₁.symm ▸ hy,he.mp (h₁.symm ▸ hy)⟩
      exact ⟨he.mpr (h₁.symm ▸ hy),h₁.symm ▸ hy⟩
  intro v hv
  obtain ⟨a,ha⟩ := (vertex_iff hl).mp hv
  have hp := h' t le_rfl a (mem_inter.mp ha).1
  rcases (star_iff hl).mp (mem_inter.mp ha).2 with rfl|rfl
  · exact hp.1
  exact hp.2

theorem inside_core (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : Disjoint (ball g t e) (S.biUnion (near g))) :
    zone g t e ⊆ (vertices g S)ᶜ := by
  intro v hv
  obtain ⟨a,ha⟩ := (vertex_iff hl).mp hv
  have hp := mem_inside.mp (away_from hl (disjoint_left.mp h (mem_inter.mp ha).1)).2
  rcases (star_iff hl).mp (mem_inter.mp ha).2 with rfl|rfl
  · exact hp.1
  exact hp.2

omit [Fintype V] in
theorem new_apart (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : Apart g 1 S) (h : Disjoint (ball g 3 e) S) :
    Apart g 1 (insert e S) := by
  intro a ha₀ b hb₀ hne
  rcases mem_insert.mp ha₀ with rfl|ha <;> rcases mem_insert.mp hb₀ with rfl|hb
  · exact absurd rfl hne
  · exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp h (common hl hu hv) hb
  · exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp h (common hl hv hu) ha
  exact hs _ ha _ hb hne

omit [Fintype V] in
theorem through (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Joins g univ W) (hm : (zone g 1 e ∩ W).Nonempty)
    (hc : (J ∩ W).card < t) (hj : zone g t e ⊆ J) : W ⊆ zone g t e :=
  (grow hl hw hm t).resolve_right
    (not_le.mpr ((card_le_card (inter_subset_inter hj Subset.rfl)).trans_lt hc))

#print axioms within

end
end RailBridge.SparseCuts
