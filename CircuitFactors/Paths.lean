import CircuitFactors.TwoPorts

/-!
# Interior edges for a pair of boundary colors
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

/-- A maximum cut of an edge set keeps each of its components connected. -/
private theorem bipartite_inside {U : Finset V} {F : Finset E}
    (hj : Joins g F U) :
    ∃ J ⊆ F, Joins g J U ∧ ∃ b : V → Bool, ∀ e ∈ J, b (g e).1 ≠ b (g e).2 := by
  let L (b : V → Bool) := (F ∩ inside g U).filter fun e => b (g e).1 ≠ b (g e).2
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => (L b).card) univ_nonempty
  refine ⟨L b,(filter_subset _ _).trans inter_subset_left,?_,b,
    fun _ he => (mem_filter.mp he).2⟩
  intro x hx y hy c hc
  apply hj x hx y hy c
  let a (v : V) := b v ^^ c v
  have hs : L b ⊆ L a := by
    intro e he
    obtain ⟨hi,hb'⟩ := mem_filter.mp he
    have h := hc e (mem_inter.mpr ⟨he,(mem_inter.mp hi).2⟩)
    refine mem_filter.mpr ⟨hi,?_⟩
    simp [a,h,hb']
  have heq : L b = L a := eq_of_subset_of_card_le hs (hb _ (mem_univ a))
  intro e he
  by_cases h : b (g e).1 = b (g e).2
  · by_contra hk
    have he' : e ∈ L a := mem_filter.mpr ⟨he,by simp [a,h,hk]⟩
    exact (mem_filter.mp (heq.symm ▸ he' : e ∈ L b)).2 h
  exact hc e (mem_inter.mpr ⟨mem_filter.mpr ⟨he,h⟩,(mem_inter.mp he).2⟩)

omit [Fintype V] [DecidableEq E] in
/-- The three interior ends omit at least one vertex of a larger shore. -/
private theorem missed_vertex (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} {B : Finset E} (hb : B ⊆ border g A) (hc : B.card < A.card) :
    ∃ v ∈ A, Disjoint B (star g v) := by
  let t (e : E) := if (g e).1 ∈ A then (g e).1 else (g e).2
  have hn : ¬ A ⊆ B.image t := fun h => not_le.mpr hc ((card_le_card h).trans card_image_le)
  obtain ⟨v,hv,h⟩ := not_subset.mp hn
  refine ⟨v,hv,disjoint_left.mpr fun e he hs => h (mem_image.mpr ⟨e,he,?_⟩)⟩
  have hn := mem_border.mp (hb he)
  rcases (star_iff hl).mp hs with h₁|h₂
  · simp [t,h₁,hv]
  · have h₁ : (g e).1 ∉ A := fun he' => hn (iff_of_true he' (h₂.symm ▸ hv))
    simp [t,h₁,h₂]

/-- A shore that packs two trees, one without a specified vertex,
retains a spanning tree after the selection of two boundary edges and parity paths. -/
theorem removable_ports (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} (ha : 4 ≤ A.card)
    (ht : ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A)
    {B : Finset E} (hb : B ⊆ border g A) (hc : B.card = 3) :
    ∃ D : Finset E, D ∩ border g A ⊆ B ∧ (D ∩ border g A).card = 2 ∧
      D ⊆ inside g A ∪ border g A ∧
      (∃ b : V → Bool, ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2) ∧
      Even (D ∩ inside g A).card ∧ (∀ v ∈ A, Even (D ∩ star g v).card) ∧
      Joins g (inside g A \ D) A := by
  obtain ⟨v,hv,h⟩ := missed_vertex hl hb (by omega)
  obtain ⟨F,hf,hj⟩ := ht v hv
  obtain ⟨J,hJF,hJ,b,hb'⟩ := bipartite_inside hf
  have hk (u : V) (hu : u ∈ A) (hu' : u ∉ A.erase v) : Disjoint B (star g u) := by
    have heq : u = v := by simpa [hu] using hu'
    exact heq.symm ▸ h
  obtain ⟨D,hD,hd,hi,he,hs,h₀⟩ := two_ports hl b hb' (erase_subset v A) hJ hb hc.ge hk
  refine ⟨D,hD,hd,hs,⟨b,fun e he => hb' e (h₀ he)⟩,hi,he,joins_mono hj ?_⟩
  intro e he
  obtain ⟨hi',hn⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨hi',fun hd' => hn (hJF (h₀ (mem_inter.mpr ⟨hd',hi'⟩)))⟩

#print axioms removable_ports

end
end RailBridge.Paired
