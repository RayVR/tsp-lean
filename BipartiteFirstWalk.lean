import BipartiteExits
import CoreWalk
import JointRank
import RemovableEdges

/-!
# Three fixed tours from a minimal first walk

Use a bipartition on edges incident to vertices in `Kᶜ` with no neighbor in the core `K`.
The first walk supplies an order. Each nonempty subset of `Kᶜ` has an exit of each color.
The cut bound on the core permits three marks.

## Degree limit for added copies

Add one more copy of each edge in `Xᶜ`.
If `X` contains `border g {v}` for each vertex `v` not in `K`, no added copy touches `Kᶜ`.
Then each subset `J` of `Kᶜ` that is not empty has a vertex of degree two or less in `J`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

/-- Show that each subset of `Kᶜ` that is not empty has a vertex of degree two or less. -/
theorem spare_degree_order (K : Finset V)
    (hs : ∀ v ∉ K, border g {v} ⊆ X)
    (hd : ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
      ∃ v ∈ J, (X ∩ inside g J ∩ border g {v}).card ≤ 2) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
      ∃ v ∈ J, (inside h J ∩ border h {v}).card ≤ 2 := by
  intro h J hJ hJK
  obtain ⟨v, hvJ, hvcard⟩ := hd J hJ hJK
  have hvK : v ∉ K := mem_compl.mp (hJK hvJ)
  have hsub : inside h J ∩ border h {v} ⊆ (X ∩ inside g J ∩ border g {v}).image Sum.inl := by
    intro a ha
    obtain ⟨haJ, hav⟩ := mem_inter.mp ha
    cases a with
    | inl e =>
      have heJ : e ∈ inside g J := by simpa [h] using haJ
      have hev : e ∈ border g {v} := by simpa [h] using hav
      exact mem_image.mpr ⟨e, mem_inter.mpr ⟨mem_inter.mpr ⟨hs v hvK hev, heJ⟩, hev⟩, rfl⟩
    | inr e =>
      have hev : e.val ∈ border g {v} := by simpa [h] using hav
      exact False.elim (mem_compl.mp e.property (hs v hvK hev))
  exact ⟨v, hvJ, (card_le_card hsub).trans (card_image_le.trans hvcard)⟩

#print axioms spare_degree_order

/-- Each nonempty subset of `Kᶜ` has an edge of each color in its cut. -/
theorem colored_exits (K : Finset V) (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (D : V → Finset E)
    (hd : ∀ v ∈ Kᶜ, D v ⊆ inside g Kᶜ ∩ border g {v} ∧ (D v).card ≤ 2)
    (ho : ∀ e ∈ inside g Kᶜ, (g e).1 ≠ (g e).2 →
      (e ∈ D (g e).1 ↔ e ∉ D (g e).2))
    (hx : ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
      ∃ v ∈ J, inside g J ∩ border g {v} ⊆ D v)
    (p : V → Bool)
    (hz : ∀ v ∈ Kᶜ, border g {v} ⊆ inside g Kᶜ →
      Even ((border g {v}).filter fun e => portSign g D p v e = true).card) :
    ∃ R B : Finset E, Disjoint R (inside g K) ∧ Disjoint B (inside g K) ∧
      Disjoint R B ∧ R ∪ B ∪ inside g K = univ ∧
      (∀ v ∉ K, (R ∩ border g {v}).card = 2 ∧ (B ∩ border g {v}).card = 2) ∧
      (∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
        (R ∩ border g J).Nonempty ∧ (B ∩ border g J).Nonempty) := by
  obtain ⟨P, t, hp, hex, ht⟩ := signed_exit_pairs Kᶜ
    (fun v hv => h4 v (mem_compl.mp hv)) D hd ho hx p hz
  let S := fun c => ((inside g K)ᶜ : Finset E).filter fun e => t e = c
  have hdj (c : Bool) : Disjoint (S c) (inside g K) :=
    disjoint_compl_left.mono_left (filter_subset _ _)
  obtain ⟨hr, hR⟩ := color_exit_load K P hp hex t ht false
  obtain ⟨hb', hB⟩ := color_exit_load K P hp hex t ht true
  refine ⟨S false, S true, hdj _, hdj _, ?_, ?_,
    fun v hv => ⟨hr v hv, hb' v hv⟩, fun J hn hJ => ⟨hR J hn hJ, hB J hn hJ⟩⟩
  · refine disjoint_left.mpr fun e he he' => ?_
    exact Bool.false_ne_true ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)
  · ext e
    by_cases he : e ∈ inside g K <;> cases h : t e <;> simp [S, he, h]

#print axioms colored_exits

/-- The core cut bounds and the sign parity test give two connected even sets. -/
theorem split_signed [Nonempty V] (K : Finset V)
    (he : EvenState g univ) (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (D : V → Finset E)
    (hd : ∀ v ∈ Kᶜ, D v ⊆ inside g Kᶜ ∩ border g {v} ∧ (D v).card ≤ 2)
    (ho : ∀ e ∈ inside g Kᶜ, (g e).1 ≠ (g e).2 →
      (e ∈ D (g e).1 ↔ e ∉ D (g e).2))
    (hx : ∀ J : Finset V, J.Nonempty → J ⊆ Kᶜ →
      ∃ v ∈ J, inside g J ∩ border g {v} ⊆ D v)
    (p : V → Bool)
    (hz : ∀ v ∈ Kᶜ, border g {v} ⊆ inside g Kᶜ →
      Even ((border g {v}).filter fun e => portSign g D p v e = true).card)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      5 ≤ (inside g K ∩ border g U).card + 2 * ∑ v ∈ U, a v) :
    ∃ Y : Finset E, Connected g Y ∧ EvenState g Y ∧ Connected g Yᶜ ∧ EvenState g Yᶜ := by
  obtain ⟨R, B, hRF, hBF, hRB, hall, hdeg, hj⟩ := colored_exits K h4 D hd ho hx p hz
  let F := inside g K
  have hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ h => mem_inside.mp h
  have hne : K.Nonempty := by
    by_contra h'
    have h := not_nonempty_iff_eq_empty.mp h'
    obtain ⟨e, he'⟩ := (hj univ univ_nonempty (by simp [h])).1
    simpa using mem_border.mp (mem_inter.mp he').2
  have hpos (U : Finset V) (hn : U.Nonempty) (hu : U ⊂ K) :
      0 < (F ∩ border g U).card := by
    have ht : K \ U ⊂ K := by
      obtain ⟨v, hv⟩ := hn
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hu.1 hv))).2 hv⟩
    have hcut : inside g K ∩ border g (K \ U) = inside g K ∩ border g U := by
      ext e
      by_cases h : e ∈ inside g K
      · obtain ⟨h₁, h₂⟩ := mem_inside.mp h
        simp [h, h₁, h₂, not_iff_not]
      · simp [h]
    have h₁ := h5 U hn hu
    have h₂ := h5 _ (sdiff_nonempty.mpr hu.2) ht
    rw [hcut] at h₂
    have hh := sum_sdiff (f := a) hu.1
    unfold F
    omega
  have hfree := core_constant K F hs hpos
  have hpar := port_parity (g := g) K R fun v hv => (hdeg v hv).1
  have hR := exits_connected K R hne hfree fun J hn hJ => (hj J hn hJ).1
  have hB := exits_connected K B hne hfree fun J hn hJ => (hj J hn hJ).2
  have hrank : ∀ f : Fin 3 → V → V,
      (∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2) →
      (∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2) →
      (∑ i, ((K.image (f i)).card - 1)) ≤
        (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card := by
    intro f h0 h1
    refine covered_classes K hne F F hs (Subset.refl _) f a ha
      (fun U hn hu => Or.inr (h5 U hn hu)) ?_
    intro U hn hu hu0 hu1
    refine ⟨saturated_even K F R B hs hRF hBF hRB hall he hpar f h0 h1 U hu0 hu1, ?_⟩
    obtain ⟨e, hh⟩ := card_pos.mp (hpos U hn hu)
    exact not_disjoint_iff.mpr ⟨e, (mem_inter.mp hh).1, (mem_inter.mp hh).2⟩
  obtain ⟨r, hr⟩ := hne
  obtain ⟨Y, -, -, hy⟩ := rank_extension K F R B r hr hs hR hB hRF hBF hRB he hpar hfree hrank
  exact ⟨Y, hy⟩

#print axioms split_signed

/-- Minimality supplies the vertex order. The cut condition uses the spare edge copies. -/
theorem bipartite_first_walk [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X)
    (hl : ∀ e ∈ X, (g e).1 ≠ (g e).2)
    (hm : ∀ Y : Finset E, Y ⊆ X → Connected g Y → EvenState g Y → X.card ≤ Y.card)
    (K : Finset V)
    (p : V → Bool)
    (hb : ∀ v ∈ Kᶜ, border g {v} ⊆ inside g Kᶜ →
      ∀ e ∈ border g {v}, p (g e).1 ≠ p (g e).2)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      let d := (inside g K ∩ border g U).card
      let t := (X ∩ (inside g K ∩ border g U)).card
      5 + t ≤ 2 * d + 2 * ∑ v ∈ U, a v) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  have hbi (v) (hv : v ∈ Kᶜ) (hf : border h {v} ⊆ inside h Kᶜ)
      (e) (he' : e ∈ border h {v}) : p (h e).1 ≠ p (h e).2 := by
    have hf' : border g {v} ⊆ inside g Kᶜ := by
      intro a ha
      have h' := hf (show Sum.inl a ∈ border h {v} by simpa [h] using ha)
      simpa [h] using h'
    cases e with
    | inl e => exact hb v hv hf' e (by simpa [h] using he')
    | inr e => exact hb v hv hf' e.val (by simpa [h] using he')
  have ho := spare_degree_order (g := g) (X := X) K (fun v hv => (h4 v hv).2)
    (fun J hj _ => sparse_first_walk hc he hl hm J hj)
  obtain ⟨D, hD, heD, hxD⟩ := earlier_ports Kᶜ ho
  have hz := portSign_local (g := h) p hbi (fun v hv => hd v (mem_compl.mp hv)) D
  refine split_signed K hp hd D hD heD hxD p hz a ha fun U hn hu => ?_
  have hs : (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
      2 * (inside g K ∩ border g U).card := spare_inside K U
  have hcost := h5 U hn hu
  dsimp only at hcost
  omega

#print axioms bipartite_first_walk


end
end RailBridge.Uniform
