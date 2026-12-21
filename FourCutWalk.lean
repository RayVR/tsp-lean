import CoreFour
import StarReserve

/-!
# Three tours at core cut size four

Select a connected even first walk. Keep as core the vertices incident to omitted edges.
The vertices with two visits must be independent.
Apply the core cut test only to unions of omitted cycles.
-/

namespace RailBridge.Uniform

open Finset TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

omit [Fintype V] [DecidableEq V] in
private theorem spare_independent (K : Finset V)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    ∀ e, (h e).1 ∈ K ∨ (h e).2 ∈ K := by
  intro h e
  cases e with
  | inl e => exact hi e
  | inr e => exact hi e.val

/-- The marked test uses two copies of each edge minus the copies on the first walk. -/
theorem marked_four_walk [Nontrivial V] (r : V) (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g X) (hc : Connected g X)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (a : V → ℕ) (ha : 0 < ∑ v ∈ K, a v) (hb : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      let P := inside g K ∩ border g U
      4 + (X ∩ P).card ≤ 2 * P.card ∨
        5 + (X ∩ P).card ≤ 2 * P.card + 2 * ∑ v ∈ U, a v)
    (hfull : ∀ U : Finset V, U.Nonempty → U ⊂ K → (∑ v ∈ U, a v) = 0 →
      ∀ W : Finset V, W ∩ K = U →
        5 + (X ∩ border g W).card ≤ 2 * (border g W).card) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  refine core_four_marked K hne hp (spare_independent K hi) hd a ha hb ?_ ?_
  · intro U hn hu
    have hh := hcut U hn hu
    have hsp : (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
        2 * (inside g K ∩ border g U).card := spare_inside K U
    dsimp only at hh
    omega
  · intro U hn hu hz W hw
    have hsp : (border h W).card + (X ∩ border g W).card = 2 * (border g W).card :=
      (spare_copies he).2 W
    have := hfull U hn hu hz W hw
    omega

/-- In the absence of nontrivial four-edge cuts, a core cut of size four suffices
on each proper union of omitted cycles. No order or choice of visits is a hypothesis. -/
theorem independent_four_walk [Nontrivial V] (r : V) (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g X) (hc : Connected g X) (ho : EvenState g Xᶜ)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (hm : ∀ v ∈ K, (Xᶜ ∩ border g {v}).Nonempty)
    (hmin : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ (Uᶜ : Finset V).card → 6 ≤ (border g U).card)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → Disjoint Xᶜ (border g U) →
      4 ≤ (inside g K ∩ border g U).card) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  have hcov : Xᶜ ⊆ inside g K := by
    intro e hec
    by_contra hn
    obtain ⟨i, hei⟩ := exists_outside_border hi hn
    exact mem_compl.mp hec ((h4 i.val i.prop).2 hei)
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  refine core_four K hne hp (spare_independent K hi) hd ?_ (spare_six K he ho hm hmin h6).2
  intro U hn hu
  have hs := lifted_cuts K hcov ho 4 (by decide) (fun _ => 0)
    (by simpa using hcut) U hn hu
  rcases hs with hs | hs
  · exact le_of_eq hs.1.symm
  · simpa [h] using hs

#print axioms marked_four_walk
#print axioms independent_four_walk

end RailBridge.Uniform
