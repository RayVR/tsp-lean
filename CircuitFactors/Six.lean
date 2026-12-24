import CircuitFactors.Incidences
import CircuitFactors.Unique

/-!
# All large six-edge cuts with a common endpoint
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

private theorem pair_for_six (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) :
    ∃ M : V → Finset E, (∀ v, M v ⊆ star g v ∧ (M v).card = 2) ∧
      ∀ v, ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (Aᶜ).card → (border g A).card = 6 →
        (border g A ∩ star g v).card = 2 →
        (M v ∩ (border g A ∩ star g v)).card ≠ 1 := by
  have h (v : V) : ∃ L : Finset E, (L ⊆ star g v ∧ L.card = 2) ∧
      ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (Aᶜ).card → (border g A).card = 6 →
        (border g A ∩ star g v).card = 2 → (L ∩ (border g A ∩ star g v)).card ≠ 1 := by
    by_cases ht : ∃ T : Finset V, 4 ≤ T.card ∧ 4 ≤ (Tᶜ).card ∧
        (border g T).card = 6 ∧ (border g T ∩ star g v).card = 2
    · obtain ⟨T,ht,ht',hd,hv⟩ := ht
      refine ⟨border g T ∩ star g v,⟨inter_subset_right,hv⟩,?_⟩
      intro A ha ha' hc hk
      rw [show (border g T ∩ star g v) ∩ (border g A ∩ star g v) =
        border g T ∩ border g A ∩ star g v by ext; simp]
      exact six_pair_unique hg hl h6 v T A ht ht' ha ha' hd hc hv hk
    obtain ⟨L,hL,hc⟩ := exists_subset_card_eq
      (show 2 ≤ (star g v).card by rw [hg.degree]; decide)
    exact ⟨L,⟨hL,hc⟩,fun A ha ha' hd hv => (ht ⟨A,ha,ha',hd,hv⟩).elim⟩
  choose M hs hm using h
  exact ⟨M,hs,hm⟩

/-- One complementary pair meets all these cuts, even when they cross.
At each vertex incident to two cut edges, the factors separate those edges. -/
theorem bipartite_six (hg : Quartic g) (h6 : SixCuts g)
    (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2) :
    ∃ X : Finset E, (∀ v, (X ∩ star g v).card = 2) ∧
      (∀ v, ((univ \ X) ∩ star g v).card = 2) ∧
      ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (Aᶜ).card → (border g A).card = 6 →
        ∀ v, (border g A ∩ star g v).card = 2 →
          (X ∩ (border g A ∩ star g v)).card = 1 := by
  have hl (e : E) : (g e).1 ≠ (g e).2 := fun h => hb e (congrArg b h)
  obtain ⟨M,hm,hs⟩ := pair_for_six hg hl h6
  obtain ⟨X,hx,hM⟩ := bipartite_halves hg b hb M fun v =>
    ⟨(hm v).1, by rw [(hm v).2]; decide⟩
  refine ⟨X,hx,rest_factor hg hx,fun A ha ha' hd v hv =>
    split_at_star (M := M) hg (hx v) (hm v) ?_ hv (hs v A ha ha' hd hv)⟩
  have h := hM v
  rw [(hm v).2] at h
  omega

#print axioms bipartite_six

/-- The same list serves all vertices and all the indicated cuts.
For each vertex the good rows work simultaneously on all of its requests. -/
theorem six_incidence_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E, ∃ B : V → Finset (Fin (3 * q)),
      (∀ i v, (X i ∩ star g v).card = 2) ∧ (∀ v, 2 * q ≤ (B v).card) ∧
      ∀ v i, i ∈ B v → ∀ A : Finset V, 4 ≤ A.card → 4 ≤ (Aᶜ).card →
        (border g A).card = 6 → (border g A ∩ star g v).card = 2 →
          (X i ∩ (border g A ∩ star g v)).card = 1 := by
  obtain ⟨M,hm,hs⟩ := pair_for_six hg hl h6
  obtain ⟨q,hq,X,hx,hf⟩ := frequent_pairs hg hl h6 hn hm
  refine ⟨q,hq,X,fun v => univ.filter fun i => (X i ∩ M v).card = 1,
    hx,fun v => by simpa only [card_filter] using hf v,?_⟩
  intro v i hi A ha ha' hd hv
  exact split_at_star (M := M) hg (hx i v) (hm v) (mem_filter.mp hi).2 hv
    (hs v A ha ha' hd hv)

#print axioms six_incidence_rows

end
end RailBridge.Paired
