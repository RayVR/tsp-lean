import TwoLinkReserve
import TwoCycleCut

/-!
# Tour budget from two connected groups

An even edge set `Xᶜ` connects two vertex sets `A` and `B`.
Two or more edges connect a vertex in `A` to a vertex in `B`.
A subset `R` of two of these edges is a reserve inside `A ∪ B`.
Then `two_cycle_cut` and `two_link_reserve` give the `2 / 3` tour budget.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

/-- Use two connected groups `A` and `B` and two or more links to get the `2 / 3` tour budget. -/
theorem two_group_tour {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (X : Finset E) (hc : Connected g X) (he : EvenState g X) (ho : EvenState g Xᶜ)
    (A B : Finset V) (hA : Joins g Xᶜ A) (hB : Joins g Xᶜ B)
    (hi : ∀ e, (g e).1 ∉ A ∪ B → (g e).2 ∈ A ∪ B)
    (hd : ∀ v ∉ A ∪ B, (border g {v}).card = 4)
    (hcross : 2 ≤ (univ.filter fun e => ((g e).1 ∈ A ∧ (g e).2 ∈ B) ∨
      ((g e).1 ∈ B ∧ (g e).2 ∈ A)).card) :
    TourBudget g r (fun _ => 2 / 3) := by
  obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hcross
  have hlinks : ∀ e ∈ R, ((g e).1 ∈ A ∧ (g e).2 ∈ B) ∨
      ((g e).1 ∈ B ∧ (g e).2 ∈ A) := fun e heR =>
    (mem_filter.mp (hRsub heR)).2
  have hiR : R ⊆ inside g (A ∪ B) := fun e heR => by
    refine mem_inside.mpr ?_
    rcases hlinks e heR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨mem_union_left B h1, mem_union_right A h2⟩
    · exact ⟨mem_union_right A h1, mem_union_left B h2⟩
  exact two_link_reserve r g hl h4 X hc he (A ∪ B) hi hd R hRcard.le hiR
    (two_cycle_cut g Xᶜ A B ho hA hB R hRcard.ge hlinks)

#print axioms two_group_tour

end RailBridge.Uniform
