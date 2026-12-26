import BinaryPairExchange
import IncidenceFlow

/-!
# Exchange between two spanning trees

Preserve the parity of the incidence count at each vertex. If
the initial trees are paths, each new tree has the same two odd
vertices as before. The graph can have parallel edges.
-/

namespace RailBridge.Binary

open Finset Uniform
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] {g : E → V × V}

/-- Record the sum of edge differences for each test on vertices. -/
def boundaryMap (g : E → V × V) : (E → 𝔽) →+ ((V → 𝔽) → 𝔽) where
  toFun x f := ∑ e, x e * diff g f e
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul,sum_add_distrib]

theorem boundary_zero (x : E → 𝔽) : boundaryMap g x = 0 ↔ Flow g x := by
  exact ⟨fun h f => congrFun h f,fun h => funext h⟩

variable [DecidableEq E] [Fintype V] [DecidableEq V] [Nonempty V]

private theorem connected_parts (S : Finset E) :
    Connected g S ↔ (clusters g S univ).parts.card = 1 := by
  rw [← joins_iff univ_nonempty]
  constructor
  · intro h a _ b _ f hf
    exact h f (fun i hi => hf i (mem_inter.mpr
      ⟨hi,mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)) a b
  intro h f hf a b
  exact h a (mem_univ _) b (mem_univ _) f (fun i hi => hf i (mem_inter.mp hi).1)

/-- A connected set of the correct size contains no binary cycle. -/
theorem tree_zero_of_card {S : Finset E} (hc : Connected g S)
    (hs : S.card + 1 = Fintype.card V) {u : E → 𝔽} (hu : Flow g u)
    (h : ∀ e ∉ S, u e = 0) : u = 0 := by
  obtain ⟨T,ht,htc,htm⟩ := exists_minimal_connecting (g := g) (T := ∅) (F := S)
    (by simpa using hc)
  simp only [union_empty] at htc htm
  have he := card_of_no_flow (g := g) (D := T) (fun _ hw => hw.tree_zero htc htm)
  rw [(connected_parts T).mp htc] at he
  have heq := eq_of_subset_of_card_le ht (by omega)
  subst T
  exact funext (hu.tree_zero htc htm h)

private theorem independent_trees {S : Finset E} (hc : Connected g S) (hd : Connected g Sᶜ)
    (hs : S.card + 1 = Fintype.card V) (ht : Sᶜ.card + 1 = Fintype.card V) :
    IndependentPair (boundaryMap g) (fun e => if e ∈ S then 1 else 0) := by
  intro u hu hv
  have he := tree_zero_of_card hc hs ((boundary_zero _).mp hv)
    (by intro e hn; simp [hn])
  refine tree_zero_of_card hd ht ((boundary_zero _).mp hu) ?_
  intro e hn
  have hi : e ∈ S := by simpa using hn
  simpa [hi] using congrFun he e

private theorem trees_of_independent {y : E → 𝔽} (hy : IndependentPair (boundaryMap g) y)
    (hsize : Fintype.card E + 2 = 2 * Fintype.card V) :
    Connected g (selected y) ∧ Connected g (selected y)ᶜ ∧
      (selected y).card + 1 = Fintype.card V := by
  let T := selected y
  have h₁ := card_of_no_flow (g := g) (D := T) (by
    intro w hw hs
    have he : y * w = w := by
      funext e
      by_cases hp : e ∈ T
      · have : y e = 1 := (show ∀ a : 𝔽, a ≠ 0 → a = 1 by decide) _ (mem_filter.mp hp).2
        simp [this]
      simp [hs e hp]
    have hb := (boundary_zero w).mpr hw
    exact congrFun (hy w hb (by rw [he,hb])))
  have h₂ := card_of_no_flow (g := g) (D := Tᶜ) (by
    intro w hw hs
    have he : y * w = 0 := by
      funext e
      by_cases hp : e ∈ T
      · simp [hs e (by simpa using hp)]
      have : y e = 0 := by simpa [T,selected] using hp
      simp [this]
    exact congrFun (hy w ((boundary_zero _).mpr hw) (by rw [he,map_zero])))
  have h₃ := card_pos.mpr ((clusters g T univ).parts_nonempty univ_nonempty.ne_empty)
  have h₄ := card_pos.mpr ((clusters g Tᶜ univ).parts_nonempty univ_nonempty.ne_empty)
  have hh := card_add_card_compl T
  change Connected g T ∧ Connected g Tᶜ ∧ T.card + 1 = Fintype.card V
  rw [connected_parts,connected_parts]
  omega

/-- Two complementary spanning trees admit a different choice that
preserves all boundary parities. The edges that change class in
each direction have the same nonzero boundary. -/
theorem tree_exchange (hn : 2 ≤ Fintype.card V)
    {S : Finset E} (hc : Connected g S) (hd : Connected g Sᶜ)
    (hs : S.card + 1 = Fintype.card V) (ht : Sᶜ.card + 1 = Fintype.card V) :
    ∃ y : E → 𝔽, let x : E → 𝔽 := fun e => if e ∈ S then 1 else 0
      y ≠ x ∧ Connected g (selected y) ∧ Connected g (selected y)ᶜ ∧
      (selected y).card + 1 = Fintype.card V ∧
      Flow g (x + y) ∧ ¬ Flow g (x * (x + y)) := by
  let x : E → 𝔽 := fun e => if e ∈ S then 1 else 0
  have hsize : Fintype.card E + 2 = 2 * Fintype.card V := by
    have := card_add_card_compl S
    omega
  have hn' : ¬ Function.Injective (boundaryMap g) := by
    intro hi
    have hu := card_of_no_flow (g := g) (D := univ)
      (fun w hw _ => congrFun (hi (show boundaryMap g w = boundaryMap g 0 by
        rw [map_zero,boundary_zero]; exact hw)))
    have hp := card_pos.mpr ((clusters g univ univ).parts_nonempty univ_nonempty.ne_empty)
    rw [card_univ] at hu
    omega
  have hi : IndependentPair (boundaryMap g) x := independent_trees hc hd hs ht
  obtain ⟨y,hne,he,hy⟩ := pair_exchange _ hn' hi
  obtain ⟨ha,hb,hk⟩ := trees_of_independent hy hsize
  have hz : boundaryMap g (x + y) = 0 := by
    rw [map_add,he]
    ext f
    exact (show ∀ a : 𝔽, a + a = 0 by decide) _
  refine ⟨y,hne,ha,hb,hk,(boundary_zero _).mp hz,?_⟩
  intro hf
  apply hne
  have h0 := hi _ hz ((boundary_zero _).mpr hf)
  funext e
  exact (show ∀ a b : 𝔽, a + b = 0 → b = a by decide) _ _ (congrFun h0 e)

#print axioms tree_exchange

end
end RailBridge.Binary
