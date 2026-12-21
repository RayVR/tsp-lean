import ForcedBorder
import CoreWalk

/-!
# Switch cuts

A cut with no edge in `A` contains all edges of `F` at a vertex in `K`.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- If a cut `border g U` has no edge in `A`, then a vertex `v` in `K` has odd degree in `A` and `F ∩ border g {v} ⊆ border g U`. -/
theorem switch_cuts (A F : Finset E) (K : Finset V)
    (h : ∀ v ∈ K, Odd (A ∩ border g {v}).card)
    (hj : ∀ f : V → Bool, (∀ e ∈ A, f (g e).1 = f (g e).2) →
      (∀ v ∈ K, ∃ e ∈ F ∩ border g {v}, f (g e).1 = f (g e).2) →
      ∀ u v, f u = f v) :
    ∀ U : Finset V, U.Nonempty → U ≠ univ → A ∩ border g U = ∅ →
      ∃ W : Finset V, Odd (A ∩ border g W).card ∧ F ∩ border g W ⊆ border g U := by
  intro U hne hnu hA
  let f : V → Bool := fun v => decide (v ∈ U)
  have hfA : ∀ e ∈ A, f (g e).1 = f (g e).2 := by
    intro e heA
    have heB : e ∉ border g U := fun heB => by
      simpa [hA] using mem_inter.mpr ⟨heA, heB⟩
    rw [mem_border, not_not] at heB
    simp [f, heB]
  have hneq : ¬ ∀ u v, f u = f v := by
    intro hall
    obtain ⟨u, hu⟩ := hne
    have hnotall : ¬ ∀ v, v ∈ U := fun hU => hnu (eq_univ_iff_forall.mpr hU)
    push_neg at hnotall
    obtain ⟨v, hv⟩ := hnotall
    have hfv := hall u v
    simp [f, hu, hv] at hfv
  have hfail : ¬ ∀ v ∈ K, ∃ e ∈ F ∩ border g {v}, f (g e).1 = f (g e).2 :=
    fun hK => hneq (hj f hfA hK)
  push_neg at hfail
  obtain ⟨v, hvK, hve⟩ := hfail
  refine ⟨{v}, h v hvK, fun e he => mem_border.mpr fun hiff => hve e he ?_⟩
  simp [f, hiff]

#print axioms switch_cuts

end RailBridge.Uniform

/-!
## Three tours from local choices of edges

Use a first connected even set. In the graph with two copies of the omitted edges,
give some edges a fixed color. An odd vertex of one color must get a free edge of that color.
The choices need not be independent.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

/-- One more edge at each specified vertex of odd degree can give a connection. -/
theorem switch_pair (R B : Finset E) (hd : Disjoint R B) (he : EvenState g univ)
    (hfree : ∀ U : Finset V, (R ∪ B)ᶜ ∩ border g U = ∅ → Even (R ∩ border g U).card)
    (hj : ∀ A ∈ ({R, B} : Finset (Finset E)), ∀ f : V → Bool,
      (∀ e ∈ A, f (g e).1 = f (g e).2) →
      (∀ v, Odd (A ∩ border g {v}).card →
        ∃ e ∈ (R ∪ B)ᶜ ∩ border g {v}, f (g e).1 = f (g e).2) →
      ∀ u v, f u = f v) :
    ∃ Y, Connected g Y ∧ EvenState g Y ∧ Connected g Yᶜ ∧ EvenState g Yᶜ := by
  classical
  refine odd_cut_pair R B hd he hfree fun A ha => ?_
  let K := univ.filter fun v => Odd (A ∩ border g {v}).card
  apply switch_cuts A _ K (fun _ hv => (mem_filter.mp hv).2)
  exact fun f hf h => hj A ha f hf fun v hv => h v (mem_filter.mpr ⟨mem_univ v, hv⟩)

#print axioms switch_pair

/-- The same tour list works for all symmetric metrics. -/
theorem switch_tours [Nontrivial V] (r : V) (hc : Connected g X) (he : EvenState g X)
    (hw : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      ∃ R B, Disjoint R B ∧
        (∀ U : Finset V, (R ∪ B)ᶜ ∩ border h U = ∅ → Even (R ∩ border h U).card) ∧
        ∀ A ∈ ({R, B} : Finset (Finset _)), ∀ f : V → Bool,
          (∀ e ∈ A, f (h e).1 = f (h e).2) →
          (∀ v, Odd (A ∩ border h {v}).card →
            ∃ e ∈ (R ∪ B)ᶜ ∩ border h {v}, f (h e).1 = f (h e).2) →
          ∀ u v, f u = f v) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine spare_completion r hc he univ (by simp) ?_
  intro h hp _
  obtain ⟨R, B, hd, hf, hj⟩ := hw
  exact switch_pair R B hd hp hf hj

#print axioms switch_tours

end RailBridge.Uniform
