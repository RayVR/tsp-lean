import ClawPair
import CoreWalk

/-!
# Three tours with arbitrary numbers of stars

Use one connected even spanning edge set. In the remaining graph, the fixed edges
and the stars of each color must connect all vertices. The other edges are free.

For each star, connect the outer vertices with free edges.
The path between the first two must use no edge of a subsequent connection.
After the stars change color, these edges must also connect all odd vertices.
The two operations can use the same edges.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]
open TSPRealTours

/-- The same three tours work for all metrics. -/
theorem claw_tours [Nontrivial V] {X : Finset E} (r : V)
    (hc : Connected g X) (he : EvenState g X)
    (hw : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      ∃ (s : Finset I) (R B : Finset (E ⊕ ↥(Xᶜ : Finset E))) (o : I → V)
          (a : I → Fin 3 → E ⊕ ↥(Xᶜ : Finset E)) (x : I → Fin 3 → V)
          (D Q : I → Finset (E ⊕ ↥(Xᶜ : Finset E))),
      Function.Injective o ∧ (∀ i, Function.Injective (a i)) ∧
      (∀ i j, h (a i j) = (o i, x i j) ∨ h (a i j) = (x i j, o i)) ∧
      (∀ i j k, x i j ≠ o k) ∧ (∀ i k, D i ∩ border h {o k} = ∅) ∧
      (∀ i, ∀ f : V → Bool, (∀ e ∈ D i, f (h e).1 = f (h e).2) →
        ∀ j k, f (x i j) = f (x i k)) ∧
      Disjoint R B ∧ (∀ i, Disjoint R (univ.image (a i) ∪ D i)) ∧
      (∀ i, Disjoint B (univ.image (a i) ∪ D i)) ∧
      (∀ i, Q i ⊆ D i) ∧
      (∀ i, ∀ f : V → Bool, (∀ e ∈ Q i, f (h e).1 = f (h e).2) → f (x i 0) = f (x i 1)) ∧
      (∀ t : Finset I, t.Nonempty → ∃ i ∈ t, ∀ k ∈ t, k ≠ i → Disjoint (Q i) (D k)) ∧
      (∀ i ∈ s, R ∩ border h {o i} = ∅) ∧ (∀ i ∈ sᶜ, B ∩ border h {o i} = ∅) ∧
      Connected h (R ∪ s.biUnion fun i => univ.image (a i)) ∧
      Connected h (B ∪ sᶜ.biUnion fun i => univ.image (a i)) ∧
      let P := R ∪ sᶜ.biUnion fun i => univ.image (a i)
      let T := (R ∪ B ∪ univ.biUnion fun i => univ.image (a i))ᶜ
      ∀ f : V → Bool, (∀ e ∈ T, f (h e).1 = f (h e).2) →
        ∀ u v, Odd (P ∩ border h {u}).card → Odd (P ∩ border h {v}).card → f u = f v) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine spare_completion r hc he univ (by simp) ?_
  intro h hp _
  obtain ⟨s, R, B, o, a, x, D, Q, ho, ha, hg, hn, hd, hj, hrb, hx, hy,
    hq, h01, hnxt, hxo, hbo, hr, hb, hf⟩ := hw
  exact claw_pair hp s R B o a x D Q ho ha hg hn hd hj hrb hx hy hq h01 hnxt hxo hbo hr hb
    (odd_connection _ _ hf)

#print axioms claw_tours

end RailBridge.Uniform
