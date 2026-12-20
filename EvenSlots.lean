import CycleMatching

/-!
# Even-order matching slots on regular multigraphs

For even order and `0 < k`, a `k`-edge-connected `k`-regular multigraph without
loops gives a finite list of perfect matchings. Each matching selects one
`Fin k` slot at each vertex. Each edge occurs in `1 / k` of these matchings.
-/

namespace CyclePorts

open Finset RailBridge

theorem even_order_law {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hk : 0 < k) (p : (E × Bool) ≃ (V × Fin k))
    (heven : Even (Fintype.card V))
    (hloop : ∀ e, (p (e, false)).1 ≠ (p (e, true)).1)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (M : J → Finset E) (a : J → V → Fin k),
      (∀ j z i, (p.symm (z,i)).1 ∈ M j ↔ i = a j z) ∧
      ∀ e, k * (univ.filter fun j => e ∈ M j).card = Fintype.card J := by
  let d : E → V × V := fun e => ((p (e, false)).1, (p (e, true)).1)
  have hreg : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = k * ∑ v, F v :=
    port_regular p
  have hpt : OddMatching.Point (graphPoint k d) :=
    OddMatching.of_subtour (graphPoint_feasible k hk d hloop hreg hcut) heven
  obtain ⟨J, _, _, M, hcov, hfreq⟩ := hpt.label_cover d hk hloop hreg
  have hslot : ∀ j z, ∃ i₀ : Fin k, ∀ i, (p.symm (z, i)).1 ∈ M j ↔ i = i₀ := by
    intro j z
    obtain ⟨i₀, hi₀, huniq⟩ := port_match p hloop (M j) z (hcov j z)
    exact ⟨i₀, fun i => ⟨fun hi => huniq i hi, fun hi => hi ▸ hi₀⟩⟩
  choose a ha using hslot
  exact ⟨J, inferInstance, inferInstance, M, a, ha, hfreq⟩

#print axioms even_order_law

end CyclePorts
