import FlexibleRates
import ForestRates
import LiveRoot

/-!
# Two complementary connected sets with different color frequencies

The omitted edge can complete the first set. The second set avoids it.
All ordinary vertex charges have nonpositive mean.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {f : E} {C : V → (E → Bool) → ℝ}

/-- Both colors have a connected set of edges with a guaranteed frequency.
The first set includes the omission. The other set avoids it. -/
theorem PairCharges.tree_rates (P : PairCharges g u C)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s k : Fin 4) (hf : f ∉ star g u) (o : Rest u) :
    let G := interior (rootGraph u g) o
    let d := if s = 0 then r k else f
    ∃ T, Connected G (insert d T) ∧ Connected G (Tᶜ.erase d) ∧
      ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
        q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
        RootMass s q (fun j => cutState (y j ∘ r)) ∧
        sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
        ∀ a, (∑ j, if y j a then q j else 0) =
          if a = d then 0 else if a ∈ T then 1/2 else 2/3 := by
  intro G d
  obtain ⟨K,hK,hrow⟩ := P.cover_rates hm hg hl h6 hn hr hi s k hf
  have hn' : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  obtain ⟨T,hT,hU,hk,hu,l,hl'⟩ :=
    pinned_halves (root_quartic u hg) (root_six u h6) hn' o hK d
  rw [live_root_star] at hu
  have hfreq (a : E) :
      2 * (univ.filter fun b => a ∈ color l b).card = Fintype.card Bool := by
    rw [show (univ.filter fun b => a ∈ color l b) = {l a} by
      ext b; simp [color,eq_comm],card_singleton]
    decide
  have hh (b v) : ((color l b ∩ T).erase d ∩ star g v).card = 0 ∨
      Odd ((color l b ∩ T).erase d ∩ star g v).card := by
    simpa only [live_root_star,Equiv.apply_symm_apply] using
      hl' b ((Equiv.optionSubtypeNe u).symm v)
  refine ⟨T,hT,hU,?_⟩
  simpa only [show (2:ℝ)/3 - 1/(↑(2:ℕ):ℝ)/3 = 1/2 by norm_num] using
    hrow Bool (by decide) (color l) 2 (by decide) hfreq T hk hu hh

#print axioms PairCharges.tree_rates
end
end RailBridge.Paired
