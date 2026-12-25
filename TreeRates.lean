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

/-- Keep the extra protected edges out of the two groups. -/
theorem tree_cover {s k : Fin 4} {d : E} {A K L B : Finset E}
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    (hL : L.card ≤ 2) (hK : K ⊆ L ∪ B)
    (hrow : ∀ S : Finset E, Disjoint S K → Disjoint S (star g u) →
      (∀ v, (S.erase d ∩ star g v).card = 0 ∨ Odd (S.erase d ∩ star g v).card) →
      ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
        q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
        RootMass s q (fun j => cutState (y j ∘ r)) ∧
        sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
        ∀ a ∈ A, (∑ j, if y j a then q j else 0) =
          if a = d then 0 else if a ∈ S then 1/3 else 2/3) :
    let G := interior (rootGraph u g) o
    ∃ T, Connected G (insert d T) ∧ Connected G (Tᶜ.erase d) ∧
      Disjoint T (star g u) ∧
      ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
        q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
        RootMass s q (fun j => cutState (y j ∘ r)) ∧
        sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
        ∀ a ∈ A, (∑ j, if y j a then q j else 0) =
          if a = d then 0 else if a ∈ T \ B then 1/2 else 2/3 := by
  intro G
  have hn' : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  obtain ⟨T,hT,hU,hk,hu,hsplit⟩ :=
    pinned_halves (root_quartic u hg) (root_six u h6) hn' o hL d
  let R := T \ B
  obtain ⟨l,hl'⟩ := hsplit R sdiff_subset
  rw [live_root_star] at hu
  have hfreq (a : E) :
      2 * (univ.filter fun b => a ∈ color l b).card = Fintype.card Bool := by
    rw [show (univ.filter fun b => a ∈ color l b) = {l a} by
      ext b; simp [color,eq_comm],card_singleton]
    decide
  have hh (b v) : ((color l b ∩ R).erase d ∩ star g v).card = 0 ∨
      Odd ((color l b ∩ R).erase d ∩ star g v).card := by
    simpa only [live_root_star,Equiv.apply_symm_apply] using
      hl' b ((Equiv.optionSubtypeNe u).symm v)
  have hR : Disjoint R K := by
    refine disjoint_left.mpr fun e he he' => ?_
    exact (mem_union.mp (hK he')).elim (disjoint_left.mp hk (mem_sdiff.mp he).1)
      (mem_sdiff.mp he).2
  have hh' (b) := hrow (color l b ∩ R) (hR.mono_left inter_subset_right)
    (hu.mono_left (inter_subset_right.trans sdiff_subset)) (hh b)
  refine ⟨T,hT,hU,hu,?_⟩
  simpa only [show (2:ℝ)/3 - 1/(↑(2:ℕ):ℝ)/3 = 1/2 by norm_num] using
    cover_rates (by decide) (color l) 2 (by decide) hfreq hh'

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
  obtain ⟨K,hK,hrow⟩ := P.selective_law hm hg hl h6 hn hr hi s k hf
  obtain ⟨T,hT,hU,_,hres⟩ := tree_cover (A := univ) (d := d) (B := ∅) (K := K)
    (r := r) (s := s) (k := k) (C := C) (f := f) hg h6 hn o hK subset_union_left
    (by simpa only [mem_univ,forall_true_left] using hrow)
  exact ⟨T,hT,hU,by simpa only [sdiff_empty,mem_univ,forall_true_left] using hres⟩

#print axioms PairCharges.tree_rates
end
end RailBridge.Paired
