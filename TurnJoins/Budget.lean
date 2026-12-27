import TurnJoins.Walks

/-!
# A constant repair allowance on the joined graph

The distribution on pairs can enter further substitutions where only
the repair allowance matters. Each pair pays at most 199/1200 per edge
in the simultaneous rank test.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

theorem FitsTurns.budget [Nonempty V] (h : FitsTurns g X g) (hg : Quartic g) :
    PairBudget g (fun _ => 199/1200) := by
  obtain ⟨J,_,m,x,ht,hp⟩ := h
  have hm := ht.pos
  refine ⟨J,inferInstance,fun _ => (1200 * (m : ℝ))⁻¹,fun j => color (x j) true,
    fun _ => by positivity,?_,fun j => even_color (ht.even j) hg true,?_⟩
  · rw [sum_const,nsmul_eq_mul,card_univ,ht.size]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  intro D
  have h (j) : pairExcess g D (color (x j) true) = (pairCost g (x j) Dᶜ : ℝ) := by
    have he : (fun e => decide (e ∈ color (x j) true)) = x j := by funext; simp [color]
    simpa only [he,compl_compl] using
      (pairCost_eq (connected_of_four_cuts hg.cuts) (color (x j) true) Dᶜ).symm
  simp_rw [h]
  rw [← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,
    show univ \ D = Dᶜ by ext; simp,inv_mul_le_iff₀ (by positivity)]
  have hh := Nat.cast_le (α := ℝ) |>.mpr (hp Dᶜ)
  push_cast at hh ⊢
  linarith only [hh]

theorem TenPieces.budget (h : TenPieces g) (hd : ∀ v, (star g v).card = 4)
    (hl : ∀ e, (g e).1 ≠ (g e).2) : Quartic g ∧ PairBudget g (fun _ => 199/1200) := by
  letI : Nonempty V := h.inhabited
  have hg : Quartic g := ⟨hd,h.cuts⟩
  obtain ⟨z,hz⟩ := h.bipartite
  obtain ⟨k,hk⟩ := OddRing.exists_proper (g := g) (b := z) (fun e => hz e (hl e)) hd
  exact ⟨hg,(h.fits (X := firstPair k) hg (fun v => two_at_star hk v 0 true)).budget hg⟩

#print axioms TenPieces.budget


end
end RailBridge.FactorSwap
