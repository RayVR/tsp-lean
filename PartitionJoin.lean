import CoverJoin
import SlotRound
import ShoreRank
import ShoreSigns
import ShoreSlots
import ShoreWeight

/-!
# Separate budgets for connections and parity

The first budget connects `W` and gives degree two on `W ∖ K`.
The second corrects parity on `K` and adds the vertices outside `W`.
-/

namespace RailBridge.Uniform

open Finset TSPRealTours FractionalCuts

/-- The two edge lists can overlap. The cost bound charges each list at its own weight. -/
theorem partition_join {V E J : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype J]
    (W K : Finset V) (hne : W.Nonempty)
    (g : E → V × V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hd : ∀ e, (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (hi : ∀ e, (g e).1 ∈ W \ K → (g e).2 ∉ W \ K)
    (hm : ∀ v ∈ W \ K, (∑ e ∈ border g {v}, x e) = 2)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0)
    (d : J → V × V) (hl : ∀ j, (d j).1 ≠ (d j).2)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hq : ∀ v ∈ Wᶜ, (∑ j ∈ border d {v}, a j) = 4)
    (hz : ∀ j, (d j).1 ∈ Wᶜ → (d j).2 ∈ Wᶜ → a j = 0)
    (hcut : ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U →
      2 ≤ ∑ j ∈ border d U, a j)
    (r : V) (c : V → V → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e, x e * c (g e).1 (g e).2) +
      (∑ j, a j * c (d j).1 (d j).2) / 2 := by
  obtain ⟨ρ, hr, hfit, hspan⟩ := shore_rank g W hne hd x (fun e => (hx e).1) hpart
  obtain ⟨s, hs⟩ := shore_slots g (W \ K) hi
  obtain ⟨F, hF, hf, hw⟩ := slot_round ρ hr s x hx (fun v => by
    rw [hs v, univ_inter]
    exact hm v v.property) hfit (fun e => c (g e).1 (g e).2)
  have hdeg (v) (hv : v ∈ W) (hv' : v ∉ K) : (F ∩ border g {v}).card = 2 := by
    let u : ↥(W \ K) := ⟨v, mem_sdiff.mpr ⟨hv, hv'⟩⟩
    rw [← hs u]
    exact hF u
  obtain ⟨z, zs, zd, zp, zq, zi, zw, zc⟩ := shore_weight d hl Wᶜ a ha hq hz
  let p : ↥F → V × V := fun e => g e
  have hp (e : ↥F) : (p e).1 ∉ Wᶜ ∧ (p e).2 ∉ Wᶜ := by simpa [p] using hd e
  have hc (f : V → Bool) (hf' : ∀ e, f (p e).1 = f (p e).2) :
      ∀ i ∉ Wᶜ, ∀ j ∉ Wᶜ, f i = f j := by
    simpa using hspan F hf f (fun e he => hf' ⟨e, he⟩)
  have hodd (f : V → Bool) (ho : Odd (univ.filter fun e => f (p e).1 ≠ f (p e).2).card) :
      2 ≤ cutWeight z (univ.filter fun v => f v) := by
    obtain ⟨i, hi', j, hj, hij⟩ := odd_shore g K W F (fun e _ => hd e) hdeg f ho
    rw [zw]
    apply hcut
    · cases h : f i
      · have hj' : f j = true := Bool.eq_true_of_not_eq_false (fun hh => hij (h.trans hh.symm))
        exact ⟨j, mem_inter.mpr ⟨hj, by simp [hj']⟩⟩
      · exact ⟨i, mem_inter.mpr ⟨hi', by simp [h]⟩⟩
    · intro h
      exact hij (((mem_filter.mp (h hi')).2).trans (mem_filter.mp (h hj)).2.symm)
  obtain ⟨l, ht, hle⟩ := cover_join p Wᶜ hp hc z zs zd zp zq zi hodd r c cs cz ct
  rw [zc c cs] at hle
  refine ⟨l, ht, hle.trans (add_le_add ?_ le_rfl)⟩
  exact le_trans (le_of_eq (sum_coe_sort F (fun e => c (g e).1 (g e).2))) hw

#print axioms partition_join

end RailBridge.Uniform
