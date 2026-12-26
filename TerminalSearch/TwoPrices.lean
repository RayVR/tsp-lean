import TerminalSearch.TierTours

/-!
# Two prices with arbitrarily many cities outside the cheapest component
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


open TSPRealTours FractionalCuts

variable [Nontrivial V] {x : V → V → ℝ}

/-- The edges at the lower price must connect only their own endpoints.
There is no restriction on the number of other vertices. -/
theorem half_two_prices (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (S : Finset V) (hS : S.Nonempty) (K : V → V → Prop) (hs : ∀ i j, K i j ↔ K j i)
    (hj : ∀ f : V → Bool, (∀ i j, i ∈ S → j ∈ S → 0 < x i j → K i j → f i = f j) →
      ∀ i ∈ S, ∀ j ∈ S, f i = f j) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (3*q) → List V, (∀ i, IsTour o (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ b B : ℝ, 0 ≤ b → 2*b ≤ B →
      (∀ i j, 0 < x i j → i ∈ S → j ∈ S → K i j → c i j = b) →
      (∀ i j, 0 < x i j → i ∈ S → j ∈ S → ¬ K i j → 2*b ≤ c i j) →
      (∀ i j, 0 < x i j → i ∉ S ∨ j ∉ S → c i j = B) →
      (∑ i, pathCost c o (L i) o) ≤ (q : ℝ) * (4 * objective c x - 2*b) := by
  classical
  obtain ⟨r,hr⟩ := hS
  let l (i : V) : ℝ := if i ∈ S then 0 else 1
  let T (i j : V) := K i j ∨ i ∉ S ∨ j ∉ S
  have ht (i j : V) : T i j ↔ T j i := by
    unfold T
    exact or_congr (hs i j) or_comm
  have hmin (v : V) : l r ≤ l v := by simp [l,hr]; split <;> norm_num
  have hconn : lowerConnected x T l := by
    intro v f hf a b ha hb
    by_cases hv : v ∈ S
    · have h0 (i) : l i ≤ l v ↔ i ∈ S := by by_cases hi : i ∈ S <;> simp [l,hi,hv]
      exact hj f (fun i j hi hj hx hK => hf i j ((h0 i).mpr hi) ((h0 j).mpr hj) hx (.inl hK))
        a ((h0 a).mp ha) b ((h0 b).mp hb)
    have h1 (i) : l i ≤ l v := by by_cases hi : i ∈ S <;> simp [l,hi,hv]
    have hflat := hj f fun i j _ _ hx hK => hf i j (h1 i) (h1 j) hx (.inl hK)
    obtain ⟨E,_,g,hg,hl,rfl⟩ := half_quartic hx hh
    refine connected_of_four_cuts hg.cuts f (fun e _ => ?_) a b
    by_cases hi : (g e).1 ∈ S
    · by_cases hj : (g e).2 ∈ S
      · exact hflat _ hi _ hj
      exact hf _ _ (h1 _) (h1 _) (positive_copy (k := 4) hl e) (.inr (.inr hj))
    exact hf _ _ (h1 _) (h1 _) (positive_copy (k := 4) hl e) (.inr (.inl hi))
  obtain ⟨q,hq,L,hL,h⟩ := half_tier_tours hx hh T ht hmin hconn o
  refine ⟨q,hq,L,hL,?_⟩
  intro c cs cz ct b B hb hB hk hn ho
  let p (i : V) := if i ∈ S then b else B
  have hm (i j) : l i ≤ l j → p i ≤ p j := by
    unfold l p
    split_ifs <;> intro <;> linarith
  have hp (i) : 0 ≤ p i := by unfold p; split <;> linarith
  have hd (i j) : l i < l j → 2 * p i ≤ p j := by
    unfold l p
    split_ifs <;> intro <;> linarith
  rw [show b = p r by simp [p,hr]]
  refine h c cs cz ct p hm hp hd ?_ ?_
  · intro i j hx hT
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hK : K i j := by simpa [T,hi,hj] using hT
        simp [p,hi,hj,hk i j hx hi hj hK]
      simp [p,hi,hj,ho i j hx (.inr hj),max_eq_right (show b ≤ B by linarith)]
    rw [ho i j hx (.inl hi),show p i = B from if_neg hi,max_eq_left]
    unfold p
    split <;> linarith
  intro i j hx hT
  have hS' : ¬K i j ∧ i ∈ S ∧ j ∈ S := by simpa [T] using hT
  rw [show p i = b from if_pos hS'.2.1,show p j = b from if_pos hS'.2.2,← two_mul]
  exact hn i j hx hS'.2.1 hS'.2.2 hS'.1

#print axioms half_two_prices

end
end RailBridge.Paired
