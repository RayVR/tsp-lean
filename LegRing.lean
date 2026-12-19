import LegStates
import LegTotals
import CycleStateLaw

/-!
# Metric tour on a ring of tight legs

A subtour point has tight upper cuts on each block in a ring of `n` blocks with `3 ≤ n`.
Each block gives a joint mixture of permutations on `Option (W i)` and endpoints in `W (i + 1)`.
These mixtures match at each block boundary and keep endpoint parity and connection on each block.
The ring law gives a metric tour with cost not more than the leg cost bound plus the bridge cost.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- Give a metric tour from a subtour point on a ring of `n` tight legs with `3 ≤ n`.
The tour cost is not more than `(1 + 1 / n)` times the internal leg cost plus the bridge cost. -/
theorem leg_ring {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (1 + 1 / (n : ℝ)) *
        (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) +
      (∑ i, ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩) := by
  haveI : Nontrivial (Σ i, W i) :=
    ⟨⟨⟨0, ⊤⟩, ⟨0 + 1, ⊤⟩, fun h => PrismBarrier.add_one_ne_self hn 0 (congrArg Sigma.fst h).symm⟩⟩
  obtain ⟨hext, hin1, hout1⟩ := leg_totals hn hx hs ht
  have hex : ∀ i : Fin n,
      ∃ μ : Equiv.Perm (Option (W i)) × W (i + 1) → ℝ,
        (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t = 1) ∧
        (∀ t, 0 < μ t → ∀ u : W i, u ≠ ⊤ → u < (t.1 (some u)).getD ⊤) ∧
        (∀ v, (∑ t, if (t.1 none).getD ⊤ = v then μ t else 0) = incoming x i v) ∧
        (∀ w, (∑ t, if t.2 = w then μ t else 0) = ∑ u : W i, x ⟨i, u⟩ ⟨i + 1, w⟩) ∧
        (∀ c' : W i → W i → ℝ, (∀ u v, c' u v = c' v u) → (∀ u, c' u u = 0) →
          (∑ t, μ t * (∑ u, c' u (legStep t.1 u))) =
            (1 / 2 : ℝ) * ∑ u, ∑ v, c' u v * x ⟨i, u⟩ ⟨i, v⟩) ∧
        (∀ d : W i → W (i + 1) → ℝ,
          (∑ t, μ t * d ((t.1 (some ⊤)).getD ⊤) t.2) =
            ∑ u, ∑ w, x ⟨i, u⟩ ⟨i + 1, w⟩ * d u w) := by
    intro i
    exact leg_states (Y := W (i + 1)) hx (Sigma.mk i) (fun _ _ h => by cases h; rfl) (ht i)
      (incoming x i) (outgoing x i)
      (fun _ => Finset.sum_nonneg fun _ _ => hx.nonneg _ _)
      (fun _ => Finset.sum_nonneg fun _ _ => hx.nonneg _ _)
      (hin1 i) (hout1 i) (hext i)
      (fun u w => x ⟨i, u⟩ ⟨i + 1, w⟩)
      (fun _ _ => hx.nonneg _ _)
      (fun _ => rfl)
  choose μ hμ using hex
  let I : Fin n → Type := fun i => Equiv.Perm (Option (W i)) × W (i + 1)
  let L : ∀ i, I i → Σ k, W k := fun i t => ⟨i, (t.1 none).getD ⊤⟩
  let R : ∀ i, I i → Σ k, W k := fun i t => ⟨i, (t.1 (some ⊤)).getD ⊤⟩
  let Q : ∀ i, I i → Σ k, W k := fun i t => ⟨i + 1, t.2⟩
  let g : ∀ i, I i → W i → (Σ k, W k) × (Σ k, W k) :=
    fun i t u => (⟨i, u⟩, ⟨i, legStep t.1 u⟩)
  have hf : ∀ (i : Fin n) (a : Σ k, W k),
      (∑ s : I i, if Q i s = a then μ i s else 0) =
        ∑ s : I (i + 1), if L (i + 1) s = a then μ (i + 1) s else 0 := by
    intro i a
    by_cases ha : ∃ w : W (i + 1), a = ⟨i + 1, w⟩
    · rcases ha with ⟨w, rfl⟩
      have hQeq : ∀ s : I i, (Q i s = (⟨i + 1, w⟩ : Σ k, W k)) ↔ s.2 = w := by
        intro s
        constructor
        · intro h
          cases h
          rfl
        · intro h
          simp [Q, h]
      have hLeq : ∀ s : I (i + 1),
          (L (i + 1) s = (⟨i + 1, w⟩ : Σ k, W k)) ↔ (s.1 none).getD ⊤ = w := by
        intro s
        constructor
        · intro h
          cases h
          rfl
        · intro h
          simp [L, h]
      simp_rw [hQeq, hLeq]
      rw [(hμ i).2.2.2.2.1 w, (hμ (i + 1)).2.2.2.1 w]
      have hinc_eq : ∀ (k : Fin n) (hk : k = i),
          (∑ u : W i, x ⟨i, u⟩ ⟨i + 1, w⟩) = ∑ u : W k, x ⟨i + 1, w⟩ ⟨k, u⟩ := by
        intro k hk
        cases hk
        exact Finset.sum_congr rfl fun u _ => hx.symm ⟨i, u⟩ ⟨i + 1, w⟩
      exact hinc_eq ((i + 1) - 1) (add_sub_cancel_right i 1)
    · have hQne : ∀ s : I i, Q i s ≠ a := fun s hs => ha ⟨s.2, hs.symm⟩
      have hLne : ∀ s : I (i + 1), L (i + 1) s ≠ a :=
        fun s hs => ha ⟨(s.1 none).getD ⊤, hs.symm⟩
      simp [hQne, hLne]
  obtain ⟨l, htour, hcost⟩ :=
    RailBridge.ring_law (I := I) (E := W) r Sigma.fst μ L R Q g
      (fun i => (hμ i).1)
      (fun i => (hμ i).2.1)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun i s _ f => leg_parity s.1 (fun u => f ⟨i, u⟩))
      (fun i s hs f hfe v hv => by
        rcases v with ⟨j, w⟩
        dsimp at hv
        cases hv
        exact leg_connected s.1 ((hμ i).2.2.1 s hs) (fun u => f ⟨i, u⟩) hfe ((s.1 none).getD ⊤) w)
      hf hc h0 htri
  have hint : ∀ i : Fin n,
      (∑ s : I i, μ i s * (∑ e : W i, c (g i s e).1 (g i s e).2)) =
        (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ := by
    intro i
    exact (hμ i).2.2.2.2.2.1 (fun u v => c ⟨i, u⟩ ⟨i, v⟩)
      (fun u v => hc ⟨i, u⟩ ⟨i, v⟩) (fun u => h0 ⟨i, u⟩)
  have hbridge : ∀ i : Fin n,
      (∑ s : I i, μ i s * c (R i s) (Q i s)) =
        ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩ := by
    intro i
    exact (hμ i).2.2.2.2.2.2 (fun u w => c ⟨i, u⟩ ⟨i + 1, w⟩)
  simp_rw [hint, hbridge] at hcost
  exact ⟨l, htour, hcost⟩

#print axioms leg_ring

end TightChain
