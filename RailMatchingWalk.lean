import RailSlots
import LineCore

/-!
# Lifting a split cover to paths of arbitrary lengths

Odd cap incidence selects a single path. Even incidence selects a double path.
Each selected path has positive multiplicity, so the core supplies connectivity.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture LineCore

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {R : Equiv.Perm (I × Bool)}

/-- One traversal at odd ports and two at even ports give even degrees at the tips. -/
theorem traversal_even (hR : ∀ p, p.1 ≠ (R p).1) {b : I × Bool → ℕ}
    (he : ∀ i, Even (∑ p ∈ incident R i, b p)) (p : I × Bool) :
    Even ((if Odd (∑ e ∈ side R (p.1,false), b e) then 1 else 2) + b p + b (R.symm p)) := by
  obtain ⟨i,u⟩ := p
  have h := he i
  obtain ⟨_, _, hdis, hu, _⟩ := LineCore.split hR i
  rw [← hu, sum_union hdis, Nat.even_iff] at h
  rw [add_assoc, ← side_sum_symm hR, Nat.even_iff]
  cases u <;> simp only [Nat.odd_iff] <;> split <;> omega

/-- A path can have zero steps. Its two visits then use the same city. -/
theorem walk_budget_of_split {V : Type} [Fintype V] [DecidableEq V]
    {L : I → List V} {x : V → V → ℝ} {r : V}
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (hc : SplitCover R k) : WalkBudget x k := by
  obtain ⟨b, he, ho, hconn, _, hb⟩ := hc
  let z := fun j i => ∑ e ∈ side R (i, false), b j e
  let a := fun j i => if Odd (z j i) then 1 else (2 : ℕ)
  have hpos (j i) : 0 < a j i := by unfold a; split <;> decide
  refine PortBudget.expand ⟨a, b, ?_, hb, ?_, ?_⟩ hcover hL hx hv
  · intro i
    refine ⟨0, by simp, ?_⟩
    have hn (j) : a j i ≠ 0 := (hpos j i).ne'
    simp only [hn, if_false, mul_zero, add_zero]
    have ha (j) : a j i + (if Odd (z j i) then 1 else 0) = 2 := by
      unfold a
      split <;> decide
    have h := sum_congr (s₁ := univ) rfl (fun j _ => ha j)
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    have low : 2 * k ≤ (univ.filter fun j => Odd (z j i)).card := ho i
    omega
  · exact fun j => traversal_even hR (he j)
  · intro j g hr hg p q
    have h (t : I × Bool) : g t = g (t.1, false) := by
      rcases t with ⟨i,u⟩
      cases u
      · rfl
      exact (hr i (hpos j i)).symm
    rw [h p, h q]
    apply hconn j (fun i => g (i, false))
    intro t ht
    exact (h t).symm.trans ((hg t (mem_filter.mp ht).2).trans (h (R t)))

variable {n : ℕ} {r : City I n} {x : City I n → City I n → ℝ}

theorem walk_budget_iff (hn : 2 ≤ n) (hk : k < n) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hx : SubtourFeasible x) (hv : Value r R x) :
    WalkBudget x k ↔ Cover R k := by
  refine ⟨cover_of_walk_budget hn hk hR htri hx hv, fun hc => ?_⟩
  exact walk_budget_of_split (rails_cover n) (by intro i; rw [rails_length]; omega)
    hR hx hv ((split_cover_iff hR htri h4).mpr hc)

end RailBridge.Subdivision
