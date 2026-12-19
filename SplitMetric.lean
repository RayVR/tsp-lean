import SplitLimit
import MetricWalkBudget
import ListPortBudget
import SplitExpansion

/-!
# One split cover for all path lengths

A metric bound on arbitrarily long paths of equal length suffices.
The cover then gives a single multiplicity for all choices of positive lengths.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours

variable {I : Type} {R : Equiv.Perm (I × Bool)}

theorem PortBudget.shorten {L M : I → ℕ} {k : ℕ}
    (h : PortBudget L R k) (hle : ∀ i, M i ≤ L i) : PortBudget M R k := by
  obtain ⟨a,b,ha,hb,he,hc⟩ := h
  refine ⟨a,b,?_,hb,he,hc⟩
  intro i
  obtain ⟨t,ht,hf⟩ := ha i
  exact ⟨t,(Nat.mul_le_mul_right t (hle i)).trans ht,hf⟩

variable [Fintype I] [DecidableEq I]

theorem uniform_rail_half {n : ℕ} (hn : 2 ≤ n) {r : City I n}
    {x : City I n → City I n → ℝ} (hx : SubtourFeasible x) (hv : Value r R x)
    (u v : City I n) : ∃ m : ℕ, (2 : ℝ) * x u v = m := by
  rcases rail_entries (rail_card r hn) hx hv u v with h | h | ⟨h, _⟩
  · exact ⟨0, by norm_num [h]⟩
  · exact ⟨2, by norm_num [h]⟩
  · exact ⟨1, by norm_num [h]⟩

/-- For a fixed rotation, arbitrarily large common lengths suffice.
The metric test may use a different tour for each cost and length. -/
theorem split_cover_iff_metrics
    (hR : ∀ p, p.1 ≠ (R p).1)
    [Nonempty I] (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) :
    (∃ k, 0 < k ∧ LineCore.SplitCover R k) ↔
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∃ (r : City I n) (x : City I n → City I n → ℝ),
        SubtourFeasible x ∧ Value r R x ∧
        ∀ c : City I n → City I n → ℝ,
          (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
          ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  constructor
  · rintro ⟨k,hk,hc⟩ N
    let r : City I (N + 2) := (Classical.arbitrary I, 0)
    obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) r R hR h4
    refine ⟨N + 2,by omega,by omega,r,x,hx,hv,?_⟩
    intro c hs hz _ ht
    have hw := walk_budget_of_split (rails_cover (N + 2))
      (fun i => by rw [rails_length]; omega) hR hx hv hc
    exact hw.metric (rail_card r (by omega)) r hk c hs hz ht
  intro hm
  apply split_cover_of_all_lengths hR
  intro N _
  obtain ⟨n,hle,hn,r,x,hx,hv,ht⟩ := hm N
  have hd : ∀ u v, ∃ m : ℕ, ((2 : ℕ) : ℝ) * x u v = m := by
    simpa using uniform_rail_half hn hx hv
  obtain ⟨q,hq,hw⟩ := walk_budget_of_metric r hx (d := 2) (by decide) hd ht
  have hp := (walk_budget_iff_list_ports r (rails n) (rails_nodup n)
    (fun _ _ => rails_disjoint n) (rails_cover n)
    (fun i => by rw [rails_length]; omega) hR hx hv).mp hw
  exact ⟨2 * q,by omega,hp.shorten (fun i => by rw [rails_length]; omega)⟩

#print axioms split_cover_iff_metrics

end RailBridge.Subdivision
