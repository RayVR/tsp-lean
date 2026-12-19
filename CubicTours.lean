import CubicDarts
import CubicCuts
import CubicMatching
import SixTours
import RailOdd
import LineCore
import RailWalkBudget

/-!
# The tour count for an expansion of a simple bridgeless cubic graph

Each edge gives one rail. The three darts from each vertex give a cap triangle.
The point is the same for the equal-weight and arbitrary-weight conditions.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
def PerfectCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : Fin (3 * k) → G.Subgraph, (∀ j, (M j).IsPerfectMatching) ∧
    ∀ e : ↥G.edgeSet, (univ.filter fun j => e.val ∈ (M j).edgeSet).card = k

theorem cubic_tours (hg : G.IsRegularOfDegree 3) (hc : G.Connected)
    (hb : ∀ e, ¬ G.IsBridge e) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart) (R : Equiv.Perm (↥G.edgeSet × Bool)),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p, p.1 ≠ (R p).1) ∧ (∀ p, R (R (R p)) = p) ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      (∀ g : ↥G.edgeSet → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : ↥G.edgeSet × Bool => g p.1 ≠ g (R p).1).card) ∧
      (∀ k, LineCore.SplitCover R k ↔ PerfectCover G k) ∧
      ∀ n : ℕ, 2 ≤ n → ∃ (r : City ↥G.edgeSet n) (x : City ↥G.edgeSet n → City ↥G.edgeSet n → ℝ),
        x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
        (∀ a b, x a b = 0 ∨ x a b = 1 / 2 ∨ x a b = 1) ∧ Value r R x ∧
        (∀ k : ℕ, k < n → WalkBudget x k → PerfectCover G k) ∧
        (∀ k : ℕ, 0 < k → (8 * Fintype.card ↥G.edgeSet + 2) * k + 3 ≤ n →
          (EqualTours r x k ↔ PerfectCover G k)) ∧
        (64 * Fintype.card ↥G.edgeSet + 18 ≤ n →
          (Supported r x 5 ↔ PerfectCover G 1) ∧
          (Supported r x 6 ↔ PerfectCover G 2)) := by
  obtain ⟨d, R, he, ht, hR, htri, hs, hsame⟩ := exists_cubic_darts hg
  have h4 := cubic_four hc hb d R he ht htri hsame
  have hm (k : ℕ) : Cover R k ↔ PerfectCover G k :=
    cubic_matching hg d R he ht hR htri hsame k
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hg v]; decide)
  let i : ↥G.edgeSet := ⟨s(v,u), hu⟩
  haveI : Nonempty ↥G.edgeSet := ⟨i⟩
  refine ⟨d, R, he, ht, hR, htri, hsame, h4, ?_, ?_⟩
  · exact fun k => (LineCore.split_cover_iff hR htri h4).trans (hm k)
  intro n hn
  let r : City ↥G.edgeSet n := (i, 0)
  obtain ⟨x, hx, hv⟩ := uniform_rail_point (by omega) r R hR h4
  have ho (p) : ∃ m : ℕ, Odd m ∧ (R ^ m) p = p := by
    exact ⟨3, by decide, htri p⟩
  obtain ⟨hext, hhalf⟩ := rail_extreme (by omega) (rail_card r hn) ho hx hv
  exact ⟨r, x, hext, hhalf, hv,
    fun k hk hw => (hm k).mp (cover_of_walk_budget hn hk hR htri hx hv hw),
    fun k hk hl => (equal_tours_iff hR h4 htri hs hv hk hl).trans (hm k),
    fun hl => ⟨(five_tours_iff hR h4 htri hs hv hl).trans (hm 1),
      (six_tours_iff hR h4 htri hs hv hl).trans (hm 2)⟩⟩

#print axioms cubic_tours

end
end RailBridge.Subdivision
