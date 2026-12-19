import TriangleLists
import TriangleCuts
import CapSupport

/-!
# Strict bounds for triangle expansions

A fixed matching cover suffices for all path lengths.
For a cubic graph with edge connectivity three, the largest length alone
controls the saving. The number of triangles can be arbitrary.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {R : Equiv.Perm (I × Bool)} {K : I → List V} {r : V}
  {x : V → V → ℝ} {k N : ℕ}

/-- The two bounds on the number of copies use the same matching cover. -/
theorem Cover.strict_walks (h : Cover R k)
    (hcover : ∀ v, ∃ i, v ∈ K i) (hL : ∀ i, 2 ≤ (K i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (K i)) + portSum r K R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hN : 0 < N)
    (hc : (∑ i, ((K i).length - 1)) ≤ N ∨
      ((∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
        (∀ p, f p = f (R p)) →
        3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) ∧
        ∃ M : ℕ, N = 2 * (M + 2) ∧ ∀ i, (K i).length - 1 ≤ M)) :
    WalkPacking x (3 * k * N) (2 * ((2 * k * N - k * 1 : ℕ) : ℝ)) := by
  letI : Nonempty I := ⟨(hcover r).choose⟩
  obtain ⟨D,hD,hcount⟩ := h
  apply strict_packing_of_cover hcover hL hx hv hR htri D hD hcount hN
  intro j
  rcases hc with hsum | ⟨hthree,M,rfl,hM⟩
  · apply serial_schedule _ hR h4
    exact ((hD j).event_bound (fun i => Nat.le_sub_one_of_lt (hL i))).trans hsum
  apply parallel_schedule _ (matched_cut_four hthree D hD hcount j)
  exact fun i => Nat.add_le_add_right (hM i) _

/-- A single matching cover gives a strict factor for all positive lengths.
The construction also gives a strict bound for each larger walk count. -/
theorem strict_triangles (R : Equiv.Perm (I × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ k, 0 < k ∧ Cover R k ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (r : X) (K : I → List X),
    (∀ i, (K i).Nodup) → (∀ i j, i ≠ j → (K i).Disjoint (K j)) →
    (∀ v, ∃ i, v ∈ K i) → (∀ i, 2 ≤ (K i).length) → 3 ≤ Fintype.card X →
    ∃ x : X → X → ℝ,
      (∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
        objective c x = (∑ i, line c (K i)) + portSum r K R c / 2) ∧
      x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
      ∀ N : ℕ, 0 < N →
        ((∑ i, ((K i).length - 1)) ≤ N ∨
          ((∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
            (∀ p, f p = f (R p)) →
            3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) ∧
            ∃ M : ℕ, N = 2 * (M + 2) ∧ ∀ i, (K i).length - 1 ≤ M)) →
        WalkPacking x (3 * k * N) (4 * (k : ℝ) * N - 2 * k) ∧
        (∀ m, 3 * k * N ≤ m → WalkPacking x m ((4 * m - 2) / 3)) ∧
        ∃ l : Fin (3 * k * N) → List X, (∀ j, IsTour r (l j)) ∧
          ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
            (∀ u v z, c u z ≤ c u v + c v z) →
            (∑ j, pathCost c r (l j) r) / (3 * k * N) ≤
              (4 / 3 - 2 / (3 * N)) * objective c x := by
  have h4 := (triangle_cut_iff R hR htri).mp h2
  obtain ⟨k,hk,hD⟩ := exists_matching_cover R hR h4 htri
  refine ⟨k,hk,hD,?_⟩
  intro X _ _ r K hall hd hcover hL hn
  letI : Nonempty I := ⟨(hcover r).choose⟩
  obtain ⟨x,hx,hv⟩ := exists_factor_point r K hall hd hcover hL R hR h4
  have hodd (p) : ∃ m, Odd m ∧ (R ^ m) p = p :=
    ⟨3,by decide,by simpa [pow_succ,Equiv.Perm.mul_apply] using htri p⟩
  obtain ⟨hext,hhalf⟩ := cap_extreme r K R hn (port_injective r K hall hd hL) hodd hx hv
  refine ⟨x,hv,hext,hhalf,?_⟩
  intro N hN hc
  have hw := hD.strict_walks hcover hL hx hv hR h4 htri hN hc
  have hp : WalkPacking x (3 * k * N) (4 * (k : ℝ) * N - 2 * k) := by
    have hle : k * 1 ≤ 2 * k * N := by nlinarith
    rw [Nat.cast_sub hle] at hw
    convert hw using 1
    push_cast
    ring
  refine ⟨hp,?_,?_⟩
  · have hb := hD.walks hcover hL hx hv hR h4 htri
    apply hb.discount hx hhalf hk
    convert hp using 1
    push_cast
    ring
  simpa using scheduled_tours hn r hk hN (by omega : 1 ≤ N) hw

#print axioms Cover.strict_walks
#print axioms strict_triangles

end RailBridge.Subdivision
