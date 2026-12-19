import PortPathPrice

/-!
# Port floor and path prices on a tight leg

A subtour point has tight suffix cuts along an injective leg `p : W → V`.
Each vertex `w ≠ ⊥` with external weight more than `0` has one connected parity path from `⊥` to `w`.
The minimum of `d w` on these vertices gives a floor `m` with `0 ≤ m` and a connected floor path.
The vertex `⊥` gets self loops with cost `0`.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- Give port prices `d`, a floor `m`, endpoint paths, and a connected floor path for a tight leg.
Here `W` has two or more vertices and `c` is symmetric with `c u u = 0` and `0 ≤ c u v`.
The vertex `⊥` gets self loops with cost `0`.
Each vertex `w ≠ ⊥` with external weight more than `0` gets a connected parity path from `⊥` to `w`.
Its cost is not more than `d w`, and `m ≤ d w`. -/
theorem port_floor {W V : Type} [Fintype W] [LinearOrder W] [OrderBot W]
    [Nontrivial W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2)
    {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (hnn : ∀ u v, 0 ≤ c u v) :
    exterior x p ⊥ = 1 ∧
    (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 1 ∧
    ∃ (d : W → ℝ) (m : ℝ) (paths : W → W → W × W) (floor : W → W × W),
      0 ≤ m ∧
      d ⊥ = 0 ∧
      (∑ w : W, exterior x p w * d w) ≤
        (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) ∧
      (∀ f : W → Bool, (∀ u : W, f (floor u).1 = f (floor u).2) → ∀ a b : W, f a = f b) ∧
      (∑ u : W, c (p (floor u).1) (p (floor u).2)) ≤ m ∧
      ∀ w : W, 0 < exterior x p w →
        (∀ f : W → ZMod 2, (∑ u : W, (f (paths w u).1 + f (paths w u).2)) = f ⊥ + f w) ∧
        (w ≠ ⊥ → ∀ f : W → Bool,
          (∀ u : W, f (paths w u).1 = f (paths w u).2) → ∀ a b : W, f a = f b) ∧
        (∑ u : W, c (p (paths w u).1) (p (paths w u).2)) ≤ d w ∧
        (w ≠ ⊥ → m ≤ d w) := by
  classical
  letI : OrderTop W :=
    { top := Finset.univ.max' ⟨⊥, Finset.mem_univ ⊥⟩
      le_top := fun a => Finset.le_max' Finset.univ a (Finset.mem_univ a) }
  obtain ⟨hbot, hrest, d, σ, hd_bot, hsum_erase, hpath⟩ :=
    port_path_price hx p hp ht hc h0
  have hext_nonneg (w : W) : 0 ≤ exterior x p w :=
    Finset.sum_nonneg fun _ _ => hx.nonneg _ _
  let S : Finset W := (Finset.univ.erase (⊥ : W)).filter fun w => 0 < exterior x p w
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hnot : ¬ (0 < exterior x p w) := fun hpos => by
        have hmem : w ∈ S := Finset.mem_filter.mpr ⟨hw, hpos⟩
        rw [hemp] at hmem
        exact Finset.not_mem_empty w hmem
      exact le_antisymm (not_lt.mp hnot) (hext_nonneg w)
    linarith
  obtain ⟨w₀, hw₀S, hw₀min⟩ := Finset.exists_min_image S d hSne
  have hw₀_ne : w₀ ≠ ⊥ := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₀S).1).1
  have hw₀_pos : 0 < exterior x p w₀ := (Finset.mem_filter.mp hw₀S).2
  let m : ℝ := d w₀
  let paths : W → W → W × W := fun w u =>
    if w = ⊥ then (u, u) else (u, legStep (σ w) u)
  let floor : W → W × W := paths w₀
  have hfloor_conn :
      ∀ f : W → Bool, (∀ u : W, f (floor u).1 = f (floor u).2) → ∀ a b : W, f a = f b := by
    simpa [floor, paths, hw₀_ne] using (hpath w₀ hw₀_ne hw₀_pos).2.1
  have hfloor_cost : (∑ u : W, c (p (floor u).1) (p (floor u).2)) ≤ m := by
    simpa [floor, paths, hw₀_ne, m] using (hpath w₀ hw₀_ne hw₀_pos).2.2
  have hm_nonneg : 0 ≤ m :=
    le_trans (Finset.sum_nonneg fun u _ => hnn (p (floor u).1) (p (floor u).2)) hfloor_cost
  have hsum_full :
      (∑ w : W, exterior x p w * d w) ≤
        (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => exterior x p w * d w) (Finset.mem_univ (⊥ : W)),
      hd_bot, mul_zero, zero_add]
    exact hsum_erase
  refine ⟨hbot, hrest, d, m, paths, floor, hm_nonneg, hd_bot, hsum_full,
    hfloor_conn, hfloor_cost, ?_⟩
  intro w hpos
  by_cases hw : w = ⊥
  · subst hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      have htwo (a : ZMod 2) : a + a = 0 := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc
          a + a = 2 * a := by ring
          _ = 0 := by rw [h2, zero_mul]
      simp [paths, htwo]
    · intro hne
      exact (hne rfl).elim
    · simp [paths, h0, hd_bot]
    · intro hne
      exact (hne rfl).elim
  · obtain ⟨hpar, hconn, hcost⟩ := hpath w hw hpos
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      simpa [paths, hw] using hpar f
    · intro _
      simpa [paths, hw] using hconn
    · simpa [paths, hw] using hcost
    · intro _
      exact hw₀min w (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, hpos⟩)

/-- Give the same port floor result for a symmetric metric cost `c`. -/
theorem port_floor_metric {W V : Type} [Fintype W] [LinearOrder W] [OrderBot W]
    [Nontrivial W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2)
    {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    exterior x p ⊥ = 1 ∧
    (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 1 ∧
    ∃ (d : W → ℝ) (m : ℝ) (paths : W → W → W × W) (floor : W → W × W),
      0 ≤ m ∧
      d ⊥ = 0 ∧
      (∑ w : W, exterior x p w * d w) ≤
        (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) ∧
      (∀ f : W → Bool, (∀ u : W, f (floor u).1 = f (floor u).2) → ∀ a b : W, f a = f b) ∧
      (∑ u : W, c (p (floor u).1) (p (floor u).2)) ≤ m ∧
      ∀ w : W, 0 < exterior x p w →
        (∀ f : W → ZMod 2, (∑ u : W, (f (paths w u).1 + f (paths w u).2)) = f ⊥ + f w) ∧
        (w ≠ ⊥ → ∀ f : W → Bool,
          (∀ u : W, f (paths w u).1 = f (paths w u).2) → ∀ a b : W, f a = f b) ∧
        (∑ u : W, c (p (paths w u).1) (p (paths w u).2)) ≤ d w ∧
        (w ≠ ⊥ → m ≤ d w) :=
  port_floor hx p hp ht hc h0 fun u v => by linarith [h0 u, hc v u, htri u v u]

#print axioms port_floor
#print axioms port_floor_metric

end TightChain
