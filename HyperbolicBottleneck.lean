import BottleneckSlack
import LocalHyperbolic

namespace HyperbolicGauge
open TSPRealTours SelectedCutTours PerturbedSingleLinkage UltrametricOutsideCut

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Single linkage gives a tree approximation of a rooted four-point table. -/
theorem bottleneck_tree (d : V → V → ℝ) (r : V) (M δ : ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hM : ∀ i, d i r ≤ M) (hδ : 0 ≤ δ)
    (hh : ∀ i j k, d i k + d j r ≤ max (d i j + d k r) (d j k + d i r) + 2 * δ) :
    let U := bottleneck (gauge d r M)
    let E := (Nat.clog 2 (Fintype.card V - 1) : ℝ) * (2 * δ)
    (∀ i j, 0 ≤ U i j) ∧ (∀ i, U i i = 0) ∧ (∀ i j, U i j = U j i) ∧
      StrongTriangle U ∧
      (∀ i j, U i j ≤ gauge d r M i j ∧ gauge d r M i j ≤ U i j + E) ∧
      ∀ i j, i ≠ j →
        d i r + d j r - 2 * lcaDepth U M i j ≤ d i j ∧
        d i j ≤ d i r + d j r - 2 * lcaDepth U M i j + E := by
  intro U E
  obtain ⟨hn',hs',hd',hh'⟩ := gauge_properties d r M δ hn hs hM hδ hh
  have h := BottleneckSlack.bottleneck_slack (gauge d r M) (2 * δ) hs' hd' hn'
    (by positivity) hh'
  exact ⟨bottleneck_nonneg hn', bottleneck_diag hn', bottleneck_symm hs',
    bottleneck_strong_triangle hn', h, fun _ _ hij =>
      offDiag_tree_gauge_interval d U r M E h hij⟩

/-- The smaller of two error bounds suffices for each cut of the inferred tree. -/
theorem bottleneck_all_cuts (d : V → V → ℝ) (r : V) (M δ : ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hM : ∀ i, d i r ≤ M) (hδ : 0 ≤ δ)
    (hh : ∀ i j k, d i k + d j r ≤ max (d i j + d k r) (d j k + d i r) + 2 * δ)
    (a : V) (l : List V) (ht : IsTour a l)
    (ho : ∀ l', IsTour a l' → pathCost d a l a ≤ pathCost d a l' a) :
    let U := bottleneck (gauge d r M)
    let E := (Nat.clog 2 (Fintype.card V - 1) : ℝ) * (2 * δ)
    ∀ (s : V → Bool) h H, (∃ v, s v = false) → (∃ v, s v = true) →
      h + min (2 * E) (E + 4 * δ) < H →
      (∀ i j, s i = true → s j = true → U i j ≤ h) →
      (∀ i j, s i = false → s j = true → H ≤ U i j) → crossing s a l a = 2 := by
  intro U E s h H hf ht' hgap hin hout
  obtain ⟨_,_,hs',htri,happrox,_⟩ := bottleneck_tree d r M δ hn hs hM hδ hh
  rcases le_total (2 * E) (E + 4 * δ) with he | he
  · rw [min_eq_left he] at hgap
    refine every_optimum_all_cuts d U r M E hs htri hs' happrox (· = s) a l ht ?_ ho s rfl
    rintro _ rfl
    exact ⟨hf,ht',h,H,hgap,hin,hout⟩
  · rw [min_eq_right he, ← add_assoc] at hgap
    refine LocalHyperbolic.hyperbolic_exactly_two d r M δ (h + E) H s hδ hgap hs hh
      ?_ ?_ hf ht' a l ht ho
    · exact fun i j hi hj _ => (happrox i j).2.trans (add_le_add_right (hin i j hi hj) _)
    · exact fun i j hi hj => (hout i j hi hj).trans (happrox i j).1

#print axioms bottleneck_tree
#print axioms bottleneck_all_cuts

end HyperbolicGauge
