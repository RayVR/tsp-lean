import RelabelPoint
import TourArcs
import TourHull
import SwitchShore
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.Convex.Combination

/-!
# Symmetry on one shore

The mean of all permutations of one shore preserves the tour hull.
The degree equations give the resulting symmetric point.
-/

namespace FractionalCuts
open Finset TSPRealTours TourHull SelectedCutTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem subtourFeasible_convex :
    Convex ℝ {x : V → V → ℝ | SubtourFeasible x} := by
  intro x hx y hy a b ha hb hab
  have hcut (A : Finset V) :
      cutWeight (a • x + b • y) A =
        a * cutWeight x A + b * cutWeight y A := by
    simp [cutWeight, crossWeight, Finset.mul_sum, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.symm u v, hy.symm u v]
  · intro v
    simp [hx.diag_zero, hy.diag_zero]
  · intro u v
    exact add_nonneg (mul_nonneg ha (hx.nonneg u v)) (mul_nonneg hb (hy.nonneg u v))
  · intro v
    unfold degree
    rw [hcut]
    have hdx := hx.degree_two v
    have hdy := hy.degree_two v
    unfold degree at hdx hdy
    rw [hdx, hdy]
    linarith
  · intro A hA hp
    rw [hcut]
    have hxA := hx.subtour A hA hp
    have hyA := hy.subtour A hA hp
    nlinarith

theorem hull_feasible {r : V} {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ (TourHull.points r)) : SubtourFeasible x := by
  exact convexHull_min (fun _ h => h.1) subtourFeasible_convex hx

theorem points_reanchor {r s : V} {x : V → V → ℝ} (hx : x ∈ TourHull.points r) :
    x ∈ TourHull.points s := by
  obtain ⟨hf,hz,l,ht,hc⟩ := hx
  obtain ⟨m,hm,he⟩ := reanchor s r ht
  exact ⟨hf,hz,m,hm,fun c hs => (hc c hs).trans (he c).symm⟩

private theorem points_relabel (e : Equiv.Perm V) {r : V} {x : V → V → ℝ}
    (hx : x ∈ TourHull.points r) :
    (fun a b => x (e a) (e b)) ∈ TourHull.points r := by
  have hfeas := HalfCuts.subtourFeasible_relabel e hx.1
  refine points_reanchor (r := e.symm r) ⟨hfeas, ?_, ?_⟩
  · intro a b
    exact hx.2.1 (e a) (e b)
  obtain ⟨l, ht, hcost⟩ := hx.2.2
  refine ⟨l.map e.symm,isTour_map_equiv e ht,?_⟩
  intro c hc
  let d := fun u v => c (e.symm u) (e.symm v)
  have hd : ∀ u v, d u v = d v u := fun u v => hc _ _
  calc
    objective c (fun a b => x (e a) (e b)) = objective d x :=
      by simpa [d] using HalfCuts.objective_relabel e d x
    _ = pathCost d r l r := hcost d hd
    _ = pathCost c (e.symm r) (l.map e.symm) (e.symm r) :=
      (DirectedProjection.pathCost_map e.symm c r l r).symm

private theorem hull_relabel (e : Equiv.Perm V) {r : V} {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ (TourHull.points r)) :
    (fun a b => x (e a) (e b)) ∈ convexHull ℝ (TourHull.points r) := by
  let f : (V → V → ℝ) →ₗ[ℝ] (V → V → ℝ) :=
    { toFun := fun z a b => z (e a) (e b)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hsub : points r ⊆ f ⁻¹' convexHull ℝ (points r) :=
    fun _ h => subset_convexHull ℝ (points r) (points_relabel e h)
  exact convexHull_min hsub ((convex_convexHull ℝ (points r)).linear_preimage f) hx

private def shorePerm (S : Finset V) (σ : Equiv.Perm {v // v ∈ S}) :
    Equiv.Perm V :=
  σ.extendDomain (Equiv.refl {v // v ∈ S})

omit [Fintype V] in
private theorem shorePerm_apply_mem (S : Finset V) (σ : Equiv.Perm {v // v ∈ S})
    {a : V} (ha : a ∈ S) :
    shorePerm S σ a = σ ⟨a, ha⟩ := by
  exact Equiv.Perm.extendDomain_apply_subtype σ (Equiv.refl _) ha

omit [Fintype V] in
private theorem shorePerm_apply_not_mem (S : Finset V)
    (σ : Equiv.Perm {v // v ∈ S}) {a : V} (ha : a ∉ S) :
    shorePerm S σ a = a := by
  exact Equiv.Perm.extendDomain_apply_not_subtype σ (Equiv.refl _) ha

omit [Fintype V] in
private theorem shorePerm_mul (S : Finset V)
    (σ τ : Equiv.Perm {v // v ∈ S}) :
    shorePerm S (σ * τ) = shorePerm S σ * shorePerm S τ := by
  exact (Equiv.Perm.extendDomain_trans (Equiv.refl _) τ σ).symm

private def shoreAverage (S : Finset V) (x : V → V → ℝ) : V → V → ℝ :=
  (Fintype.card (Equiv.Perm {v // v ∈ S}) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm {v // v ∈ S},
      fun a b => x (shorePerm S σ a) (shorePerm S σ b)

private theorem shoreAverage_mem_hull (r : V) (S : Finset V)
    {x : V → V → ℝ} (hx : x ∈ convexHull ℝ (TourHull.points r)) :
    shoreAverage S x ∈ convexHull ℝ (TourHull.points r) := by
  let w : Equiv.Perm {v // v ∈ S} → ℝ :=
    fun _ => (Fintype.card (Equiv.Perm {v // v ∈ S}) : ℝ)⁻¹
  have hcard : (Fintype.card (Equiv.Perm {v // v ∈ S}) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ σ, w σ = 1 := by
    simp [w, hcard]
  have hmem :
      (∑ σ, w σ •
        (fun a b => x (shorePerm S σ a) (shorePerm S σ b))) ∈
        convexHull ℝ (TourHull.points r) := by
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) hsum ?_
    intro σ hσ
    exact hull_relabel (shorePerm S σ) hx
  unfold shoreAverage
  rw [Finset.smul_sum]
  exact hmem

omit [Fintype V] in
private theorem shoreAverage_symmetric (S : Finset V) (x : V → V → ℝ)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (c : V)
    (hca : c ≠ a) (hcb : c ≠ b) :
    shoreAverage S x a c = shoreAverage S x b c := by
  let τ : Equiv.Perm {v // v ∈ S} := Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩
  have hτa : shorePerm S τ a = b := by
    rw [shorePerm_apply_mem S τ ha]
    simp [τ]
  have hτc : shorePerm S τ c = c := by
    by_cases hc : c ∈ S
    · rw [shorePerm_apply_mem S τ hc]
      have hca' : (⟨c, hc⟩ : {v // v ∈ S}) ≠ ⟨a, ha⟩ :=
        fun h => hca (congrArg Subtype.val h)
      have hcb' : (⟨c, hc⟩ : {v // v ∈ S}) ≠ ⟨b, hb⟩ :=
        fun h => hcb (congrArg Subtype.val h)
      simp [τ, Equiv.swap_apply_def, hca', hcb']
    · exact shorePerm_apply_not_mem S τ hc
  unfold shoreAverage
  simp only [Pi.smul_apply, Finset.sum_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => x (shorePerm S σ a) (shorePerm S σ c))]
  apply sum_congr rfl
  intro σ hσ
  change x (shorePerm S (σ * τ) a) (shorePerm S (σ * τ) c) = _
  rw [shorePerm_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτa, hτc]

theorem boundary_column_eq (S : Finset V) {z y : V → V → ℝ}
    (hz : SubtourFeasible z) (hy : SubtourFeasible y)
    (he : ∀ a ∉ S, ∀ b ∉ S, z a b = y a b) {b : V} (hb : b ∉ S) :
    ∑ i ∈ S, z i b = ∑ i ∈ S, y i b := by
  have eq (w : V → V → ℝ) (hw : SubtourFeasible w) :
      (∑ i ∈ S, w i b) + ∑ i ∈ Sᶜ, w i b = 2 := by
    rw [sum_add_sum_compl]
    exact (sum_congr rfl (fun i _ => hw.symm i b)).trans (hw.row_sum b)
  have hcomp : (∑ i ∈ Sᶜ, z i b) = ∑ i ∈ Sᶜ, y i b :=
    sum_congr rfl fun _ hi => he _ (mem_compl.mp hi) b hb
  exact add_right_cancel ((eq z hz).trans ((eq y hy).symm.trans (by rw [hcomp])))

private theorem feasible_eq_of_shore_symmetric (S : Finset V)
    {z y : V → V → ℝ} (hz : SubtourFeasible z) (hy : SubtourFeasible y)
    (he : ∀ a ∉ S, ∀ b ∉ S, z a b = y a b)
    (hsz : ∀ a ∈ S, ∀ b ∈ S, ∀ c, c ≠ a → c ≠ b → z a c = z b c)
    (hsy : ∀ a ∈ S, ∀ b ∈ S, ∀ c, c ≠ a → c ≠ b → y a c = y b c) :
    z = y := by
  have bal (x : V → V → ℝ)
      (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c, c ≠ a → c ≠ b → x a c = x b c) :
      OnShoreBalanced S x := by
    intro a ha b hb c _ d _ _ hac had hbc hbd _
    rw [hs a ha b hb c (Ne.symm hac) (Ne.symm hbc),
      hs a ha b hb d (Ne.symm had) (Ne.symm hbd), add_comm]
  refine eq_of_balanced_shore S hz hy ?_ (bal z hsz) (bal y hsy)
  intro a ha b
  by_cases hb : b ∈ S
  · have h := boundary_column_eq S hz hy he ha
    have hn {i : V} (hi : i ∈ S) : a ≠ i := fun e => ha (e ▸ hi)
    rw [sum_congr rfl (fun i hi => hsz i hi b hb a (hn hi) (hn hb)),
      sum_congr rfl (fun i hi => hsy i hi b hb a (hn hi) (hn hb)),sum_const,
      sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
    have hp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
    rw [hz.symm,hy.symm]
    exact mul_left_cancel₀ hp.ne' h
  exact he a ha b hb

omit [Fintype V] in
private theorem shoreAverage_outside (S : Finset V) (x : V → V → ℝ)
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    shoreAverage S x a b = x a b := by
  have hcard : (Fintype.card (Equiv.Perm {v // v ∈ S}) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold shoreAverage
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [shorePerm_apply_not_mem S _ ha, shorePerm_apply_not_mem S _ hb]
  simp [hcard]

/-- A permutation average preserves all edges in the complement of the shore. -/
theorem symmetric_shore_average (r : V) (S : Finset V) {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ (TourHull.points r)) :
    ∃ z ∈ convexHull ℝ (TourHull.points r),
      (∀ a ∉ S, ∀ b ∉ S, z a b = x a b) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c, c ≠ a → c ≠ b → z a c = z b c) :=
  ⟨shoreAverage S x,shoreAverage_mem_hull r S hx,
    fun _ ha _ hb => shoreAverage_outside S x ha hb,
    fun _ ha _ hb c hca hcb => shoreAverage_symmetric S x ha hb c hca hcb⟩

theorem hull_of_symmetric_shore (r : V) (S : Finset V) {x y : V → V → ℝ}
    (hx : x ∈ convexHull ℝ (TourHull.points r)) (hy : SubtourFeasible y)
    (he : ∀ a ∉ S, ∀ b ∉ S, x a b = y a b)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c, c ≠ a → c ≠ b → y a c = y b c) :
    y ∈ convexHull ℝ (TourHull.points r) := by
  obtain ⟨z,hz,hze,hzs⟩ := symmetric_shore_average r S hx
  have hzy := feasible_eq_of_shore_symmetric S (hull_feasible hz) hy
    (fun a ha b hb => (hze a ha b hb).trans (he a ha b hb)) hzs hs
  rwa [hzy] at hz

#print axioms points_reanchor
#print axioms hull_of_symmetric_shore

end
end FractionalCuts
