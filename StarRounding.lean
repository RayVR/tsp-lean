import PortSplitWeight
import PortHalfRound
import StrictBundles

/-!
# Half-integral matrix with a fixed star

A subtour-feasible matrix `x` has `up` sum `1` at each vertex with an `up` neighbor.
At a fixed vertex `a`, the edges from `a` to a set `S` have total weight `1`.
No vertex in `S` is an `up` neighbor of `a`.
Change `up` at `a` to the condition `v ∈ S`.

Then `exists_port_split` and `half_of_port_split` give a half-integral matrix `y`.
If `a` has an `up` neighbor, the two sets have total weight `2` at `a`.
All other edges at `a` then have weight `0` in each matrix.
Thus `y` keeps the star sum and each required `up` sum.
For a tight pair of blocks with a star between them, this preserves the tight cut of the pair.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- A subtour-feasible matrix `x` gives a half-integral matrix `y` with sum `1` from `a` to `S`.
The matrix `y` keeps symmetry, zero diagonal, row sum `2`, `up` sum `1`, and zero entries of `x`. -/
theorem star_half_round {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (up : V → V → Prop) [DecidableRel up]
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (a : V) (S : Finset V) (hstar : (∑ v ∈ S, x a v) = 1)
    (hdis : ∀ v ∈ S, ¬ up a v) :
    ∃ y : V → V → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ u, y u u = 0) ∧
      (∀ u v, 0 ≤ y u v) ∧
      (∀ u, ∑ v, y u v = 2) ∧
      (∀ u, (∃ v, up u v) → (∑ v, if up u v then y u v else 0) = 1) ∧
      (∀ u v, ∃ k : ℕ, 2 * y u v = k) ∧
      (∀ u v, x u v = 0 → y u v = 0) ∧
      (∑ v ∈ S, y a v) = 1 := by
  let up' : V → V → Prop := fun u v => if u = a then v ∈ S else up u v
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hstar
    norm_num at hstar
  have ha_up' : ∃ v, up' a v := by
    obtain ⟨v, hv⟩ := hS_ne
    exact ⟨v, by simp [up', hv]⟩
  have hsum_ite_S : ∀ f : V → ℝ, (∑ v : V, if v ∈ S then f v else 0) = ∑ v ∈ S, f v := by
    intro f
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hout' : ∀ u, (∃ v, up' u v) → (∑ v, if up' u v then x u v else 0) = 1 := by
    intro u hu
    by_cases hua : u = a
    · subst hua
      have hcongr :
          (∑ v : V, if up' u v then x u v else 0) = ∑ v : V, if v ∈ S then x u v else 0 :=
        Finset.sum_congr rfl fun v _ => by simp [up']
      rw [hcongr, hsum_ite_S, hstar]
    · have hu_orig : ∃ v, up u v := by
        obtain ⟨v, hv⟩ := hu
        exact ⟨v, by simpa [up', hua] using hv⟩
      have hcongr :
          (∑ v : V, if up' u v then x u v else 0) = ∑ v : V, if up u v then x u v else 0 :=
        Finset.sum_congr rfl fun v _ => by simp [up', hua]
      rw [hcongr, hout u hu_orig]
  obtain ⟨b, hbsym, hbnn, hbrow, hbproj, hbup'⟩ :=
    exists_port_split x up' hx.symm hx.nonneg hx.row_sum hout'
  obtain ⟨y, hysym, hydiag, hynn, hyrow, hyup', hyhalf, hyzero, _⟩ :=
    half_of_port_split (c := x) hx.diag_zero hx.symm hbsym hbnn hbrow hbproj hbup'
  have hystar : (∑ v ∈ S, y a v) = 1 := by
    have h1 := hyup' a ha_up'
    have hcongr :
        (∑ v : V, if up' a v then y a v else 0) = ∑ v : V, if v ∈ S then y a v else 0 :=
      Finset.sum_congr rfl fun v _ => by simp [up']
    rw [hcongr, hsum_ite_S] at h1
    exact h1
  refine ⟨y, hysym, hydiag, hynn, hyrow, ?_, hyhalf, hyzero, hystar⟩
  intro u hu
  by_cases hua : u = a
  · subst hua
    have hrest_sum :
        (∑ v : V, if v ∉ S ∧ ¬ up u v then x u v else 0) = 0 := by
      have hsplit :
          (∑ v : V, if v ∈ S then x u v else 0) +
            (∑ v : V, if up u v then x u v else 0) +
            (∑ v : V, if v ∉ S ∧ ¬ up u v then x u v else 0) = ∑ v : V, x u v := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvS : v ∈ S
        · simp [hvS, hdis v hvS]
        · by_cases hvup : up u v <;> simp [hvS, hvup]
      rw [hsum_ite_S, hstar, hout u hu, hx.row_sum u] at hsplit
      linarith
    have hrest_zero : ∀ v : V, v ∉ S → ¬ up u v → x u v = 0 := by
      intro v hvS hvup
      have hnn : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ if w ∉ S ∧ ¬ up u w then x u w else 0 := by
        intro w _
        split_ifs
        · exact hx.nonneg u w
        · exact le_rfl
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest_sum v (Finset.mem_univ v)
      simpa [hvS, hvup] using hterm
    have hysplit :
        (∑ v : V, if v ∈ S then y u v else 0) + (∑ v : V, if up u v then y u v else 0) =
          ∑ v : V, y u v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvS : v ∈ S
      · simp [hvS, hdis v hvS]
      · by_cases hvup : up u v
        · simp [hvS, hvup]
        · simp [hvS, hvup, hyzero u v (hrest_zero v hvS hvup)]
    rw [hsum_ite_S, hystar, hyrow u] at hysplit
    linarith
  · have hu' : ∃ v, up' u v := by
      obtain ⟨v, hv⟩ := hu
      exact ⟨v, by simp [up', hua, hv]⟩
    have hcongr :
        (∑ v : V, if up u v then y u v else 0) = ∑ v : V, if up' u v then y u v else 0 :=
      Finset.sum_congr rfl fun v _ => by simp [up', hua]
    rw [hcongr, hyup' u hu']

#print axioms star_half_round

open FractionalCuts

section StarBundle

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

omit [∀ i, OrderTop (W i)] in
/-- The star sum at `⟨i, a⟩` gives the full weight between the blocks. -/
private lemma bundleMass_eq_star_sum
    {z : (Σ k, W k) → (Σ k, W k) → ℝ} {i j : I} (a : W i)
    (hstar : ∀ u : W i, u ≠ a → ∀ v : W j, z ⟨i, u⟩ ⟨j, v⟩ = 0) :
    bundleMass z i j = ∑ v ∈ armUnion W {j}, z ⟨i, a⟩ v := by
  unfold bundleMass
  rw [Finset.sum_eq_single a]
  · rw [armUnion_singleton]
    exact (Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)).symm
  · intro u _ hua
    exact Finset.sum_eq_zero fun v _ => hstar u hua v
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- A subtour-feasible matrix `x` with a star between two tight blocks gives a half-integral matrix `y`.
The matrix `y` preserves symmetry, the zero diagonal, all zero entries and row sums.
It also preserves the tight suffixes and the tight pair. -/
theorem star_pair_round
    {x : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ k (w : W k), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2)
    {i j : I} (hij : i ≠ j)
    (hpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2)
    (a : W i) (hstar : ∀ u : W i, u ≠ a → ∀ v : W j, x ⟨i, u⟩ ⟨j, v⟩ = 0) :
    ∃ y : (Σ k, W k) → (Σ k, W k) → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ u, y u u = 0) ∧
      (∀ u, ∑ v, y u v = 2) ∧
      (∀ u v, x u v = 0 → y u v = 0) ∧
      (∀ k (w : W k), FractionalCuts.cutWeight y
        ((Finset.univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2) ∧
      (∀ u v, ∃ k : ℕ, 2 * y u v = k) ∧
      FractionalCuts.cutWeight y (armUnion W {i, j}) = 2 := by
  have hcut_i : FractionalCuts.cutWeight x (armUnion W {i}) = 2 :=
    cutWeight_armUnion_singleton i (ht i)
  have hcut_j : FractionalCuts.cutWeight x (armUnion W {j}) = 2 :=
    cutWeight_armUnion_singleton j (ht j)
  have hpair_x := cutWeight_armUnion_pair hx.symm hij
  have hmass_x : bundleMass x i j = 1 := by
    rw [hpair, hcut_i, hcut_j] at hpair_x
    linarith
  have hstar_x : (∑ v ∈ armUnion W {j}, x ⟨i, a⟩ v) = 1 := by
    rw [← bundleMass_eq_star_sum a hstar]
    exact hmass_x
  have hdis : ∀ v ∈ armUnion W {j}, ¬ armUp (W := W) ⟨i, a⟩ v := by
    rintro ⟨k, w⟩ hv
    have hkj : k = j := by
      simpa [armUnion] using hv
    subst hkj
    exact armUp_mk_ne hij a w
  obtain ⟨y, hysym, hydiag, _, hyrow, hyup, hyhalf, hyzero, hystar⟩ :=
    star_half_round hx (armUp (W := W)) (armUp_hout_of_tight_suffixes hx ht)
      ⟨i, a⟩ (armUnion W {j}) hstar_x hdis
  have hyt : ∀ k (w : W k), FractionalCuts.cutWeight y
      ((Finset.univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2 :=
    tight_suffixes_of_armUp_hout hysym hydiag hyrow hyup
  have hstar_y_zero : ∀ u : W i, u ≠ a → ∀ v : W j, y ⟨i, u⟩ ⟨j, v⟩ = 0 :=
    fun u hu v => hyzero ⟨i, u⟩ ⟨j, v⟩ (hstar u hu v)
  have hmass_y : bundleMass y i j = 1 := by
    rw [bundleMass_eq_star_sum a hstar_y_zero]
    exact hystar
  have hycut_i : FractionalCuts.cutWeight y (armUnion W {i}) = 2 :=
    cutWeight_armUnion_singleton i (hyt i)
  have hycut_j : FractionalCuts.cutWeight y (armUnion W {j}) = 2 :=
    cutWeight_armUnion_singleton j (hyt j)
  have hpair_y := cutWeight_armUnion_pair hysym hij
  have hypair : FractionalCuts.cutWeight y (armUnion W {i, j}) = 2 := by
    rw [hmass_y, hycut_i, hycut_j] at hpair_y
    linarith
  exact ⟨y, hysym, hydiag, hyrow, hyzero, hyt, hyhalf, hypair⟩

end StarBundle

#print axioms star_pair_round

end TightChain
