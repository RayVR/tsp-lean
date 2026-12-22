import FundamentalFeasible
import FundamentalStart
import MatchTour
import SubtourDenominator

/-!
# A cubic expansion with two Hamiltonian cycles

The external matching joins different cities. The two internal matchings
give one circle at each city. Each internal matching with the external one
is a Hamiltonian cycle. A tight city cut fixes the light weight.
-/

namespace FundamentalMatch
open Finset FractionalCuts TourHull
noncomputable section

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {M H L : W → W} {a : ℝ} {pi : W → V} {x : V → V → ℝ}

omit [Fintype W] [Fintype V] [DecidableEq V] in
/-- A circle with more than two nodes has two different neighbors at each node. -/
theorem internal_ne
    (hM : IsMatching M) (hH : IsMatching H) (hc : FiberConnected pi M H)
    (hbig : ∀ p q, ∃ z, pi p = pi z ∧ z ≠ p ∧ z ≠ q) (p : W) : M p ≠ H p := by
  intro he
  let b := fun q => decide (q = p ∨ q = M p)
  have hin (F : W → W) (hF : IsMatching F) (hp : M p = F p) : Invariant F b := by
    intro q
    simp only [b, hp, decide_eq_decide]
    rw [hF.1.eq_iff, hF.1.injective.eq_iff]
    exact or_comm
  obtain ⟨z, hz, hz₁, hz₂⟩ := hbig p (M p)
  have h := hc b (hin M hM rfl) (hin H hH he) p z hz
  simp [b, hz₁, hz₂] at h

omit [DecidableEq V] in
/-- A signed cost on the initial cities gives the same objective on the expansion. -/
theorem objective_base (hMi : Internal pi M) (hHi : Internal pi H)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x)
    (c : V → V → ℝ) (hd : ∀ i, c i i = 0) :
    objective (fun p q => c (pi p) (pi q)) (table M H L a) = objective c x := by
  rw [objective_table, ← hp]
  simp only [hMi _, hHi _, hd, sum_const_zero, mul_zero, zero_add]

private theorem large_circle {m : V → V → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hrow : ∀ v, ∑ w, m v w = 2 * d) (p q : Node m) :
    ∃ z, city p = city z ∧ z ≠ p ∧ z ≠ q := by
  let f := fun i : Port m p.1 × Bool => (⟨p.1,i⟩ : Node m)
  have hinj : Function.Injective f := by
    intro i j hij
    simpa [f] using hij
  by_contra! h
  have hsub : univ.image f ⊆ ({p,q} : Finset (Node m)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (h (f i) rfl)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, card_fiber hrow] at hc
  have hp := card_insert_le p ({q} : Finset (Node m))
  rw [card_singleton] at hp
  omega

omit [Fintype V] [DecidableEq V] in
private theorem across_city_ne {m : V → V → ℕ} (hsym : ∀ v w, m v w = m w v)
    (hdiag : ∀ v, m v v = 0) (p : Node m) : city (across hsym p) ≠ city p := by
  rcases p with ⟨v, ⟨w, i⟩, b⟩
  change w ≠ v
  intro he
  subst w
  rw [hdiag v] at i
  exact Fin.elim0 i

private theorem city_card {m : V → V → ℕ} {d : ℕ}
    (hrow : ∀ i, ∑ j, m i j = 2 * d) (i : V) :
    (univ.filter fun p : Node m => city p = i).card = 4 * d := by
  rw [card_filter,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [city,card_fiber hrow]
  · intro v _ hv
    simp [city,hv]
  · simp

/-- A connected fractional cycle and one tight fiber fix the light weight.
This works for one or two ports per incidence copy. -/
theorem extreme_lift (hn : 3 ≤ Fintype.card V) (hpi : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hx : SubtourFeasible x)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hHLc : ∀ b : W → Bool, Invariant H b → Invariant L b → GloballyConstant b)
    (r : V) : table M H L a ∈ Set.extremePoints ℝ {y : W → W → ℝ | SubtourFeasible y} := by
  obtain ⟨R, hR⟩ := hpi r
  have hcard := hn.trans (Fintype.card_le_of_surjective _ hpi)
  refine ⟨table_subtour hM hH hL hMi hHi he hc ha ha' hx hp, ?_⟩
  rintro y hy z hz ⟨s,t,hs,ht,hst,hmix⟩
  let S := univ.filter fun p : W => pi p ∈ ({r} : Finset V)
  have hne : S.Nonempty := ⟨R, by simp [S, hR]⟩
  have hproper : S ≠ univ := by
    intro heq
    have hall : ({r} : Finset V) = univ := by
      apply eq_univ_of_forall
      intro v
      obtain ⟨p,hv⟩ := hpi v
      have h : p ∈ S := heq.symm ▸ mem_univ _
      exact hv ▸ (mem_filter.mp h).2
    have h := congrArg Finset.card hall
    rw [card_univ, card_singleton] at h
    omega
  refine convex_decomposition_eq_table hcard M H L hH.1 hL.1 hM.2
    hMH hML hHL ha ha' hs ht hst hy hz ?_ hHLc S hne hproper ?_ ?_ ?_
  · exact fun p q => congrFun (congrFun hmix p) q
  · simp [S, hMi _]
  · simp [S, hHi _]
  exact (lifted_cut hM hH hL hMi hHi hx hp {r}).trans (hx.degree_two r)

/-- The unit and light matchings give a tour. There are two choices of heavy matching.
One gives an extreme point with a second tour. The other gives disjoint squares.
Each choice preserves the projected objective. -/
theorem expand_point (hn : 3 ≤ Fintype.card V)
    (hx : SubtourFeasible x) {m : V → V → ℕ} {d : ℕ}
    (hd : 1 ≤ d) (hmx : ∀ v w, (m v w : ℝ) = (d : ℝ) * x v w) (r : V) :
    ∃ (R : Node m) (M H L : Node m → Node m),
      city R = r ∧ Function.Surjective (city : Node m → V) ∧ 3 ≤ Fintype.card (Node m) ∧
      IsMatching M ∧ IsMatching H ∧ IsMatching L ∧
      (∀ p, M p ≠ H p) ∧ (∀ p, M p ≠ L p) ∧ (∀ p, H p ≠ L p) ∧
      Internal city M ∧ Internal city H ∧ (∀ p, city (L p) ≠ city p) ∧
      FiberConnected city M H ∧
      (fun p q => (if q = M p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      (fun p q => (if q = H p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      table M H L (1 / (2 * d : ℝ)) ∈
        Set.extremePoints ℝ {y : Node m → Node m → ℝ | SubtourFeasible y} ∧
      (∀ c : V → V → ℝ, (∀ i, c i i = 0) →
        objective (fun p q => c (city p) (city q)) (table M H L (1 / (2 * d : ℝ))) =
          objective c x) ∧
      (∀ i, (univ.filter fun p : Node m => city p = i).card = 4 * d) ∧
      ∃ J : Node m → Node m, IsMatching J ∧ (∀ p, M p ≠ J p) ∧ (∀ p, J p ≠ L p) ∧
        Function.Commute J L ∧ Internal city J ∧ FiberConnected city M J ∧
        SubtourFeasible (table M J L (1 / (2 * d : ℝ))) ∧
        ∀ c : V → V → ℝ, (∀ i, c i i = 0) →
          objective (fun p q => c (city p) (city q)) (table M J L (1 / (2 * d : ℝ))) =
            objective c x := by
  have hsym (v w) : m v w = m w v := by
    apply Nat.cast_injective (R := ℝ)
    rw [hmx, hmx, hx.symm]
  have hdiag (v) : m v v = 0 := by
    apply Nat.cast_injective (R := ℝ)
    rw [hmx, hx.diag_zero, mul_zero, Nat.cast_zero]
  have hrow (v) : ∑ w, m v w = 2 * d := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum]
    simp only [hmx, ← mul_sum, hx.row_sum]
    push_cast
    ring
  let L := across hsym
  have hL : IsMatching L := across_matching hsym hdiag
  have he : ∀ p, city (L p) ≠ city p := across_city_ne hsym hdiag
  let a := 1 / (2 * d : ℝ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp (c : V → V → ℝ) : a * (∑ p, c (city p) (city (L p))) / 2 = objective c x :=
    across_objective hd hsym hmx c
  have hpi := city_surjective hd hrow
  obtain ⟨R,hR⟩ := hpi r
  have hcard := hn.trans (Fintype.card_le_of_surjective _ hpi)
  obtain ⟨M₀,hM₀,hi₀,hc₀⟩ := exists_internal_start m
  let J : Node m → Node m := internalFlip
  have hJ : IsMatching J := internalFlip_matching
  have hJi : Internal city J := internalFlip_internal
  obtain ⟨M,H,hM,hH,hMi,hHi,hc,hcJ,hMLc,hHLc⟩ :=
    exists_two_joins city L M₀ J hL hM₀ hJ hi₀ hJi hc₀ (base_connected hx hp)
  have hMJ := internal_ne hM hJ hcJ (large_circle hd hrow)
  have hJL (p) : J p ≠ L p := fun h => he p ((congrArg city h).symm.trans (hJi p))
  have hcJL : Function.Commute J L := fun _ => rfl
  have hMH := internal_ne hM hH hc (large_circle hd hrow)
  have hML (p) : M p ≠ L p := fun h => he p ((congrArg city h).symm.trans (hMi p))
  have hHL (p) : H p ≠ L p := fun h => he p ((congrArg city h).symm.trans (hHi p))
  refine ⟨R, M, H, L, hR, hpi, hcard, hM, hH, hL, hMH, hML, hHL,
    hMi, hHi, he, hc, matching_tour_point M L hM hL hcard hMLc R,
    matching_tour_point H L hH hL hcard hHLc R, ?_, objective_base hMi hHi hp,
    city_card hrow,J,hJ,hMJ,hJL,hcJL,hJi,hcJ,
    table_subtour hM hJ hL hMi hJi he hcJ ha ha' hx hp,objective_base hMi hJi hp⟩
  exact extreme_lift hn hpi hM hH hL hMi hHi he hc ha ha' hx hp hMH hML hHL hHLc r

#print axioms expand_point

end
end FundamentalMatch
