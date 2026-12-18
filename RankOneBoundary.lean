import ShoreExpansion

/-!
# Tour mixtures across a rank-one boundary

One marker becomes a single city. The other becomes a path.
A mixture of the possible single cities gives the specified boundary.
The degree equations then give all internal edges if their switches balance.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Lift a tour distribution on two markers to all cities of the shore. -/
theorem hull_of_rank_one_boundary (r : V) (S : Finset V) (hs : 3 ≤ S.card)
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = y a b)
    (hhalf : ∀ b : {v // v ∉ S}, x (.inl 1) (.inr b) = (∑ i ∈ S, y i b) / 2)
    (hD : 0 < cutWeight y S)
    (hmin : ∀ v ∈ S, cutWeight y S ≤ 2 * ((S.card : ℝ) - 1) * ∑ b ∈ Sᶜ, y v b)
    (hrank : ∀ a ∈ S, ∀ b ∉ S, cutWeight y S * y a b =
      (∑ j ∈ Sᶜ, y a j) * (∑ i ∈ S, y i b))
    (hswitch : OnShoreBalanced S y) :
    y ∈ convexHull ℝ (points r) := by
  obtain ⟨w,hw,hsum,hmix⟩ := boundary_probabilities S hs y hD hmin hrank
  choose! z hz hext hcross hsym using lift_one_marker r S hs hy hx he hhalf
  let t := ∑ v ∈ S, w v • z v
  have ht : t ∈ convexHull ℝ (points r) := (convex_convexHull ℝ _).sum_mem hw hsum hz
  have htf := hull_feasible ht
  have houtside : ∀ a ∉ S, ∀ b, t a b = y a b := by
    intro a ha b
    by_cases hb : b ∈ S
    · rw [htf.symm,hy.symm,← hmix b hb a ha]
      simp only [t,sum_apply,Pi.smul_apply,smul_eq_mul]
      exact sum_congr rfl fun v hv => congrArg (w v * ·) (hcross v hv b hb a ha)
    simp only [t,sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ v ∈ S, w v * y a b :=
        sum_congr rfl fun v hv => congrArg (w v * ·) (hext v hv a ha b hb)
      _ = y a b := by rw [← sum_mul,hsum,one_mul]
  have htbal : OnShoreBalanced S t := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    simp only [t,sum_apply,Pi.smul_apply,smul_eq_mul,← sum_add_distrib,← mul_add]
    apply sum_congr rfl
    intro v hv
    have hvb := onShoreBalanced_except (v := v) S (hull_feasible (hz v hv)) (hsym v hv)
    rw [hvb a ha b hb c hc d hd hab hac had hbc hbd hcd]
  rwa [← eq_of_balanced_shore S htf hy houtside htbal hswitch]

/-- On a tight triple, the row bound and the switch condition hold automatically.
The lift also applies to a larger shore with these two properties. -/
theorem tight_rank_one_lift (r : V) {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) (hs : 3 ≤ S.card) (hc : 2 ≤ Sᶜ.card)
    (hm : tripleMass U S = 2 * ((S.card : ℝ)-2))
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = used U a b)
    (hhalf : ∀ b : {v // v ∉ S}, x (.inl 1) (.inr b) = (∑ i ∈ S, used U i b) / 2)
    (hrank : ∀ a ∈ S, ∀ b ∉ S, cutWeight (used U) S * used U a b =
      (∑ j ∈ Sᶜ, used U a j) * (∑ i ∈ S, used U i b))
    (hlarge : 4 ≤ S.card → OnShoreBalanced S (used U) ∧
      ∀ v ∈ S, cutWeight (used U) S ≤ 2 * ((S.card:ℝ)-1) * ∑ b ∈ Sᶜ, used U v b) :
    used U ∈ convexHull ℝ (points r) := by
  have hsp : S ≠ univ := by
    intro h
    simp [h] at hc
  have hD := hu.feasible.subtour S (card_pos.mp (by omega)) hsp
  apply hull_of_rank_one_boundary r S hs hu.feasible hx he hhalf (by linarith)
  · intro v hv
    by_cases h4 : 4 ≤ S.card
    · exact (hlarge h4).2 v hv
    have h3 : S.card = 3 := by omega
    have hn : 5 ≤ Fintype.card V := by
      have := card_add_card_compl S
      omega
    norm_num [h3] at hm ⊢
    exact (tight_triple_boundary_bounds hu hn S h3 hm v hv).2
  · exact hrank
  by_cases h4 : 4 ≤ S.card
  · exact (hlarge h4).1
  exact onShoreBalanced_three S (used U) (by omega)

/-- If the contraction succeeds and the full point fails, some boundary minor is nonzero. -/
theorem triple_boundary_obstruction {r : V} {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hf : used U ∉ convexHull ℝ (points r))
    (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    (hm : tripleMass U S = 2 * ((S.card : ℝ)-2))
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = used U a b)
    (hhalf : ∀ b : {v // v ∉ S}, x (.inl 1) (.inr b) = (∑ i ∈ S, used U i b) / 2) :
    ∃ a ∈ S, ∃ i ∈ S, ∃ b ∉ S, ∃ j ∉ S,
      used U a b * used U i j ≠ used U a j * used U i b := by
  by_contra! h
  apply hf
  apply tight_rank_one_lift r hu S hs.ge hc hm hx he hhalf
  · intro a ha b hb
    unfold cutWeight crossWeight
    rw [mul_comm, mul_sum, mul_comm (∑ _ ∈ Sᶜ, _), sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j hj =>
      (h a ha i hi b hb j (mem_compl.mp hj)).trans (mul_comm _ _)
  · omega

#print axioms triple_boundary_obstruction
#print axioms hull_of_rank_one_boundary
#print axioms tight_rank_one_lift
end
end FractionalCuts
