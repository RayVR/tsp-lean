import ShoreAverage

/-!
# Dual price lemma for one side block

This file gives a dual price lemma for one side block `A`.
For each `u`, the row sum of `X` plus the row sum of `Y` is equal to `expectedEndpoint p a b u`.
Each nonnegative table `X` and `Y` has sum `1`.
The proof sets a price function `φ` and a potential `ψ` on `A`.
Four maximum cases give `ψ (a i) + ψ (b i) ≤ 2 * P i` for each positive state `i`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Give a dual price function `φ` for one side block `A`.
For each `u` with a positive `X` row sum, a positive state `i` gives one of two cost limits on `φ u`.
The sum of `(∑ z, X u z) * φ u` is not more than `2` times the internal mean plus the `Y` cost sum. -/
theorem side_price {A B C : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    {I : Type} [Fintype I]
    (p P : I → ℝ) (a b : I → A)
    (X : A → C → ℝ) (Y : A → B → ℝ)
    (cX : A → C → ℝ) (cY : A → B → ℝ)
    (m d : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hX0 : ∀ u z, 0 ≤ X u z) (hX1 : (∑ u : A, ∑ z : C, X u z) = 1)
    (hY0 : ∀ u v, 0 ≤ Y u v) (hY1 : (∑ u : A, ∑ v : B, Y u v) = 1)
    (hrow : ∀ u : A, (∑ z : C, X u z) + (∑ v : B, Y u v) = expectedEndpoint p a b u)
    (hm : ∀ i, 0 < p i → m ≤ P i)
    (hd : ∀ u v, d ≤ cY u v) :
    ∃ φ : A → ℝ,
      (∀ u, 0 < ∑ z, X u z →
        ∃ i w, 0 < p i ∧
          ((u = a i ∧ w = b i) ∨ (u = b i ∧ w = a i)) ∧
          ((∃ v : B, 2 * P i + cY w v ≤ φ u) ∨
            (∃ z : C, ∀ z₀ : C, P i + m + d + cX w z - cX u z₀ ≤ φ u))) ∧
      (∑ u, (∑ z, X u z) * φ u) ≤
        2 * (∑ i, p i * P i) + (∑ u, ∑ v, Y u v * cY u v) := by
  classical
  have _ := hp1
  have hz_ex : ∀ u : A, ∃ z₀ : C, ∀ z : C, cX u z₀ ≤ cX u z := fun u => by
    obtain ⟨z₀, -, hz₀⟩ := exists_min_image (univ : Finset C) (fun z => cX u z) univ_nonempty
    exact ⟨z₀, fun z => hz₀ z (mem_univ z)⟩
  choose zBest hzBest using hz_ex
  have hv_ex : ∀ u : A, ∃ v₀ : B, ∀ v : B, cY u v₀ ≤ cY u v := fun u => by
    obtain ⟨v₀, -, hv₀⟩ := exists_min_image (univ : Finset B) (fun v => cY u v) univ_nonempty
    exact ⟨v₀, fun v => hv₀ v (mem_univ v)⟩
  choose vBest hvBest using hv_ex
  let a₀ : A → ℝ := fun u => cX u (zBest u)
  let b₀ : A → ℝ := fun u => cY u (vBest u)
  let hitEnd : I × Bool → A := fun s => if s.2 then a s.1 else b s.1
  let otherEnd : I × Bool → A := fun s => if s.2 then b s.1 else a s.1
  let val : I × Bool → ℝ := fun s =>
    min (2 * P s.1 + b₀ (otherEnd s))
      (P s.1 + m + d + a₀ (otherEnd s) - a₀ (hitEnd s))
  let fiber : A → Finset (I × Bool) := fun u =>
    univ.filter fun s => 0 < p s.1 ∧ hitEnd s = u
  have hφ_ex : ∀ u : A,
      ∃ r : ℝ,
        (∀ s ∈ fiber u, r ≤ val s) ∧
        ((fiber u).Nonempty → ∃ s ∈ fiber u, r = val s) := by
    intro u
    by_cases hne : (fiber u).Nonempty
    · obtain ⟨s₀, hs₀, hmin⟩ := exists_min_image (fiber u) val hne
      exact ⟨val s₀, hmin, fun _ => ⟨s₀, hs₀, rfl⟩⟩
    · refine ⟨0, ?_, fun h => (hne h).elim⟩
      intro s hs
      exact (hne ⟨s, hs⟩).elim
  choose φ hφ_le hφ_eq using hφ_ex
  have hexp_fiber (u : A) :
      expectedEndpoint p a b u = ∑ s : I × Bool, if hitEnd s = u then p s.1 else 0 := by
    unfold expectedEndpoint endpointCount
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [hitEnd, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> ring
  have hfiber_ne (u : A) (hpos : 0 < ∑ z : C, X u z) : (fiber u).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hY_nonneg : 0 ≤ ∑ v : B, Y u v := sum_nonneg fun v _ => hY0 u v
    have hexp_zero : expectedEndpoint p a b u = 0 := by
      rw [hexp_fiber u]
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : hitEnd s = u
      · have hnot : ¬ (0 < p s.1 ∧ hitEnd s = u) := by
          intro hmem
          have hmem' : s ∈ fiber u := mem_filter.mpr ⟨mem_univ s, hmem⟩
          simp [h] at hmem'
        have hpz : p s.1 = 0 := le_antisymm (not_lt.mp fun hp => hnot ⟨hp, hs⟩) (hp0 s.1)
        simp [hs, hpz]
      · simp [hs]
    linarith [hrow u]
  let ψ : A → ℝ := fun u => max (φ u - m - d) (m + d - b₀ u)
  have hψ_pair (i : I) (hp_pos : 0 < p i) : ψ (a i) + ψ (b i) ≤ 2 * P i := by
    have ha_mem : (i, true) ∈ fiber (a i) :=
      mem_filter.mpr ⟨mem_univ _, hp_pos, rfl⟩
    have hb_mem : (i, false) ∈ fiber (b i) :=
      mem_filter.mpr ⟨mem_univ _, hp_pos, rfl⟩
    have hφa : φ (a i) ≤
        min (2 * P i + b₀ (b i)) (P i + m + d + a₀ (b i) - a₀ (a i)) :=
      hφ_le (a i) (i, true) ha_mem
    have hφb : φ (b i) ≤
        min (2 * P i + b₀ (a i)) (P i + m + d + a₀ (a i) - a₀ (b i)) :=
      hφ_le (b i) (i, false) hb_mem
    have hφa1 : φ (a i) ≤ 2 * P i + b₀ (b i) := le_trans hφa (min_le_left _ _)
    have hφa2 : φ (a i) ≤ P i + m + d + a₀ (b i) - a₀ (a i) := le_trans hφa (min_le_right _ _)
    have hφb1 : φ (b i) ≤ 2 * P i + b₀ (a i) := le_trans hφb (min_le_left _ _)
    have hφb2 : φ (b i) ≤ P i + m + d + a₀ (a i) - a₀ (b i) := le_trans hφb (min_le_right _ _)
    have hmi : m ≤ P i := hm i hp_pos
    have hda : d ≤ b₀ (a i) := hd (a i) (vBest (a i))
    have hdb : d ≤ b₀ (b i) := hd (b i) (vBest (b i))
    dsimp only [ψ]
    rcases max_cases (φ (a i) - m - d) (m + d - b₀ (a i)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (φ (b i) - m - d) (m + d - b₀ (b i)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      linarith
  have hsum_ψ_upper :
      (∑ i : I, p i * (ψ (a i) + ψ (b i))) ≤ 2 * (∑ i : I, p i * P i) := by
    calc
      (∑ i : I, p i * (ψ (a i) + ψ (b i)))
          ≤ ∑ i : I, p i * (2 * P i) := by
            refine sum_le_sum fun i _ => ?_
            rcases eq_or_lt_of_le (hp0 i) with hpz | hp_pos
            · simp [← hpz]
            · exact mul_le_mul_of_nonneg_left (hψ_pair i hp_pos) (hp0 i)
      _ = 2 * (∑ i : I, p i * P i) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => by ring
  have hψ_id :
      (∑ i : I, p i * (ψ (a i) + ψ (b i))) = ∑ u : A, expectedEndpoint p a b u * ψ u := by
    unfold expectedEndpoint endpointCount
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_add, mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul,
      sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hψ_split :
      (∑ u : A, expectedEndpoint p a b u * ψ u) =
        (∑ u : A, (∑ z : C, X u z) * ψ u) + (∑ u : A, (∑ v : B, Y u v) * ψ u) := by
    calc
      (∑ u : A, expectedEndpoint p a b u * ψ u)
          = ∑ u : A, ((∑ z : C, X u z) + (∑ v : B, Y u v)) * ψ u := by
            refine sum_congr rfl fun u _ => by rw [← hrow u]
      _ = ∑ u : A, ((∑ z : C, X u z) * ψ u + (∑ v : B, Y u v) * ψ u) := by
            refine sum_congr rfl fun u _ => add_mul _ _ _
      _ = (∑ u : A, (∑ z : C, X u z) * ψ u) + (∑ u : A, (∑ v : B, Y u v) * ψ u) :=
            sum_add_distrib
  have hX_lower :
      (∑ u : A, (∑ z : C, X u z) * φ u) - (m + d) ≤ ∑ u : A, (∑ z : C, X u z) * ψ u := by
    have hstep :
        (∑ u : A, (∑ z : C, X u z) * (φ u - m - d)) ≤ ∑ u : A, (∑ z : C, X u z) * ψ u := by
      refine sum_le_sum fun u _ => ?_
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sum_nonneg fun z _ => hX0 u z)
    have hexp :
        (∑ u : A, (∑ z : C, X u z) * (φ u - m - d)) =
          (∑ u : A, (∑ z : C, X u z) * φ u) - (m + d) := by
      calc
        (∑ u : A, (∑ z : C, X u z) * (φ u - m - d))
            = ∑ u : A, ((∑ z : C, X u z) * φ u - (∑ z : C, X u z) * (m + d)) := by
              refine sum_congr rfl fun u _ => by ring
        _ = (∑ u : A, (∑ z : C, X u z) * φ u) -
              ∑ u : A, (∑ z : C, X u z) * (m + d) := sum_sub_distrib
        _ = (∑ u : A, (∑ z : C, X u z) * φ u) -
              (∑ u : A, ∑ z : C, X u z) * (m + d) := by rw [← sum_mul]
        _ = (∑ u : A, (∑ z : C, X u z) * φ u) - (m + d) := by rw [hX1, one_mul]
    linarith
  have hb₀_bound :
      (∑ u : A, (∑ v : B, Y u v) * b₀ u) ≤ ∑ u : A, ∑ v : B, Y u v * cY u v := by
    refine sum_le_sum fun u _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hvBest u v) (hY0 u v)
  have hY_lower :
      (m + d) - (∑ u : A, ∑ v : B, Y u v * cY u v) ≤ ∑ u : A, (∑ v : B, Y u v) * ψ u := by
    have hstep :
        (∑ u : A, (∑ v : B, Y u v) * (m + d - b₀ u)) ≤ ∑ u : A, (∑ v : B, Y u v) * ψ u := by
      refine sum_le_sum fun u _ => ?_
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sum_nonneg fun v _ => hY0 u v)
    have hexp :
        (∑ u : A, (∑ v : B, Y u v) * (m + d - b₀ u)) =
          (m + d) - ∑ u : A, (∑ v : B, Y u v) * b₀ u := by
      calc
        (∑ u : A, (∑ v : B, Y u v) * (m + d - b₀ u))
            = ∑ u : A, ((∑ v : B, Y u v) * (m + d) - (∑ v : B, Y u v) * b₀ u) := by
              refine sum_congr rfl fun u _ => by ring
        _ = (∑ u : A, (∑ v : B, Y u v) * (m + d)) -
              ∑ u : A, (∑ v : B, Y u v) * b₀ u := sum_sub_distrib
        _ = (∑ u : A, ∑ v : B, Y u v) * (m + d) -
              ∑ u : A, (∑ v : B, Y u v) * b₀ u := by rw [← sum_mul]
        _ = (m + d) - ∑ u : A, (∑ v : B, Y u v) * b₀ u := by rw [hY1, one_mul]
    linarith
  refine ⟨φ, ?_, ?_⟩
  · intro u hpos
    obtain ⟨s, hs, hφs⟩ := hφ_eq u (hfiber_ne u hpos)
    obtain ⟨-, hp_pos, hhit⟩ := mem_filter.mp hs
    refine ⟨s.1, otherEnd s, hp_pos, ?_, ?_⟩
    · cases hb : s.2
      · right
        simp [otherEnd, hitEnd, hb] at hhit ⊢
        exact hhit.symm
      · left
        simp [otherEnd, hitEnd, hb] at hhit ⊢
        exact hhit.symm
    · dsimp only [val] at hφs
      rw [hhit] at hφs
      rcases min_cases (2 * P s.1 + b₀ (otherEnd s))
          (P s.1 + m + d + a₀ (otherEnd s) - a₀ u) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · left
        refine ⟨vBest (otherEnd s), ?_⟩
        dsimp only [b₀] at hmin
        linarith
      · right
        refine ⟨zBest (otherEnd s), fun z₀ => ?_⟩
        have hz₀ : a₀ u ≤ cX u z₀ := hzBest u z₀
        dsimp only [a₀] at hmin hz₀ ⊢
        linarith
  · linarith [hsum_ψ_upper, hψ_id, hψ_split, hX_lower, hY_lower]

#print axioms side_price

end
end RailBridge
