import PathLawGlue

/-!
# Scalar average across two sides

This file gives a finite average lemma for two weight laws and a table `X`.
The row sums of `X` are equal to `expectedEndpoint p a b`.
The column sums of `X` are equal to `expectedEndpoint q d e`.
A local limit for all positive pairs and all local endpoint sequences gives the `4 / 3` maximum limit on `L`.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

private theorem nonempty_of_sum_eq_one {I : Type*} [Fintype I] {p : I → ℝ}
    (hp1 : ∑ i, p i = 1) : Nonempty I := by
  by_contra h
  haveI : IsEmpty I := not_nonempty_iff.mp h
  simp at hp1

private theorem shore_min_bound {U V : Type} {I : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [Fintype I]
    (hV : Nonempty V)
    (p : I → ℝ) (P : I → ℝ) (a b : I → U)
    (X : U → V → ℝ) (c : U → V → ℝ)
    (hp0 : ∀ i, 0 ≤ p i)
    (hX0 : ∀ u v, 0 ≤ X u v)
    (hrow : ∀ u, (∑ v : V, X u v) = expectedEndpoint p a b u) :
    ∃ R : U → ℝ,
      (∀ u, 0 < ∑ v : V, X u v →
        ∃ i u₁ v₀, 0 < p i ∧
          ((u₁ = a i ∧ u = b i) ∨ (u₁ = b i ∧ u = a i)) ∧
          R u = 4 * P i + 2 * c u₁ v₀) ∧
      (∑ u : U, (∑ v : V, X u v) * R u) ≤
        8 * (∑ i, p i * P i) + 2 * (∑ u : U, ∑ v : V, X u v * c u v) := by
  classical
  haveI : Nonempty V := hV
  have hmin_ex : ∀ u₁ : U, ∃ v₀ : V, ∀ v : V, c u₁ v₀ ≤ c u₁ v := fun u₁ => by
    obtain ⟨v₀, -, hv₀⟩ := exists_min_image (univ : Finset V) (fun v => c u₁ v) univ_nonempty
    exact ⟨v₀, fun v => hv₀ v (mem_univ v)⟩
  choose vBest hvBest using hmin_ex
  let m : U → ℝ := fun u₁ => c u₁ (vBest u₁)
  let otherEnd : I × Bool → U := fun z => if z.2 then b z.1 else a z.1
  let hitEnd : I × Bool → U := fun z => if z.2 then a z.1 else b z.1
  let val : I × Bool → ℝ := fun z => 4 * P z.1 + 2 * m (otherEnd z)
  let fiber : U → Finset (I × Bool) := fun u =>
    univ.filter fun z => 0 < p z.1 ∧ hitEnd z = u
  have hR_ex : ∀ u : U,
      ∃ r : ℝ,
        (∀ z ∈ fiber u, r ≤ val z) ∧
        ((fiber u).Nonempty → ∃ z ∈ fiber u, r = val z) := by
    intro u
    by_cases hne : (fiber u).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := exists_min_image (fiber u) val hne
      exact ⟨val z₀, hmin, fun _ => ⟨z₀, hz₀, rfl⟩⟩
    · refine ⟨0, ?_, fun h => (hne h).elim⟩
      intro z hz
      exact (hne ⟨z, hz⟩).elim
  choose R hR_le hR_eq using hR_ex
  have hrow_fiber (u : U) :
      (∑ v : V, X u v) = ∑ z : I × Bool, if hitEnd z = u then p z.1 else 0 := by
    rw [hrow u]
    unfold expectedEndpoint endpointCount
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [hitEnd, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> ring
  have hfiber_ne (u : U) (hpos : 0 < ∑ v : V, X u v) : (fiber u).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : (∑ v : V, X u v) = 0 := by
      rw [hrow_fiber u]
      refine sum_eq_zero fun z _ => ?_
      by_cases hz : hitEnd z = u
      · have hnot : ¬ (0 < p z.1 ∧ hitEnd z = u) := by
          intro hmem
          have hmem' : z ∈ fiber u := mem_filter.mpr ⟨mem_univ z, hmem⟩
          simp [h] at hmem'
        have hle : p z.1 ≤ 0 := not_lt.mp fun hp => hnot ⟨hp, hz⟩
        have hpz : p z.1 = 0 := le_antisymm hle (hp0 z.1)
        simp [hz, hpz]
      · simp [hz]
    linarith
  have hstep1 (u : U) :
      (∑ v : V, X u v) * R u ≤ ∑ z : I × Bool, if hitEnd z = u then p z.1 * val z else 0 := by
    rw [hrow_fiber u, sum_mul]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : hitEnd z = u
    · simp only [hz, ite_true]
      rcases eq_or_lt_of_le (hp0 z.1) with hpz | hp_pos
      · simp [← hpz]
      · have hmem : z ∈ fiber u := mem_filter.mpr ⟨mem_univ z, hp_pos, hz⟩
        exact mul_le_mul_of_nonneg_left (hR_le u z hmem) (hp0 z.1)
    · simp [hz]
  have hsum_R :
      (∑ u : U, (∑ v : V, X u v) * R u) ≤ ∑ z : I × Bool, p z.1 * val z := by
    calc
      (∑ u : U, (∑ v : V, X u v) * R u)
          ≤ ∑ u : U, ∑ z : I × Bool, if hitEnd z = u then p z.1 * val z else 0 :=
            sum_le_sum fun u _ => hstep1 u
      _ = ∑ z : I × Bool, ∑ u : U, if hitEnd z = u then p z.1 * val z else 0 := sum_comm
      _ = ∑ z : I × Bool, p z.1 * val z := by
            refine sum_congr rfl fun z _ => ?_
            simp
  have hother :
      (∑ i : I, p i * (m (a i) + m (b i))) = ∑ u : U, expectedEndpoint p a b u * m u := by
    unfold expectedEndpoint endpointCount
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_add, mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul,
      sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hexpand :
      (∑ z : I × Bool, p z.1 * val z) =
        8 * (∑ i, p i * P i) + 2 * (∑ u : U, expectedEndpoint p a b u * m u) := by
    calc
      (∑ z : I × Bool, p z.1 * val z)
          = ∑ i : I, (p i * (4 * P i + 2 * m (b i)) + p i * (4 * P i + 2 * m (a i))) := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun i _ => ?_
            rw [Fintype.sum_bool]
            simp [val, otherEnd]
      _ = ∑ i : I, (8 * (p i * P i) + 2 * (p i * (m (a i) + m (b i)))) := by
            refine sum_congr rfl fun i _ => by ring
      _ = 8 * (∑ i : I, p i * P i) + 2 * (∑ i : I, p i * (m (a i) + m (b i))) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 8 * (∑ i : I, p i * P i) + 2 * (∑ u : U, expectedEndpoint p a b u * m u) := by
            rw [hother]
  have hm_bound :
      (∑ u : U, expectedEndpoint p a b u * m u) ≤ ∑ u : U, ∑ v : V, X u v * c u v := by
    refine sum_le_sum fun u _ => ?_
    rw [← hrow u, sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hvBest u v) (hX0 u v)
  refine ⟨R, ?_, ?_⟩
  · intro u hpos
    obtain ⟨z, hz, hRz⟩ := hR_eq u (hfiber_ne u hpos)
    obtain ⟨-, hp_pos, hhit⟩ := mem_filter.mp hz
    refine ⟨z.1, otherEnd z, vBest (otherEnd z), hp_pos, ?_, hRz⟩
    cases hb : z.2
    · left
      simp [otherEnd, hitEnd, hb] at hhit ⊢
      exact hhit.symm
    · right
      simp [otherEnd, hitEnd, hb] at hhit ⊢
      exact hhit.symm
  · linarith [hsum_R, hexpand, hm_bound]

/-- Show that `L` is not more than `4 / 3` of the two internal sums plus the table sum.
For each positive pair and each local endpoint sequence, `3 * L` is not more than the local sum.
The row sums and column sums of `X` are equal to `expectedEndpoint p a b` and `expectedEndpoint q d e`. -/
theorem shore_average {U V : Type} {I J : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (P : I → ℝ) (Q : J → ℝ)
    (a b : I → U) (d e : J → V)
    (X : U → V → ℝ) (c : U → V → ℝ) (L : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hX0 : ∀ u v, 0 ≤ X u v)
    (hrow : ∀ u : U, (∑ v : V, X u v) = expectedEndpoint p a b u)
    (hcol : ∀ v : V, (∑ u : U, X u v) = expectedEndpoint q d e v)
    (hbound : ∀ i j, 0 < p i → 0 < q j →
      ∀ u₁ u₂ v₁ v₂,
        ((u₁ = a i ∧ u₂ = b i) ∨ (u₁ = b i ∧ u₂ = a i)) →
        ((v₁ = d j ∧ v₂ = e j) ∨ (v₁ = e j ∧ v₂ = d j)) →
        ∀ u₃ v₀,
          3 * L ≤ 4 * (P i + Q j) + 2 * (c u₁ v₀ + c u₂ v₁ + c u₃ v₂)) :
    L ≤ (4 / 3 : ℝ) * ((∑ i, p i * P i) + (∑ j, q j * Q j)) +
      ∑ u : U, ∑ v : V, X u v * c u v := by
  have hU_ne : Nonempty U := by
    obtain ⟨i₀⟩ := nonempty_of_sum_eq_one hp1
    exact ⟨a i₀⟩
  have hV_ne : Nonempty V := by
    obtain ⟨j₀⟩ := nonempty_of_sum_eq_one hq1
    exact ⟨d j₀⟩
  obtain ⟨R, hR_wit, hR_sum⟩ := shore_min_bound hV_ne p P a b X c hp0 hX0 hrow
  obtain ⟨S, hS_wit, hS_sum⟩ := shore_min_bound hU_ne q Q d e
    (fun v u => X u v) (fun v u => c u v) hq0 (fun v u => hX0 u v) hcol
  have hS_sum' :
      (∑ v : V, (∑ u : U, X u v) * S v) ≤
        8 * (∑ j, q j * Q j) + 2 * (∑ u : U, ∑ v : V, X u v * c u v) := by
    simpa only [sum_comm (s := (univ : Finset V)) (t := (univ : Finset U))] using hS_sum
  have hpt (u : U) (v : V) :
      X u v * (3 * L) ≤ X u v * (R u + 2 * c u v + S v) := by
    rcases eq_or_lt_of_le (hX0 u v) with hXzero | hXpos
    · simp [← hXzero]
    · have hrow_pos : 0 < ∑ v' : V, X u v' :=
        lt_of_lt_of_le hXpos (single_le_sum (fun v' _ => hX0 u v') (mem_univ v))
      have hcol_pos : 0 < ∑ u' : U, X u' v :=
        lt_of_lt_of_le hXpos (single_le_sum (fun u' _ => hX0 u' v) (mem_univ u))
      obtain ⟨i, u₁, v₀, hp_pos, hu_orient, hRu⟩ := hR_wit u hrow_pos
      obtain ⟨j, v₂, u₃, hq_pos, hv_orient, hSv⟩ := hS_wit v hcol_pos
      have hv_orient' : (v = d j ∧ v₂ = e j) ∨ (v = e j ∧ v₂ = d j) := by
        rcases hv_orient with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      have h3L := hbound i j hp_pos hq_pos u₁ u v v₂ hu_orient hv_orient' u₃ v₀
      have hle : 3 * L ≤ R u + 2 * c u v + S v := by
        rw [hRu, hSv]
        linarith
      exact mul_le_mul_of_nonneg_left hle (hX0 u v)
  have hsum_pt :
      (∑ u : U, ∑ v : V, X u v * (3 * L)) ≤
        ∑ u : U, ∑ v : V, X u v * (R u + 2 * c u v + S v) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => hpt u v
  have htotal : (∑ u : U, ∑ v : V, X u v) = 2 := by
    simp_rw [hrow]
    exact sum_expectedEndpoint hp1 a b
  have hlhs : (∑ u : U, ∑ v : V, X u v * (3 * L)) = 6 * L := by
    simp_rw [← sum_mul, htotal]
    ring
  have hrhs :
      (∑ u : U, ∑ v : V, X u v * (R u + 2 * c u v + S v)) =
        (∑ u : U, (∑ v : V, X u v) * R u) +
        2 * (∑ u : U, ∑ v : V, X u v * c u v) +
        (∑ v : V, (∑ u : U, X u v) * S v) := by
    have hS_term :
        (∑ u : U, ∑ v : V, X u v * S v) = ∑ v : V, (∑ u : U, X u v) * S v := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => (sum_mul _ _ _).symm
    calc
      (∑ u : U, ∑ v : V, X u v * (R u + 2 * c u v + S v))
          = ∑ u : U, ∑ v : V, (X u v * R u + 2 * (X u v * c u v) + X u v * S v) := by
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = (∑ u : U, ∑ v : V, X u v * R u) +
          (∑ u : U, ∑ v : V, 2 * (X u v * c u v)) +
          (∑ u : U, ∑ v : V, X u v * S v) := by
            simp_rw [sum_add_distrib]
      _ = (∑ u : U, (∑ v : V, X u v) * R u) +
          2 * (∑ u : U, ∑ v : V, X u v * c u v) +
          (∑ v : V, (∑ u : U, X u v) * S v) := by
            rw [hS_term]
            simp_rw [← sum_mul, ← mul_sum]
  linarith [hsum_pt, hlhs, hrhs, hR_sum, hS_sum']

#print axioms shore_average

end
end RailBridge
