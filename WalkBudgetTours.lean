import MatchedTours
import ParityTour
import RailWalkBudget

/-!
# Tours from walk budgets

Each integer table defines a connected even multigraph. Metric shortcuts give
one tour for each table. The common edge budget gives the required average.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours RailBridge

noncomputable section

private theorem table_tour {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) (f : V → V → ℕ) (hf : ∀ u v, f u v = f v u)
    (hc : ∀ g, PathSubtour.Nonconstant g →
      2 ≤ railCut f g ∧ Even (railCut f g)) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∀ u, c u u = 0) → (∀ u v z, c u z ≤ c u v + c v z) →
      pathCost c r l r ≤ (1 / 2 : ℝ) * ∑ u, ∑ v, (f u v : ℝ) * c u v := by
  classical
  let q := Fintype.equivFin V
  let a := fun u v ↦ if q u < q v then f u v else 0
  let E := Σ u : V, Σ v : V, Fin (a u v)
  let ends := fun e : E ↦ (e.1, e.2.1)
  have ha (u v : V) : a u v + a v u = if u = v then 0 else f u v := by
    rcases lt_trichotomy (q u) (q v) with h | h | h
    · have hne : u ≠ v := fun huv ↦ (ne_of_lt h) (congrArg q huv)
      simp [a, h, not_lt.mpr h.le, hne]
    · have huv : u = v := q.injective h
      simp [huv, a]
    · have hne : u ≠ v := fun huv ↦ (ne_of_lt h) (congrArg q huv).symm
      simp [a, h, not_lt.mpr h.le, hf v u, hne]
  have hzero (g : V → Bool) (he : ∀ e, g (ends e).1 = g (ends e).2)
      (u v : V) (huv : g u ≠ g v) : f u v = 0 := by
    have hne : u ≠ v := fun h ↦ huv (congrArg g h)
    rcases lt_trichotomy (q u) (q v) with h | h | h
    · by_cases hn : f u v = 0
      · exact hn
      · have hp : 0 < f u v := Nat.pos_of_ne_zero hn
        let e : E := ⟨u, v, ⟨0, by simpa [a, h] using hp⟩⟩
        exact (huv (he e)).elim
    · exact (hne (q.injective h)).elim
    · by_cases hn : f u v = 0
      · exact hn
      · have hfv : f v u ≠ 0 := by simpa [hf v u] using hn
        have hp : 0 < f v u := Nat.pos_of_ne_zero hfv
        let e : E := ⟨v, u, ⟨0, by simpa [a, h] using hp⟩⟩
        exact (huv (he e).symm).elim
  have hconn (g : V → Bool) (he : ∀ e, g (ends e).1 = g (ends e).2) :
      ∀ u v, g u = g v := by
    intro u v
    by_contra huv
    have hz : railCut f g = 0 := by
      unfold railCut
      apply sum_eq_zero
      intro s hs
      apply sum_eq_zero
      intro t ht
      apply hzero g he s t
      have hgs : g s = true := (mem_filter.mp hs).2
      have hgt : g t = false := (mem_filter.mp ht).2
      simp [hgs, hgt]
    have hp := (hc g ⟨u, v, huv⟩).1
    omega
  have hrow (u : V) : Even (∑ v ∈ univ.filter (fun v ↦ v ≠ u), f u v) := by
    let g := fun v : V ↦ decide (v = u)
    obtain ⟨v, hv⟩ := exists_ne u
    have hnon : PathSubtour.Nonconstant g := ⟨u, v, by simp [g, hv]⟩
    have he := (hc g hnon).2
    have hcut : railCut f g = ∑ v ∈ univ.filter (fun v ↦ v ≠ u), f u v := by
      unfold railCut g
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      apply sum_eq_single u
      · intro b hb hbu
        simp only [mem_filter, mem_univ, true_and] at hb
        exact (hbu hb).elim
      · simp
    rw [hcut] at he
    exact he
  have heven (z : V → ZMod 2) :
      (∑ e : E, (z (ends e).1 + z (ends e).2)) = 0 := by
    have hcast (u : V) :
        ((∑ v ∈ univ.filter (fun v ↦ v ≠ u), f u v : ℕ) : ZMod 2) = 0 := by
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.mp (hrow u))
    simp only [E, ends, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add]
    have hswap :
        (∑ u, ∑ v, (a u v : ZMod 2) * z v) =
          ∑ u, ∑ v, (a v u : ZMod 2) * z u := by
      rw [sum_comm]
    calc
      (∑ u, ∑ v, (a u v : ZMod 2) * (z u + z v)) =
          (∑ u, ∑ v, (a u v : ZMod 2) * z u) +
            ∑ u, ∑ v, (a u v : ZMod 2) * z v := by
              simp only [mul_add, sum_add_distrib]
      _ = (∑ u, ∑ v, (a u v : ZMod 2) * z u) +
            ∑ u, ∑ v, (a v u : ZMod 2) * z u := by rw [hswap]
      _ =
          ∑ u, (∑ v, ((a u v + a v u : ℕ) : ZMod 2)) * z u := by
            rw [← sum_add_distrib]
            apply sum_congr rfl
            intro u _
            rw [← sum_add_distrib, sum_mul]
            apply sum_congr rfl
            intro v _
            push_cast
            ring
      _ = ∑ u, ((∑ v ∈ univ.filter (fun v ↦ v ≠ u), f u v : ℕ) : ZMod 2) * z u := by
            apply sum_congr rfl
            intro u _
            congr 1
            rw [Nat.cast_sum, sum_filter]
            apply sum_congr rfl
            intro v _
            rw [ha]
            by_cases h : u = v
            · simp [h]
            · simp [h, Ne.symm h]
      _ = 0 := by simp [hcast]
  obtain ⟨l, hl, hle⟩ := parity_tour r ends heven hconn
  refine ⟨l, hl, fun c hs h0 ht ↦ (hle c hs h0 ht).trans_eq ?_⟩
  simp only [E, ends, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hswap :
      (∑ u, ∑ v, (a v u : ℝ) * c u v) =
        ∑ u, ∑ v, (a u v : ℝ) * c u v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [hs]
  calc
    (∑ u, ∑ v, (a u v : ℝ) * c u v) =
        1 / 2 * ((∑ u, ∑ v, (a u v : ℝ) * c u v) +
          ∑ u, ∑ v, (a v u : ℝ) * c u v) := by rw [hswap]; ring
    _ = 1 / 2 * ∑ u, ∑ v, ((a u v + a v u : ℕ) : ℝ) * c u v := by
          congr 1
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro u _
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro v _
          push_cast
          ring
    _ = 1 / 2 * ∑ u, ∑ v, (f u v : ℝ) * c u v := by
          congr 1
          apply sum_congr rfl
          intro u _
          apply sum_congr rfl
          intro v _
          rw [ha]
          by_cases h : u = v
          · subst v
            simp [h0]
          · simp [h]

theorem WalkBudget.equalTours {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ} {k : ℕ}
    (hk : 0 < k) (hw : WalkBudget x k) : EqualTours r x k := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f, hf, hc, hb⟩ := hw
  choose l hl hcost using fun j ↦ table_tour r (f j) (hf j) (hc j)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨l, hl, fun _ ↦ by positivity, ?_, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  intro c hs h0 ht
  have hnonneg (u v : V) : 0 ≤ c u v := by
    linarith [ht u v u, ht u u u, hs u v]
  calc
    (∑ j, (1 / (3 * (k : ℝ))) * pathCost c r (l j) r) ≤
        ∑ j, (1 / (3 * (k : ℝ))) *
          ((1 / 2 : ℝ) * ∑ u, ∑ v, (f j u v : ℝ) * c u v) :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcost j c hs h0 ht) (by positivity)
    _ = (1 / (6 * (k : ℝ))) *
        ∑ u, ∑ v, ((∑ j, f j u v : ℕ) : ℝ) * c u v := by
      calc
        _ = ∑ j, (1 / (6 * (k : ℝ))) *
            (∑ u, ∑ v, (f j u v : ℝ) * c u v) := by
              apply sum_congr rfl
              intro j _
              ring
        _ = (1 / (6 * (k : ℝ))) *
            ∑ j, ∑ u, ∑ v, (f j u v : ℝ) * c u v := by rw [mul_sum]
        _ = (1 / (6 * (k : ℝ))) *
            ∑ u, ∑ v, ∑ j, (f j u v : ℝ) * c u v := by
              congr 1
              rw [sum_comm]
              apply sum_congr rfl
              intro u _
              rw [sum_comm]
        _ = _ := by
              congr 1
              apply sum_congr rfl
              intro u _
              apply sum_congr rfl
              intro v _
              rw [← sum_mul, ← Nat.cast_sum]
    _ ≤ (1 / (6 * (k : ℝ))) *
        ∑ u, ∑ v, (4 * k * x u v) * c u v := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right (hb u v) (hnonneg u v)
    _ = 4 / 3 * objective c x := by
      have hcomm : (∑ u, ∑ v, x u v * c u v) = ∑ u, ∑ v, c u v * x u v := by
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        ring
      calc
        _ = (1 / (6 * (k : ℝ))) *
            (4 * k * ∑ u, ∑ v, x u v * c u v) := by
              congr 1
              rw [mul_sum]
              apply sum_congr rfl
              intro u _
              rw [mul_sum]
              apply sum_congr rfl
              intro v _
              ring
        _ = _ := by
              rw [hcomm]
              unfold objective
              field_simp
              ring

#print axioms WalkBudget.equalTours

end
end RailBridge.Subdivision
