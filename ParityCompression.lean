import ParityMetric
import RouteCounts
import ParityTour

/-!
# Compression of a tour to a connected even graph

Route the tour through a shortest binary chain for each arc. Keep one copy
of every edge with odd multiplicity. Keep two copies of each edge of
positive even multiplicity. The resulting graph is connected and even.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

/-- Use the same routes for a fractional solution and for integral tours. -/
theorem compress_routes {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : E → V × V) (r : V)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {c : V → V → ℝ}
    (hroute : ∀ u v, ∃ P : E → ZMod 2,
      (∀ f : V → ZMod 2,
        (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v) ∧
      (∑ e, (P e).val * w e) = c u v) :
    ∀ l, IsTour r l → ∃ S F : Finset E,
      (∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = 0) ∧
      Connected g (S ∪ F) ∧
      (∑ e ∈ S, w e) + 2 * (∑ e ∈ F, w e) ≤ pathCost c r l r := by
  intro l ht
  obtain ⟨σ, hspan, horder⟩ := RailBridge.Subdivision.tour_order ht
  choose P hP hPcost using fun x ↦ hroute x (σ x)
  let m : E → ℕ := fun e ↦ ∑ x, (P x e).val
  let S := univ.filter fun e ↦ Odd (m e)
  let F := univ.filter fun e ↦ 2 ≤ m e ∧ ¬ Odd (m e)
  have hmcast (e : E) : (m e : ZMod 2) = ∑ x, P x e := by
    simp only [m, Nat.cast_sum, ZMod.natCast_zmod_val]
  have hSmem (e : E) : e ∈ S ↔ Odd (m e) := by simp [S]
  have hFmem (e : E) : e ∈ F ↔ 2 ≤ m e ∧ ¬ Odd (m e) := by simp [F]
  have hpositive (x : V) (e : E) (hPe : P x e ≠ 0) : 0 < m e := by
    have hle : (P x e).val ≤ m e := by
      apply single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
    exact (ZMod.val_pos.mpr hPe).trans_le hle
  have hsupport (e : E) (he : 0 < m e) : e ∈ S ∪ F := by
    by_cases ho : Odd (m e)
    · exact mem_union_left _ (hSmem e |>.2 ho)
    · have hev : Even (m e) := Nat.not_odd_iff_even.mp ho
      have hm : 2 ≤ m e := by
        rw [Nat.even_iff] at hev
        omega
      exact mem_union_right _ ((hFmem e).2 ⟨hm, ho⟩)
  have hconn : Connected g (S ∪ F) := by
    intro b hb u v
    let q : V → ZMod 2 := fun z ↦ if b z then 1 else 0
    have hq (x : V) : q x = q (σ x) := by
      have hz := hP x q
      have hzero : (∑ e, P x e * (q (g e).1 + q (g e).2)) = 0 := by
        apply sum_eq_zero
        intro e _
        by_cases hPe : P x e = 0
        · simp [hPe]
        · have he := hsupport e (hpositive x e hPe)
          have hb' := hb e he
          simp only [q]
          rw [hb', zmod_two_double, mul_zero]
      rw [hzero] at hz
      cases hx : b x <;> cases hy : b (σ x) <;> simp [q, hx, hy] at hz ⊢
    have hquv := hspan q hq u v
    cases hu : b u <;> cases hv : b v <;> simp [q, hu, hv] at hquv ⊢
  have hclosed (f : V → ZMod 2) :
      (∑ e ∈ S, (f (g e).1 + f (g e).2)) = 0 := by
    have hindicator (e : E) :
        (if e ∈ S then (1 : ZMod 2) else 0) = (m e : ZMod 2) := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast]
      by_cases he : e ∈ S
      · rw [if_pos he]
        simp only [ZMod.val_one]
        exact (Nat.odd_iff.mp ((hSmem e).mp he)).symm
      · rw [if_neg he]
        simp only [ZMod.val_zero]
        exact (Nat.even_iff.mp
          (Nat.not_odd_iff_even.mp (not_congr (hSmem e) |>.mp he))).symm
    calc
      (∑ e ∈ S, (f (g e).1 + f (g e).2)) =
          ∑ e, (if e ∈ S then (1 : ZMod 2) else 0) *
            (f (g e).1 + f (g e).2) := by simp [apply_ite]
      _ = ∑ e, (m e : ZMod 2) * (f (g e).1 + f (g e).2) := by
        apply sum_congr rfl
        intro e _
        rw [hindicator]
      _ = ∑ e, (∑ x, P x e) * (f (g e).1 + f (g e).2) := by
        simp_rw [hmcast]
      _ = ∑ x, ∑ e, P x e * (f (g e).1 + f (g e).2) := by
        simp_rw [sum_mul]
        rw [sum_comm]
      _ = ∑ x, (f x + f (σ x)) := by
        apply sum_congr rfl
        intro x _
        exact hP x f
      _ = 0 := by
        rw [sum_add_distrib, Equiv.sum_comp]
        exact zmod_two_double (∑ x, f x)
  have hcost : (∑ e ∈ S, w e) + 2 * (∑ e ∈ F, w e) ≤ pathCost c r l r := by
    calc
      (∑ e ∈ S, w e) + 2 * (∑ e ∈ F, w e) ≤
          ∑ e, (m e : ℝ) * w e := by
        change (∑ e ∈ univ.filter (fun e ↦ Odd (m e)), w e) +
          2 * (∑ e ∈ univ.filter (fun e ↦ 2 ≤ m e ∧ ¬ Odd (m e)), w e) ≤ _
        rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun e _ ↦ ?_
        by_cases hs : Odd (m e)
        · simp only [hs, not_true_eq_false, and_false, if_true, if_false, mul_zero, add_zero]
          have hm : 1 ≤ m e := by rw [Nat.odd_iff] at hs; omega
          exact le_mul_of_one_le_left (hw e) (by exact_mod_cast hm)
        · simp only [hs, not_false_eq_true, and_true, if_false, zero_add]
          split
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ m e from ‹_›)) (hw e)
          · rw [mul_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (hw e)
      _ = ∑ x, ∑ e, (P x e).val * w e := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [← sum_mul, ← Nat.cast_sum]
      _ = ∑ x, c x (σ x) := by
        apply sum_congr rfl
        intro x _
        exact hPcost x
      _ = pathCost c r l r := (horder c).symm
  exact ⟨S, F, hclosed, hconn, hcost⟩

theorem parity_compression {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : E → V × V) (h : Connected g univ)
    (r : V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ c : V → V → ℝ,
      (∀ u v, c u v = c v u) ∧
      (∀ u, c u u = 0) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ e, c (g e).1 (g e).2 ≤ w e) ∧
      ∀ l, IsTour r l → ∃ S F : Finset E,
        (∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = 0) ∧
        Connected g (S ∪ F) ∧
        (∑ e ∈ S, w e) + 2 * (∑ e ∈ F, w e) ≤ pathCost c r l r := by
  obtain ⟨c, hsymm, hdiag, hnonneg, htri, hedge, hroute⟩ := parity_metric g h w hw
  exact ⟨c, hsymm, hdiag, hnonneg, htri, hedge, compress_routes g r w hw hroute⟩

/-- An integer count on each edge gives a tour if the counts give connectivity and even degree. -/
theorem counted_tour {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]
    (ends : E → V × V) (N : E → ℕ)
    (hp : ∀ f : V → ZMod 2, ∑ a, (N a : ZMod 2) *
      (f (ends a).1 + f (ends a).2) = 0)
    (hc : ∀ g : V → Bool,
      (∀ a, 0 < N a → g (ends a).1 = g (ends a).2) → ∀ i j, g i = g j)
    (u : V) :
    ∃ l, IsTour u l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c u l u ≤ ∑ a, (N a : ℝ) * c (ends a).1 (ends a).2 := by
  classical
  let P := Σ a, Fin (N a)
  have hparity : ∀ f : V → ZMod 2,
      (∑ p : P, (f (ends p.1).1 + f (ends p.1).2)) = 0 := by
    intro f
    rw [Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hp f
  have hconn : ∀ g : V → Bool,
      (∀ p : P, g (ends p.1).1 = g (ends p.1).2) → ∀ i j, g i = g j := by
    intro g hg
    exact hc g fun a hpos => hg ⟨a, ⟨0, hpos⟩⟩
  obtain ⟨l, hl, hcost⟩ := parity_tour u (fun p : P => ends p.1) hparity hconn
  refine ⟨l, hl, fun c hsym hzero htri => (hcost c hsym hzero htri).trans_eq ?_⟩
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

#print axioms counted_tour
#print axioms parity_compression

end
end RailBridge
