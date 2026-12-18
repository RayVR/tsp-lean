import TourExterior
import TourSymmetry
import TripleBoundary
import ShrinkTriples

/-!
# Expansion of one marker into a path

Keep one city at the second marker. Replace the first marker by a path
through the other cities on the shore. The mean of their permutations
makes their shares of each boundary column equal.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A designated city keeps half of each column of the boundary.
The other cities divide the other half into equal parts. -/
theorem lift_one_marker (r : V) (S : Finset V) (hs : 3 ≤ S.card)
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = y a b)
    (hhalf : ∀ b : {v // v ∉ S}, x (.inl 1) (.inr b) = (∑ i ∈ S, y i b) / 2)
    (v : V) (hv : v ∈ S) :
    ∃ z ∈ convexHull ℝ (points r),
      (∀ a ∉ S, ∀ b ∉ S, z a b = y a b) ∧
      (∀ a ∈ S, ∀ b ∉ S, z a b = (∑ i ∈ S, y i b) *
        (if v = a then 1/2 else 1 / (2 * ((S.card : ℝ)-1)))) ∧
      (∀ a ∈ S.erase v, ∀ b ∈ S.erase v, ∀ c, c ≠ a → c ≠ b → z a c = z b c) := by
  obtain ⟨w,hw,hext,hvext⟩ := lift_exterior r S hs v hv hx
  obtain ⟨z,hz,houtside,hsym⟩ := symmetric_shore_average r (S.erase v) hw
  have hn {a : V} (ha : a ∉ S) : a ∉ S.erase v :=
    fun h => ha (mem_erase.mp h).2
  have hout : ∀ a ∉ S, ∀ b ∉ S, z a b = y a b := by
    intro a ha b hb
    exact (houtside a (hn ha) b (hn hb)).trans
      ((hext ⟨a,ha⟩ ⟨b,hb⟩).trans (he _ _))
  refine ⟨z,hz,hout,?_,hsym⟩
  intro a ha b hb
  have hvb : z v b = (∑ i ∈ S, y i b) / 2 :=
    (houtside v (not_mem_erase _ _) b (hn hb)).trans
      ((hvext ⟨b,hb⟩).trans (hhalf _))
  split_ifs with h
  · subst a
    rw [hvb]
    ring
  have hconst (i : V) (hi : i ∈ S.erase v) : z i b = z a b :=
    hsym i hi a (mem_erase.mpr ⟨Ne.symm h,ha⟩) b
      (fun e => hb (e.symm ▸ (mem_erase.mp hi).2)) (fun e => hb (e.symm ▸ ha))
  have hsum := boundary_column_eq S (hull_feasible hz) hy hout hb
  rw [← add_sum_erase _ _ hv,hvb,sum_congr rfl hconst,sum_const,
    nsmul_eq_mul,card_erase_of_mem hv,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] at hsum
  have hpos : 0 < (S.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < S.card by omega))
  field_simp
  linarith

/-- Select the probability of the city at the single marker.
The row bound makes each probability nonnegative. -/
theorem boundary_probabilities (S : Finset V) (hs : 3 ≤ S.card)
    (y : V → V → ℝ) (hD : 0 < cutWeight y S)
    (hmin : ∀ v ∈ S, cutWeight y S ≤ 2 * ((S.card : ℝ) - 1) * ∑ b ∈ Sᶜ, y v b)
    (hrank : ∀ a ∈ S, ∀ b ∉ S, cutWeight y S * y a b =
      (∑ j ∈ Sᶜ, y a j) * (∑ i ∈ S, y i b)) :
    ∃ w : V → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i) = 1 ∧
      ∀ a ∈ S, ∀ b ∉ S, (∑ v ∈ S, w v * ((∑ i ∈ S, y i b) *
        (if v = a then 1/2 else 1 / (2 * ((S.card : ℝ)-1))))) = y a b := by
  let N : ℝ := S.card
  let D := cutWeight y S
  let d := fun a => ∑ b ∈ Sᶜ, y a b
  have hd : (∑ v ∈ S, d v) = D := rfl
  have hn : (3:ℝ) ≤ N := by unfold N; exact_mod_cast hs
  have hn1 : 0 < N-1 := by linarith
  have hn2 : 0 < N-2 := by linarith
  change 0 < D at hD
  let w := fun a => (2 * (N-1) * d a - D) / ((N-2) * D)
  have hsum : (∑ i ∈ S, w i) = 1 := by
    simp only [w,← sum_div,sum_sub_distrib,← mul_sum,hd,sum_const,nsmul_eq_mul]
    change (2 * (N-1) * D - N * D) / ((N-2)*D) = 1
    field_simp
    ring
  refine ⟨w,fun i hi => div_nonneg (sub_nonneg.mpr (hmin i hi)) (by positivity),hsum,?_⟩
  intro a ha b hb
  let B := ∑ i ∈ S, y i b
  have e (v : V) : w v * (B * (if v = a then 1/2 else 1 / (2 * (N-1)))) =
      w v * (B / (2*(N-1))) + if v = a then w a * B * (N-2) / (2*(N-1)) else 0 := by
    split_ifs with he
    · subst v
      field_simp
      ring
    ring
  rw [sum_congr rfl (fun v _ => e v),sum_add_distrib,← sum_mul,hsum,
    sum_ite_eq',if_pos ha]
  have he : D * y a b = d a * B := hrank a ha b hb
  have hy : y a b = d a * B / D := (eq_div_iff hD.ne').mpr (by rw [mul_comm]; exact he)
  rw [hy]
  unfold w
  field_simp
  ring

#print axioms lift_one_marker
#print axioms boundary_probabilities
end
end FractionalCuts
