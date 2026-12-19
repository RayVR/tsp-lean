import SquareWeights
import SubtourConnection

/-!
# Connections when some quotient cuts have low weight

A cut through a fiber has weight two or more.
For a union of fibers the deficit passes from the quotient to the cities.
-/

namespace FundamentalMatch

open Finset FractionalCuts

/-- Give each quotient vertex and each edge end a city in its fiber. -/
theorem fiber_deficit {I W F : Type} [Fintype I] [Fintype W] [Fintype F]
    {pi : W → F} (hs : Function.Surjective pi) (p : I → F × F)
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d)
    (hb : d * Fintype.card F + 2 * ∑ i, u i ≤ 2) :
    ∃ a : W → ℝ, (∀ w, 0 ≤ a w) ∧ (∑ w, a w ≤ 2) ∧
      ∀ g : F → Bool, (∃ j, g j = true) →
        d + (∑ i, if g (p i).1 ≠ g (p i).2 then u i else 0) ≤
        ∑ w ∈ univ.filter (fun w => g (pi w)), a w := by
  classical
  let r : F → W := Function.surjInv hs
  have hr : ∀ j, pi (r j) = j := Function.surjInv_eq hs
  let a : W → ℝ := fun w =>
    (∑ j : F, if w = r j then d else 0) +
      ∑ i : I, ((if w = r (p i).1 then u i else 0) +
        (if w = r (p i).2 then u i else 0))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro w
    refine add_nonneg (sum_nonneg fun j _ => ?_) (sum_nonneg fun i _ => add_nonneg ?_ ?_)
    · split_ifs <;> linarith
    · split_ifs <;> linarith [hu i]
    · split_ifs <;> linarith [hu i]
  · have hsum : ∑ w : W, a w = d * Fintype.card F + 2 * ∑ i : I, u i := by
      dsimp only [a]
      rw [sum_add_distrib]
      congr 1
      · rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
        ring
      · rw [sum_comm]
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← two_mul, mul_sum]
    linarith
  · intro g ⟨j₀, hj₀⟩
    let S : Finset W := univ.filter fun w => g (pi w)
    have hmem (j : F) : r j ∈ S ↔ g j = true := by
      simp [S, hr j]
    have hsum : ∑ w ∈ S, a w =
        (∑ j : F, if g j = true then d else 0) +
          ∑ i : I, ((if g (p i).1 = true then u i else 0) +
            (if g (p i).2 = true then u i else 0)) := by
      dsimp only [a]
      rw [sum_add_distrib]
      congr 1
      · rw [sum_comm]
        simp only [sum_ite_eq', hmem]
      · rw [sum_comm]
        simp only [sum_add_distrib, sum_ite_eq', hmem]
    rw [hsum]
    refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
    · have hle := single_le_sum (f := fun j : F => if g j = true then d else 0)
        (fun j _ => by dsimp only; split_ifs <;> linarith) (mem_univ j₀)
      simpa [hj₀] using hle
    · have hui := hu i
      rcases Bool.eq_false_or_eq_true (g (p i).1) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (g (p i).2) with h2 | h2 <;>
        simp [h1, h2]
      linarith

#print axioms fiber_deficit

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

omit [DecidableEq I] in
theorem square_connection [Nonempty W] (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1/2)
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d)
    (hbudget : d * Fintype.card F + 2 * ∑ i, u i ≤ 2)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      2 - d ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        then 2 * b i + u i else 0)
    (c : W → W → ℝ) (hp : ∀ p q, 0 ≤ c p q) :
    ∃ T : Finset (W × W), RailBridge.Connected id T ∧
      (∑ e ∈ T, c e.1 e.2) ≤ objective c (squareTable v M H L b) := by
  obtain ⟨a,ha,hbudget',hu'⟩ := fiber_deficit hs (squareEnds v pi) u hu d hd hbudget
  refine deficit_connection (squareTable v M H L b)
    (fun p q => table_nonneg (hb _) (by linarith [hb' (v.symm p).1]) p q)
    a hbudget' ?_ c hp
  intro S hS hSc
  rcases square_cut_cases hM hH hL hMi hHi he hc hcomm hv hw b hb hb' S with h | ⟨g,hg⟩
  · exact le_add_of_le_of_nonneg h (sum_nonneg fun w _ => ha w)
  obtain ⟨p,hp'⟩ := hS
  obtain ⟨q,hq⟩ := hSc
  have hx := (hg p).mpr hp'
  have hq' (eq : g (pi p) = g (pi q)) : False :=
    (mem_compl.mp hq) ((hg q).mp (eq.symm.trans hx))
  have hcost := hcut g ⟨pi p,pi q,hq'⟩
  have htotal := hu' g ⟨pi p,hx⟩
  have heq : S = univ.filter fun p => g (pi p) := by ext; simp [hg]
  rw [heq,square_outer_cut hMi hHi hv hw]
  rw [← sum_filter, sum_add_distrib] at hcost
  rw [← sum_filter] at htotal ⊢
  linarith

#print axioms square_connection

end FundamentalMatch
