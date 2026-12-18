import PortCycle
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Subdivision of the port cycle

Give each edge of the port graph a center. All centers must occur.
Use the mean of the cyclic permutations of the centers.
-/

namespace RailBridge.Join

open Finset

noncomputable section

private theorem center_choice {D : Type} [Fintype D] {h : ℕ} [NeZero h]
    (hcard : h ≤ Fintype.card D) (w : D → Fin h → ℝ) :
    ∃ a : D → Fin h, Function.Surjective a ∧
      h * (∑ i, w i (a i)) ≤ ∑ i, ∑ u, w i u := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h) ≤ Fintype.card D by simpa using hcard)
  let p := Function.invFun e
  have hp : Function.Surjective p := Function.invFun_surjective e.injective
  let F := fun q : Fin h => ∑ i, w i (q + p i)
  obtain ⟨r, _, hr⟩ := exists_min_image univ F univ_nonempty
  refine ⟨fun i => r + p i, (Equiv.addLeft r).surjective.comp hp, ?_⟩
  calc
    _ = ∑ _ : Fin h, F r := by simp [F]
    _ ≤ ∑ q, F q := sum_le_sum fun q hq => hr q hq
    _ = _ := by
      unfold F
      rw [sum_comm]
      exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight (p i)) (w i)

/-- One choice of centers gives the cost bound for the specified set of odd ports. -/
theorem bipartite_local {h k : ℕ} [NeZero h] [NeZero k] (hk : h ≤ k)
    (c : (Fin h ⊕ Fin k) → (Fin h ⊕ Fin k) → ℝ) :
    local_bound Sum.inr c ((2 / h : ℝ) * ∑ u : Fin h, ∑ v : Fin k, c (.inl u) (.inr v)) := by
  classical
  intro M hM
  let z := fun v : Fin k => ∑ u : Fin h, c (.inl u) (.inr v)
  obtain ⟨D, hD, d, hcard, hc, hp, hle⟩ := port_cycle M hM z
  let w := fun (i : D) (u : Fin h) =>
    c (.inl u) (.inr (d i).1) + c (.inl u) (.inr (d i).2)
  obtain ⟨a, ha, hw⟩ := center_choice (h := h) (by rw [hcard, Fintype.card_fin]; exact hk) w
  let X := Fin h ⊕ Fin k
  let edges : Bool × D → X × X := fun y =>
    (.inl (a y.2), .inr (if y.1 then (d y.2).1 else (d y.2).2))
  refine ⟨Bool × D, inferInstance, edges, ?_, ?_, ?_⟩
  · intro f hf
    have h₁ (i : D) : f (.inl (a i)) = f (.inr (d i).1) := hf (true, i) (mem_univ _)
    have h₂ (i : D) : f (.inl (a i)) = f (.inr (d i).2) := hf (false, i) (mem_univ _)
    have hg (x y : Fin k) : f (.inr x) = f (.inr y) :=
      hc (fun u => f (.inr u)) (fun i _ => (h₁ i).symm.trans (h₂ i)) x y
    have hconst : ∀ x, f x = f (.inr 0) := by
      rintro (u|v)
      · obtain ⟨i, rfl⟩ := ha u
        exact (h₁ i).trans (hg _ _)
      · exact hg _ _
    exact fun x y => (hconst x).trans (hconst y).symm
  · intro f
    simp only [edges, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      if_false, if_true, ← sum_add_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans (hp fun x => f (.inr x))
    rw [add_add_add_comm, zmod_two_double, zero_add]
  · simp only [edges, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      if_false, if_true, ← sum_add_distrib]
    have hpos : 0 < (h : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ (h : ℝ)]
    refine hw.trans ?_
    simp only [w, sum_add_distrib]
    rw [sum_comm (f := fun u v => c (.inl u) (.inr v))]
    simpa only [sum_add_distrib] using hle

#print axioms bipartite_local

end
end RailBridge.Join
