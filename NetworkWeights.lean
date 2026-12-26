import CurrentNetwork
import JoinTests

/-!
# Bounded integer weights in a test with positive factors

The exponent can lose one unit for each vertex and each edge.
For a fixed gap, first select a price scale. Then make the penalty for
a violation large at that scale.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open Layers SharedJoins FractionalCuts

/-- Fix the expansion factor first. The alphabet and the price range can then stay fixed as the order grows. -/
def NetworkBound (d : ℕ) : Prop :=
  ∀ K t : ℕ, 2 ≤ t → ∃ (s : ℕ) (_ : NeZero (2*s)), t ≤ s ∧ ∃ N : ℕ,
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      3 ≤ Fintype.card V → N ≤ Fintype.card V →
      ∀ (g : E → V × V),
        Function.Injective (fun e => s((g e).1,(g e).2)) →
        (∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) →
        (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
        (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) →
        Expands g K →
      ∀ w : E → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ s) →
        (2*(s:ℝ))⁻¹ ^ (Fintype.card V + 4 * ∑ e, w e) ≤ network g d s w (2*(s:ℝ))⁻¹

variable {d s : ℕ}

/-- In the forward direction take any scale and all orders at least that scale. -/
theorem networks_of_paths (hd : 0 < d) (H : PathTest (4/3) d) : NetworkBound d := by
  intro _ t ht
  haveI : NeZero (2*t) := ⟨by omega⟩
  refine ⟨t,inferInstance,le_rfl,t,?_⟩
  intro V E _ _ _ _ hv hn g hi hz hr hc _ w _
  obtain ⟨hconn,r,hb⟩ := graph_budget hd H hv hi hz hr hc
  exact network_of_tours hd hn r hconn hb w

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem edge_count (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) :
    Fintype.card E = d * Fintype.card V := by
  have h := hr (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,one_add_one_eq_two] at h
  rw [mul_comm (Fintype.card E),mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

omit [DecidableEq E] in
theorem rounded_energy (g : E → V × V) (d : ℕ) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (hb : ∀ e, c e ≤ 1) (hks : k < s)
    (ht : ∀ w : E → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ s) →
      ∃ z : E → ZMod (2*s), energy g d w z ≤ Fintype.card V + 4 * (∑ e, w e) + Fintype.card E) :
    ∃ z : E → ZMod (2*s),
      s * (defects g z : ℝ) + 3 * (d:ℝ) * k * (∑ e, (copies (z e) : ℝ) * c e) ≤
        4 * (k:ℝ) * (∑ e, c e) + Fintype.card V + 5 * Fintype.card E := by
  let w (e : E) := ⌊(k:ℝ) * c e⌋₊ + 1
  have hw (e : E) : 1 ≤ w e ∧ w e ≤ s := by
    have h : (k:ℝ) * c e ≤ k := mul_le_of_le_one_right (by positivity) (hb _)
    have h' := (Nat.floor_le (mul_nonneg (by positivity) (hc e))).trans h
    have h'' : ⌊(k:ℝ) * c e⌋₊ ≤ k := by exact_mod_cast h'
    unfold w
    omega
  obtain ⟨z,hz⟩ := ht w hw
  have hp : (s:ℝ) * defects g z + 3 * (d:ℝ) * (∑ e, (copies (z e) : ℝ) * w e) ≤
      Fintype.card V + 4 * (∑ e, (w e:ℝ)) + Fintype.card E := by
    unfold energy at hz
    exact_mod_cast hz
  have hu : (∑ e, (w e : ℝ)) ≤ (k:ℝ) * (∑ e, c e) + Fintype.card E := by
    have h (e) : (w e : ℝ) ≤ (k:ℝ) * c e + 1 := by
      simp only [w,Nat.cast_add,Nat.cast_one]
      exact add_le_add_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hc e))) _
    simpa [sum_add_distrib,← mul_sum] using sum_le_sum (s := univ) (fun e _ => h e)
  have hl : (k:ℝ) * (∑ e, (copies (z e) : ℝ) * c e) ≤ (∑ e, (copies (z e) : ℝ) * w e) := by
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [w] using (Nat.lt_floor_add_one ((k:ℝ) * c e)).le
  refine ⟨z,?_⟩
  linarith only [hu,hp,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 3 * (d:ℝ))]

#print axioms networks_of_paths
#print axioms rounded_energy

end
end RailBridge.Residues
