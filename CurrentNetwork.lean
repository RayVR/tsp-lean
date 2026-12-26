import CurrentProjection

/-!
# Positive vertex and edge weights

A price table gives a product of local weights on each edge assignment.
The sum of all the products can certify a bound without a specified assignment.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {s d : ℕ} {w : E → ℕ}

def energy (g : E → V × V) (d : ℕ) (w : E → ℕ) (z : E → ZMod (2*s)) : ℕ :=
  s * defects g z + 3*d * ∑ e, copies (z e) * w e

/-- All factors are strictly positive. Each vertex factor uses only incident edges. -/
def network (g : E → V × V) (d s : ℕ) [NeZero (2*s)] (w : E → ℕ) (b : ℝ) : ℝ :=
  ∑ z : E → ZMod (2*s),
    (∏ v, if current g z v = 2 then 1 else b^s) *
    (∏ e, b^(3*d * (copies (z e) * w e)))

variable [NeZero (2*s)]

theorem network_eq (g : E → V × V) (d s : ℕ) [NeZero (2*s)] (w : E → ℕ) (b : ℝ) :
    network g d s w b = ∑ z : E → ZMod (2*s), b ^ energy g d w z := by
  unfold network
  refine sum_congr rfl fun z _ => ?_
  simp only [energy,defects,pow_add,mul_sum,← prod_pow_eq_pow_sum]
  congr 1
  apply prod_congr rfl
  intro v _
  split <;> simp

/-- Count the states on the edges. The loss in the exponent is at most one per edge. -/
theorem of_network {K : ℕ}
    (h : (2*(s:ℝ))⁻¹ ^ K ≤ network g d s w (2*(s:ℝ))⁻¹) :
    ∃ z : E → ZMod (2*s), energy g d w z ≤ K + Fintype.card E := by
  have hs : 1 < 2*(s:ℝ) := by exact_mod_cast (show 1 < 2*s by have := NeZero.pos (2*s); omega)
  let a := 2*(s:ℝ)
  have ha : 0 < a := zero_lt_one.trans hs
  rw [network_eq] at h
  obtain ⟨z,_,hz⟩ := exists_max_image univ
    (fun z : E → ZMod (2*s) => a⁻¹ ^ energy g d w z) univ_nonempty
  have hu : a⁻¹ ^ K ≤ a ^ Fintype.card E * a⁻¹ ^ energy g d w z := by
    refine h.trans ?_
    have he := sum_le_card_nsmul _ _ _ hz
    rw [card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_ofNat] at he
    exact he
  refine ⟨z,(pow_le_pow_iff_right₀ hs).mp ?_⟩
  rw [inv_pow,inv_pow] at hu
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm _ (a ^ K),← mul_assoc,← pow_add,
    ← div_eq_mul_inv,one_le_div (by positivity)] at hu
  exact hu

#print axioms network_eq
#print axioms of_network

omit [DecidableEq E] [NeZero (2*s)] in
theorem one_defect {z : E → ZMod (2*s)} {r : V} (hz : ∀ v, v ≠ r → current g z v = 2) :
    defects g z ≤ 1 := by
  unfold defects
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · split <;> decide
  exact fun _ _ h => if_pos (hz _ h)

/-- One assignment can supply the whole lower bound. -/
theorem network_of_energy {z : E → ZMod (2*s)}
    (he : energy g d w z ≤ Fintype.card V + 4 * ∑ e, w e) :
    (2*(s:ℝ))⁻¹ ^ (Fintype.card V + 4 * ∑ e, w e) ≤ network g d s w (2*(s:ℝ))⁻¹ := by
  have h₀ : 1 < 2*(s:ℝ) := by exact_mod_cast (show 1 < 2*s by have := NeZero.pos (2*s); omega)
  rw [network_eq]
  exact (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ h₀).le he).trans
    (single_le_sum (f := fun y : E → ZMod (2*s) => (2*(s:ℝ))⁻¹ ^ energy g d w y)
      (fun _ _ => by positivity) (mem_univ z))

/-- A single exceptional vertex costs at most s in the exponent. -/
theorem network_of_tours (hd : 0 < d) (hs : s ≤ Fintype.card V)
    (r : V) (hc : Connected g univ) (ht : TourBudget g r (fun _ => 4/3 * (1/d))) (w : E → ℕ) :
    (2*(s:ℝ))⁻¹ ^ (Fintype.card V + 4 * ∑ e, w e) ≤ network g d s w (2*(s:ℝ))⁻¹ := by
  obtain ⟨z,hz,hp⟩ := current_of_tours (s := s) r hc (fun _ => by positivity) ht
    (fun e => (w e:ℝ)) (fun _ => by positivity)
  have hcost : 3*d * (∑ e, copies (z e) * w e) ≤ 4 * ∑ e, w e := by
    rw [← mul_sum] at hp
    have h : (3:ℝ)*d * (∑ e, (copies (z e) : ℝ) * w e) ≤ 4 * ∑ e, (w e : ℝ) := by
      field_simp at hp
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hp
    exact_mod_cast h
  have he : energy g d w z ≤ Fintype.card V + 4 * ∑ e, w e := by
    refine Nat.add_le_add ?_ hcost
    exact (Nat.mul_le_mul_left s (one_defect hz)).trans (by simpa)
  exact network_of_energy he

#print axioms network_of_tours

end
end RailBridge.Residues
