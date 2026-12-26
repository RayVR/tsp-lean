import NetworkTours

/-!
# Asymptotic tour bounds on expanders

The expansion rate and the accuracy can each be arbitrarily small.
No uniform order threshold across either parameter is necessary.
At any fixed price scale, a small relative error costs at most half a unit per city.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

open SharedJoins Residues
variable {d : ℕ}

/-- Fix a lower bound 1/K on edge expansion. An arbitrarily small
additive error in the ratio is sufficient at large orders. -/
def ExpanderTest (d : ℕ) : Prop :=
  ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ (V E : Type) [Fintype V] [Fintype E], 3 ≤ Fintype.card V → N ≤ Fintype.card V →
    ∀ (g : E → V × V),
      Function.Injective (fun e => s((g e).1,(g e).2)) →
      (∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) →
      (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
      (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) →
      Expands g K → ∃ r, TourBudget g r (fun _ => (4/3 + ε) * (1/d))

theorem expanders_of_paths (hd : 0 < d) (h : PathTest (4/3) d) : ExpanderTest d := by
  intro K ε hε
  refine ⟨0,?_⟩
  intro V E _ _ hn _ g hi hz hr hc _
  obtain ⟨_,r,ht⟩ := graph_budget hd h hn hi hz hr hc
  refine ⟨r,?_⟩
  intro c cs cd cn ct
  obtain ⟨l,hl,hcost⟩ := ht c cs cd cn ct
  refine ⟨l,hl,hcost.trans (sum_le_sum ?_)⟩
  intro e _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hε.le) (by positivity)) (cn _ _)

private theorem current_margin {s d n P H : ℝ} (hs : 0 < s) (hd : 0 < d) (hn : 2*s ≤ n)
    (hb : H ≤ s*(d*n)) (hp : P ≤ (4/3 + 1/(6*s*d)) * (1/d) * H) :
    s + 3*d*P ≤ n + 4*H := by
  have hh : 3*d*P ≤ 4*H + n/2 := by
    calc
      _ ≤ 3*d*((4/3 + 1/(6*s*d)) * (1/d) * H) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 4*H + H/(2*s*d) := by field_simp; ring
      _ ≤ 4*H + n/2 := by
        apply add_le_add_left
        rw [div_le_iff₀ (by positivity)]
        linarith only [hb]
  linarith only [hn,hh]

theorem networks_of_expanders (hd : 0 < d) (H : ExpanderTest d) : NetworkBound d := by
  intro K s hs
  have hs' : 0 < s := by omega
  haveI : NeZero (2*s) := ⟨by omega⟩
  obtain ⟨N,hN⟩ := H K (1/(6*(s:ℝ)*d)) (by positivity)
  refine ⟨s,inferInstance,le_rfl,N+2*s,?_⟩
  intro V E _ _ _ _ hn hv g hi hz hr hc hK w hw
  obtain ⟨r,ht⟩ := hN V E hn (by omega) g hi hz hr hc hK
  obtain ⟨z,hz,hp⟩ := current_of_tours (s := s) r (connected_of_cuts hd hc)
    (fun _ => by positivity) ht (fun e => (w e:ℝ)) (fun _ => by positivity)
  have hb : (∑ e, w e) ≤ s*(d*Fintype.card V) := by
    rw [← edge_count hr,mul_comm]
    simpa using sum_le_sum (s := univ) fun e _ => (hw e).2
  rw [← mul_sum] at hp
  have hh := current_margin (by positivity) (by positivity)
    (by exact_mod_cast (show 2*s ≤ Fintype.card V by omega) :
      2*(s:ℝ) ≤ Fintype.card V) (by exact_mod_cast hb) hp
  apply network_of_energy (z := z)
  unfold energy
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left s (one_defect hz)) _)
  rw [mul_one]
  exact_mod_cast hh

theorem paths_iff_expanders (hd : 2 ≤ d) : PathTest (4/3) d ↔ ExpanderTest d :=
  ⟨expanders_of_paths (by omega),fun h => paths_of_networks hd (networks_of_expanders (by omega) h)⟩

#print axioms paths_iff_expanders

end
end RailBridge.Layers

namespace SymmetricLimits
open RailBridge.Layers

theorem half_integral_iff_expanders : HalfIntegralBound ↔ ExpanderTest 2 :=
  half_integral_iff_paths.trans (paths_iff_expanders (by decide))

theorem four_thirds_iff_expanders (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → ExpanderTest d := by
  constructor
  · exact fun h d hd => expanders_of_paths (by omega) ((four_thirds_iff_paths b).mp h d hd)
  intro h
  exact (four_thirds_iff_paths (b+1)).mpr fun d hd => (paths_iff_expanders (by omega)).mpr
    (h d (by omega))

#print axioms half_integral_iff_expanders
#print axioms four_thirds_iff_expanders

end SymmetricLimits
