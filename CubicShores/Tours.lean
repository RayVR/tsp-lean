import CubicShores.Rotate
import ParityCompression
import RegularGraphPoint

/-!
# A strict tour bound for the cubic point

On 2k vertices use 9k tours. One list works for all metrics.
-/

namespace CubicShores
open Finset RailBridge TSPRealTours FractionalCuts
open Hexagon (Wiring Walk)

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] {w : Wiring V E}

omit [DecidableEq E] in
theorem shortcut (u : V) {m : E → ℕ} (hm : Walk w m) :
    ∃ l, IsTour u l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c u l u ≤ ∑ e, (m e : ℝ) * c (w.ends e).1 (w.ends e).2 := by
  refine counted_tour w.ends m ?_ hm.connected u
  intro f
  have h := w.slot_sum (fun v j => (m (w.edge v j) : ZMod 2) * f v)
  have hv (v : V) : (∑ j, (m (w.edge v j) : ZMod 2) * f v) = 0 := by
    rw [← sum_mul,← Nat.cast_sum,ZMod.eq_zero_iff_even.mpr (hm.even v),zero_mul]
  simp only [hv,sum_const_zero,Fintype.sum_bool,w.port_edge,← mul_add] at h
  simpa only [Hexagon.Wiring.ends,add_comm] using h.symm

theorem strict_tours {z : V → Bool} (hz : Bipartite w z) (hn : Noncrossing w)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (h : Fintype.card V = 2 * k) (hk : 3 ≤ k) (u : V) :
    SubtourFeasible (graphPoint 3 w.ends) ∧
    ∃ l : Fin k × Fin 3 × Fin 3 → List V, (∀ j, IsTour u (l j)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ j, pathCost c u (l j) u) / (9 * (k : ℝ)) ≤
        (4/3 - 1 / (k : ℝ)) * objective c (graphPoint 3 w.ends) := by
  obtain ⟨m,hw,hb⟩ := strict_walks hz hn hc h hk
  choose l hl hcost using fun j => shortcut u (hw j)
  refine ⟨graphPoint_feasible 3 (by decide) w.ends w.distinct w.regular hc,l,hl,?_⟩
  intro c cs cz ct
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht := sum_le_sum (s := univ) (fun j _ => hcost j c cs cz ct)
  rw [sum_comm] at ht
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 9 * k),graphPoint_cost _ _ _ cs]
  refine ht.trans ?_
  calc
    _ ≤ ∑ e, (8 * (k : ℝ) - 6) * c (w.ends e).1 (w.ends e).2 := by
      refine sum_le_sum fun e _ => ?_
      rw [← sum_mul,← Nat.cast_sum]
      have he := ct (w.ends e).1 (w.ends e).2 (w.ends e).1
      rw [cz,cs (w.ends e).2] at he
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have hle := Nat.cast_le (α := ℝ) |>.mpr (hb e)
      rwa [Nat.cast_sub (by omega : 6 ≤ 8*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hle
    _ = _ := by
      rw [← mul_sum]
      push_cast
      field_simp
      ring

#print axioms strict_tours

end CubicShores
