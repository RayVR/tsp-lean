import ConditionalCuts
import DirectedSimple
import DirectedPrice
import BalancedProtection

/-!
Half a unit on each arc is a feasible point of the balanced LP.
The ratio of the minimum tour cost to its price approaches two.
-/

namespace DirectedGap

open TSPRealTours

theorem network_half {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ) (c : Vertex r k → Vertex r k → ℝ) :
    ∃ x, ATbal 1 x ∧
      (∑ u, ∑ v, c u v * x u v) = (∑ e, c (network r k e).1 (network r k e).2)/2 := by
  classical
  have h := sparse_scaled (fun e => (network r k e).1) (fun e => (network r k e).2)
    (network_injective hr k) (network_ne hr k) (fun _ => 5) 10 (fun _ => (show 5 ≤ 10 by decide))
  have hz (x : Vertex r k → Bool) : flux (network r k) (fun _ => 5) x = 0 := by
    have h0 := unit_flux hr k x
    unfold flux at h0 ⊢
    simp only [Nat.cast_one,one_mul] at h0
    rw [← Finset.mul_sum,h0,mul_zero]
  have hc (x : Vertex r k → Bool) (hx : ∃ u v, x u ≠ x v) :
      2 * 10 ≤ variation (network r k) (fun _ => 5) x := by
    have he : variation (network r k) (fun _ => 5) x =
        5 * variation (network r k) (fun _ => 1) x := by
      unfold variation
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
    rw [he]
    have h4 := unit_variation k (.inl (false,0)) x
      (fun neg => moment_variation hr k _ neg x hx)
    omega
  specialize h hz hc
  norm_num at h
  refine ⟨_,h,?_⟩
  rw [sparse_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The balanced LP has a strict gap above each nonnegative ratio below two. -/
theorem balanced_gap {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (c x : V → V → ℝ),
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧ ATbal 1 x ∧
      ∀ a l, IsTour a l → ρ * (∑ u, ∑ v, c u v * x u v) < pathCost c a l a := by
  obtain ⟨N,hN,ht⟩ := ratio_threshold (ρ/2) (by linarith)
  letI : NeZero N := ⟨by omega⟩
  letI : Nontrivial (Vertex N N) := ⟨⟨(0,.inl false),(0,.inl true),by simp⟩⟩
  obtain ⟨c,h0,h1,htri,_,_,hs,hmin⟩ := network_metric hN N ⟨_,network_spanning hN N⟩
  obtain ⟨x,hx,he⟩ := network_half hN N c
  obtain ⟨hr,hk⟩ := ht N N le_rfl le_rfl
  refine ⟨Vertex N N,inferInstance,inferInstance,c,x,h0,h1,htri,hx,?_⟩
  intro a l h
  rw [he,mul_div_assoc',← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt
    ((price_ratio hN hr hk).trans_le (hmin a l h))

#print axioms network_half
#print axioms balanced_gap

end DirectedGap
