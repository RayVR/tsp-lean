import NetworkLayers
import DirectedPrice

/-!
# A uniform gap estimate

The approximation parameter is `H`. The minimum depth is `H`.
The width can be a fixed multiple of the sixth power of the requested order.
-/

namespace DirectedGap
open TSPRealTours

private theorem price_bound {H k r B L : ℝ}
    (hh : 346 ≤ H) (hk : H ≤ k) (hb : H ≤ B) (hl : 1 ≤ L)
    (hr : H * L^2 ≤ r) :
    (2 - 346 / H) * ((1 + 64 / B)*(k+3)*(r+1) + 72*L^2 + 32*(k+1)*L + 2*(r+1)) <
      2*(k+3)*(r-1)-r := by
  have hH : 0 < H := by linarith
  have hk' : 0 < k := hH.trans_le hk
  have hsq : 1 ≤ L^2 := one_le_pow₀ hl
  have hr' : H ≤ r := (le_mul_of_one_le_right hH.le hsq).trans hr
  have hp : 0 < r := hH.trans_le hr'
  let T := (k+3)*(r+1)
  have ht : 0 < T := by dsimp [T]; positivity
  have hB : (1 + 64 / B)*(k+3)*(r+1) ≤ T + 64*(T/H) := by
    calc
      _ ≤ (1 + 64 / H)*(k+3)*(r+1) := by gcongr
      _ = _ := by dsimp [T]; ring
  have h₁ : L^2 ≤ T/H := by
    rw [le_div_iff₀ hH,mul_comm]
    exact hr.trans ((show r ≤ r+1 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ k+3)))
  have h₂ : (k+1)*L ≤ T/H := by
    rw [le_div_iff₀ hH,mul_assoc,mul_comm L]
    have hL : 0 < L := by linarith
    apply mul_le_mul (show k+1 ≤ k+3 by linarith) _ (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) hH.le).trans (by linarith)
  have h₃ : r+1 ≤ T/H := by
    rw [le_div_iff₀ hH,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith : H ≤ k+3) (by positivity)
  have h₄ : k+3 ≤ T/H := by
    rw [le_div_iff₀ hH]
    exact mul_le_mul_of_nonneg_left (by linarith : H ≤ r+1) (by positivity)
  have hcost : (1 + 64 / B)*(k+3)*(r+1) + 72*L^2 + 32*(k+1)*L + 2*(r+1) ≤
      T + 170 * (T/H) := by linarith only [hB,h₁,h₂,h₃]
  have hratio : 0 ≤ 2 - 346/H := sub_nonneg.mpr ((div_le_iff₀ hH).mpr (by linarith))
  calc
    _ ≤ (2 - 346/H)*(T + 170 * (T/H)) := mul_le_mul_of_nonneg_left hcost hratio
    _ = 2*T - 6*(T/H) - 346/H*(170*(T/H)) := by ring
    _ < 2*T - 5*(T/H) := by
      linarith only [show 0 < T/H by positivity,show 0 ≤ 346/H*(170*(T/H)) by positivity]
    _ ≤ _ := by unfold T at *; linarith only [h₃,h₄]

private theorem layers_limit (H d : ℕ) :
    H * (2+(H+2*d)*d^2+2*d)^2 ≤ H * (H+4)^2 * (d+1)^6 := by
  have h : 2+(H+2*d)*d^2+2*d ≤ (H+4)*(d+1)^3 := by
    apply Nat.le.intro (k := H + 3*H*d + 2*H*d^2 + 2 + 10*d + 12*d^2 + 2*d^3 + H*d^3)
    ring
  calc
    _ ≤ H*((H+4)*(d+1)^3)^2 := by gcongr
    _ = _ := by ring

/-- All three lifts have the same low-cost point on the given network metric. -/
theorem network_rate {H r k d : ℕ} [NeZero r] [DecidableEq (Vertex r (k+1))]
    (hh : 346 ≤ H) (hk : H ≤ k) (hr : H * (H+4)^2 * (d+1)^6 ≤ r)
    (c : Vertex r (k+1) → Vertex r (k+1) → ℝ)
    (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (network r (k+1) e).1 (network r (k+1) e).2 ≤ (length r (k+1) e : ℝ))
    (hmin : ∀ a l, IsTour a l →
      (2*(((k+1:ℕ):ℝ)+2)*(r-1)-r)*(r:ℝ)^(k+1+1) ≤ pathCost c a l a) :
    ∃ y z : Finset (Vertex r (k+1) × Vertex r (k+1)) → ℝ,
      DirectedSA d y ∧ DirectedSOS (d+1) z ∧ NPlus d 1 (fun u v => y {(u,v)}) ∧
      (∀ U, U.card ≤ d+1 → y U = z U) ∧
      ∀ a l, IsTour a l →
        (2-346/(H:ℝ))*(∑ u, ∑ v, c u v * y {(u,v)}) < pathCost c a l a := by
  let B := H+2*d
  let L := 2+B*d^2+2*d
  have hl : 1 ≤ L := by dsimp [L]; omega
  have hs : H*L^2 ≤ r := (layers_limit H d).trans hr
  have hw : 6*L ≤ r := by
    refine le_trans ?_ hs
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have hr' : 6 ≤ r := by omega
  obtain ⟨y,z,hsa,hsos,hn,hagree,hcost⟩ := network_layers (B := B) (d := d) hr' k
    c h0 hc htri he (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [L]; omega) hw
  refine ⟨y,z,hsa,hsos,hn,hagree,?_⟩
  intro a l ht
  have hH : 346 ≤ (H:ℝ) := by exact_mod_cast hh
  have hpos : 0 < (H:ℝ) := by linarith
  have hratio : 0 ≤ 2-346/(H:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have h := price_bound (B := (B:ℝ)) (k := (k:ℝ)) (L := (L:ℝ)) (r := (r:ℝ)) hH
    (by exact_mod_cast hk) (by exact_mod_cast (show H ≤ B by dsimp [B]; omega))
    (by exact_mod_cast hl) (by exact_mod_cast hs)
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  refine (mul_le_mul_of_nonneg_left hcost hratio).trans_lt ?_
  rw [← mul_assoc]
  apply (mul_lt_mul_of_pos_right h (by positivity : 0 < (r:ℝ)^(k+2))).trans_le
  apply le_trans _ (hmin a l ht)
  push_cast
  exact le_of_eq (by ring)

#print axioms network_rate

end DirectedGap
