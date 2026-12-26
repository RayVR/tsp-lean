import NetworkWeights

/-!
# From positive local factors to a tour

Each copy in an expander gives a tour or contributes to the
total number of boundary errors. A sufficiently large alphabet pays
for all such errors in the sum of local costs.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open Layers SharedJoins FractionalCuts TSPRealTours
variable {d : ℕ}

/-- The price scale k makes the total loss smaller than one copy of the gap.
The modulus s pays for a complete tour in each copy with an incorrect boundary. -/
private theorem strict_energy {d k s m n t P B : ℝ} (hd : 0 < d)
    (hk : 0 ≤ k) (hm : 0 < m) (hB : 0 ≤ B)
    (hgap : (1 + 5*d) * n < k * (d * (3*t-4))) (hpay : 3*d*k*t ≤ s)
    (hcost : s * B + 3*d*k * P ≤ 4*k * (d*m) + m*n + 5*(d*(m*n)))
    (hmin : m*t ≤ P + B*t) : False := by
  linarith only [mul_lt_mul_of_pos_left hgap hm,hcost,mul_le_mul_of_nonneg_right hpay hB,
    mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 3*d*k)]

theorem paths_of_networks (hd₂ : 2 ≤ d) (H : NetworkBound d) : PathTest (4/3) d := by
  classical
  have hd : 0 < d := by omega
  apply (uniform_iff_paths (by norm_num) hd).mp
  intro V _ _ hn r x hx hu a ha D hDs hDz hDn hDt
  by_contra! hgap
  obtain ⟨c,t,cd,cs,cn,ct,hx₁,ht,hmin,_,_⟩ :=
    metric_maximum hn r hx D hDz hDs hDn hDt (4/3) hgap
  have hb (i j) : 2 * c i j ≤ 1 := (metric_edge_bound hx c cd cs ct i j).trans_eq hx₁
  have hlow (l) (hl : IsTour r l) : t ≤ pathCost c r l r := by
    obtain ⟨w,hw,he⟩ := TourHull.mem_of_tour hn hl
    exact (hmin w hw).trans_eq (he c cs)
  have hpos : 0 < (d:ℝ) * (3*t-4) := mul_pos (by positivity) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt ((1 + 5 * (d:ℝ)) * Fintype.card V / ((d:ℝ) * (3*t-4)))
  obtain ⟨q,hq⟩ := exists_nat_gt (3 * (d:ℝ) * k * t)
  obtain ⟨s,_,hs,N,h⟩ := H (33 * Fintype.card V) (Fintype.card V+k+q+2) (by omega)
  have hpay := hq.le.trans (show (q:ℝ) ≤ s by exact_mod_cast (show q ≤ s by omega))
  let m := N + 2
  have hm : 2 ≤ m := by unfold m; omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨E,_,g,hi,hz,hr,hcut,hK,hprice⟩ := graph_of_layers hd hm r hx hu ha cs cd
  let W (e : E) := price r c (g e).1 (g e).2
  have hw : (∑ e, W e) = (d:ℝ) * m := by
    rw [hx₁,mul_one,Fintype.card_fin,one_div,inv_mul_eq_div] at hprice
    exact (div_eq_iff (by positivity)).mp hprice |>.trans (mul_comm _ _)
  have hsize : Fintype.card (Fin m × V) = m * Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_fin]
  have hm' : 3 ≤ Fintype.card (Fin m × V) := by
    rw [hsize]
    exact hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hn' : N ≤ Fintype.card (Fin m × V) := by
    rw [hsize]
    exact (show N ≤ m by unfold m; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨z,henergy⟩ := rounded_energy g d W (fun _ => sum_nonneg fun _ _ => cn _ _)
    (fun _ => price_le cd hb r _ _) (show k < s by omega)
    (fun w hw => of_network (h _ _ hm' hn' g hi hz hr hcut (hK hd₂) w hw))
  have htour := projection_error (g := g) (show Fintype.card V < s by omega) r cs cd cn ct
    (by linarith only [ht] : 0 ≤ t) hlow z
  rw [Fintype.card_fin] at htour
  rw [hw,edge_count hr,hsize] at henergy
  push_cast at henergy
  exact strict_energy (by positivity) (by positivity)
    (by exact_mod_cast (show 0 < m by omega)) (by positivity)
    ((div_lt_iff₀ hpos).mp hk) hpay henergy htour

theorem paths_iff_networks (hd : 2 ≤ d) : PathTest (4/3) d ↔ NetworkBound d :=
  ⟨networks_of_paths (by omega),paths_of_networks hd⟩

#print axioms paths_iff_networks

end
end RailBridge.Residues

namespace SymmetricLimits
open RailBridge.Residues

theorem half_integral_iff_networks : HalfIntegralBound ↔ NetworkBound 2 :=
  half_integral_iff_paths.trans (paths_iff_networks (by decide))

theorem four_thirds_iff_networks (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → NetworkBound d := by
  constructor
  · exact fun h d hd => networks_of_paths (by omega) ((four_thirds_iff_paths b).mp h d hd)
  intro h
  exact (four_thirds_iff_paths (b+1)).mpr fun d hd => paths_of_networks (by omega) (h d (by omega))

#print axioms half_integral_iff_networks
#print axioms four_thirds_iff_networks

end SymmetricLimits
