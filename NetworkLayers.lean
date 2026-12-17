import WirePacking
import WireDegree
import AnchorForest
import AnchoredCycles
import PackedLayers
import PaddedLift
import DirectedSigned
import DirectedNPlus
import ConditionalCuts

/-!
# Lifted points on the Charikar–Goemans–Karloff network

The copies use vertices in the next level of the network.
Each vertex that remains joins one copy on a cycle of bottom edges.
The price estimate includes all these vertices and all distances between copies and anchors.
-/

namespace DirectedGap
open Finset

variable {r B L d : ℕ} [NeZero r]

private theorem linear_price {W : Type} [Fintype W] [DecidableEq W]
    (c : W → W → ℝ) (R : Finset (Fin L) → W → W)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ)
    (hn : μ 1 = 1) (hp : ∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f)
    (hm : 2 * μ (fun S => (S.card:ℝ)) ≤ 1 + 64/(B:ℝ))
    {C X : ℝ} (hC : 0 ≤ C)
    (hc : ∀ S, (∑ u, c u (R S u)) ≤ S.card*(2*C)+X) :
    (∑ u, ∑ v, c u v * arcMoment R μ (d+1) {(u,v)}) ≤ (1 + 64/(B:ℝ))*C+X := by
  rw [expected_price _ _ _ (by omega)]
  let H : Finset (Fin L) → ℝ := (2*C) • (fun S => (S.card:ℝ)) + X • (1 : Finset (Fin L) → ℝ)
  have hh := hp (H - (fun S => ∑ u, c u (R S u))) (fun S => by
    rw [Pi.sub_apply]
    apply sub_nonneg.mpr
    simpa [H,mul_comm (2*C)] using hc S)
  simp only [map_sub,H,map_add,map_smul,smul_eq_mul,hn,mul_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hm hC]

/-- One upper bound applies to the first moments at the three specified orders. -/
theorem network_layers (hr : 6 ≤ r) (k : ℕ) [DecidableEq (Vertex r (k+1))]
    (c : Vertex r (k+1) → Vertex r (k+1) → ℝ)
    (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (network r (k+1) e).1 (network r (k+1) e).2 ≤ (length r (k+1) e : ℝ))
    (hB : 8 ≤ B) (hb : 2*d ≤ B) (hL : 1+B*d^2+2*d < L) (hwide : 6*L ≤ r) :
    ∃ y z : Finset (Vertex r (k+1) × Vertex r (k+1)) → ℝ,
      DirectedSA d y ∧ DirectedSOS (d+1) z ∧ NPlus d 1 (fun u v => y {(u,v)}) ∧
      (∀ U, U.card ≤ d+1 → y U = z U) ∧
      (∑ u, ∑ v, c u v * y {(u,v)}) ≤
        ((1 + 64/(B:ℝ))*((k:ℝ)+3)*(r+1) + 72*(L:ℝ)^2 + 32*((k:ℝ)+1)*L +
          2*(r+1))*(r:ℝ)^(k+2) := by
  classical
  letI : NeZero L := ⟨by omega⟩
  letI : Nonempty (Arc r k) := ⟨.inl (false,0)⟩
  letI : Nontrivial (Vertex r k) := ⟨⟨(0,.inl false),(0,.inl true),by simp⟩⟩
  let g := network r k
  have hcuts : ∀ x : Vertex r k → Bool, (∃ u v, x u ≠ x v) →
      ((2:ℕ):ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0 := by
    simpa [g] using network_cuts hr k
  have hs := tail_surjective (g := g) (show 1 ≤ 2 by decide) hcuts
  obtain ⟨σ,π,hσ,hπ,hfib,hconn⟩ := rotations g (network_spanning hr k)
  obtain ⟨P,ha,hP⟩ := wire_packing hr (show 3*(2*L) ≤ r by omega) k c h0 hc htri he
  obtain ⟨ι,hι,hpack⟩ := packed_layers (L := L) g (network_degree k)
    (cityAnchor r k) P ha c h0 htri σ π hσ hπ
  obtain ⟨I,fI,G,hG,hforest⟩ := anchor_forest k c he
  obtain ⟨θ,hθ,hcover⟩ := anchored_cycles c h0 hc htri (Set.range ι) G
    (fun x hx => hforest x (fun v => hx _ (hι v)))
  obtain ⟨μ,hn,hpos,hm,hsos⟩ := padded_lift g hs hcuts σ π hσ hπ hfib hconn
    ι θ hcover le_rfl hB hb hL
  let R := fun S => pad ι θ (layered σ π S)
  have hsa := arc_sa_of_sos hsos (show d < d+1 by omega)
  refine ⟨arcMoment R μ (d+1),arcMoment R μ (2*(d+1)),hsa,hsos,
    nplus_of_sa R μ hpos hsa,?_,?_⟩
  · intro U hU
    simp only [arcMoment,if_pos hU,if_pos (show U.card ≤ 2*(d+1) by omega)]
  let C : ℝ := ((k:ℝ)+3)*(r+1)*(r:ℝ)^(k+2)
  let X : ℝ := (18*(((2*L:ℕ):ℝ))^2+16*((k:ℝ)+1)*((2*L:ℕ):ℝ))*(r:ℝ)^(k+2)
  let Y : ℝ := 2*(r:ℝ)^(k+2)*(r+1)
  have htotal : (∑ e, c (cityAnchor r k (g e).1) (cityAnchor r k (g e).2)) ≤ 2*C := by
    refine (anchor_cost hr k c h0 htri he).trans ?_
    have hl : (∑ e, (length r k e:ℝ)) ≤ 2*((k:ℝ)+2)*(r+1)*(r:ℝ)^(k+1) := by
      exact_mod_cast length_sum r k
    dsimp [C]
    refine (add_le_add (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r))
      le_rfl).trans ?_
    exact le_of_eq (by ring)
  have hprice (S : Finset (Fin L)) :
      (∑ u, c u (R S u)) ≤ S.card*(2*C)+(X+Y) := by
    apply (pad_cost ι θ _ (layered_bijective σ π S) c h0 htri).trans
    have h := (hpack S).trans (add_le_add
      (mul_le_mul_of_nonneg_left htotal (by positivity)) hP)
    exact (add_le_add h (hθ.trans hG)).trans (by rw [add_assoc])
  have hm' : 2 * μ (fun S => (S.card:ℝ)) ≤ 1 + 64/(B:ℝ) := by simpa using hm
  refine (linear_price c R μ hn hpos hm' (by dsimp [C]; positivity) hprice).trans ?_
  dsimp [C,X,Y]
  push_cast
  exact le_of_eq (by ring)

#print axioms network_layers

end DirectedGap
