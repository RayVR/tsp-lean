import NetworkRate
import NetworkSize
import DirectedAttainment
import DirectedDual
import WatsonGap

/-!
# Sharp asymptotic gaps on the Charikar–Goemans–Karloff metrics

Section 4 of Watson, CJTCS 2014, Article 1, asks if the one-round bound of three halves is tight.
The limiting gap is two. The same conclusion holds for three stronger systems on the same table.
The bounds compare minimum values. Each minimum has a witness.
-/

namespace DirectedGap
open TSPRealTours

variable {V : Type} [Fintype V]

/-- The minimum exists and the ratio of the tour optimum to this minimum is in `(ρ,2]`. -/
def GapToTwo {W : Type} (ρ T : ℝ) (feasible : W → Prop) (price : W → ℝ) : Prop :=
  ∃ x, feasible x ∧ 0 < price x ∧ (∀ y, feasible y → price x ≤ price y) ∧
    ρ < T / price x ∧ T / price x ≤ 2

private theorem ratio_of_min {W : Type} {ρ T : ℝ} {feasible : W → Prop} {price : W → ℝ}
    (hρ : 0 ≤ ρ)
    (hm : ∃ x, feasible x ∧ 0 < price x ∧ ∀ y, feasible y → price x ≤ price y)
    (hu : ∀ x, feasible x → T ≤ 2 * price x)
    (y : W) (hy : feasible y) (hg : ρ * price y < T) :
    GapToTwo ρ T feasible price := by
  obtain ⟨x,hx,hp,hmin⟩ := hm
  exact ⟨x,hx,hp,hmin,(lt_div_iff₀ hp).2
    ((mul_le_mul_of_nonneg_left (hmin y hy) hρ).trans_lt hg),(div_le_iff₀ hp).2 (hu x hx)⟩

/-- The first protection matrix also satisfies the balanced one-round constraints. -/
theorem NPlus.protected {x : V → V → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (h : NPlus d 1 x) : Protected x := by
  cases d with
  | zero => omega
  | succ d =>
    rw [NPlus] at h
    obtain ⟨_,M,_,hs,h₀,ht,hdg,hp,hn⟩ := h
    refine ⟨M,hs,h₀,ht,hdg,fun u v => (hp u v).atbal,?_⟩
    intro u v
    simp_rw [ht]
    exact (hn u v).atbal

/-- Four ratios with a single numerator and the same cost matrix. -/
def NetworkRatios [DecidableEq V] (ρ T : ℝ) (c : V → V → ℝ) (d : ℕ) : Prop :=
  let price := fun x : V → V → ℝ => ∑ u, ∑ v, c u v * x u v
  let first := fun y : Finset (V × V) → ℝ => price (fun u v => y {(u,v)})
  GapToTwo ρ T Protected price ∧
  GapToTwo ρ T (DirectedSA d) first ∧
  GapToTwo ρ T (NPlus d 1) price ∧
  GapToTwo ρ T (DirectedSOS (d+1)) first

private theorem four_minima [DecidableEq V] [Nontrivial V] {ρ T : ℝ} {d : ℕ}
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0) (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hd : 1 ≤ d) (hρ : 0 ≤ ρ)
    (hu : ∀ x, ATbal 1 x → T ≤ 2 * ∑ u, ∑ v, c u v * x u v)
    (y z : Finset (V × V) → ℝ) (hsa : DirectedSA d y) (hsos : DirectedSOS (d+1) z)
    (hn : NPlus d 1 (fun u v => y {(u,v)}))
    (he : ∀ U, U.card ≤ d+1 → y U = z U)
    (hg : ρ*(∑ u, ∑ v, c u v * y {(u,v)}) < T) : NetworkRatios ρ T c d := by
  have hp := hn.protected hd
  have he' (u v : V) : z {(u,v)} = y {(u,v)} := (he _ (by simp)).symm
  refine ⟨ratio_of_min hρ (protected_minimum c h0 h1 ⟨_,hp⟩)
      (fun x hx => hu x hx.atbal) _ hp hg,
    ratio_of_min hρ (DirectedSA.minimum d c h0 h1 ⟨_,hsa⟩)
      (fun _ hx => hu _ hx.atbal) y hsa hg,
    ratio_of_min hρ (NPlus.minimum d c h0 h1 ⟨_,hn⟩)
      (fun x hx => hu x hx.atbal) _ hn hg,
    ratio_of_min hρ (DirectedSOS.minimum (d+1) (by omega) c h0 h1 ⟨_,hsos⟩)
      (fun _ hx => hu _ (hx.atbal (by omega))) z hsos ?_⟩
  simpa only [he'] using hg

/-- At depth `k + 3`, a single shortest path table suffices for all indicated orders. -/
theorem network_sharp {H r k : ℕ} [NeZero r] [DecidableEq (Vertex r (k+1))]
    (hh : 346 ≤ H) (hk : H ≤ k) (hr : 6 ≤ r) :
    ∃ c : Vertex r (k+1) → Vertex r (k+1) → ℝ,
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ u v, ∃ j, route (network r (k+1)) (length r (k+1)) u v j ∧ c u v = j) ∧
      (∀ u v j, route (network r (k+1)) (length r (k+1)) u v j → c u v ≤ j) ∧
      ∃ a l, IsTour a l ∧
        (∀ b s, IsTour b s → pathCost c a l a ≤ pathCost c b s b) ∧
        ∀ d : ℕ, 1 ≤ d →
          (H * (H+4)^2 * (d+1)^6 ≤ r ∨
           2 * (H * (H+4)^2)^(k+3) * (d+1)^(6*(k+3)) ≤ Fintype.card (Vertex r (k+1))) →
          NetworkRatios (2-346/(H:ℝ)) (pathCost c a l a) c d := by
  letI : Nontrivial (Vertex r (k+1)) := ⟨⟨(0,.inl false),(0,.inl true),by simp⟩⟩
  obtain ⟨c,h0,h1,ht,hroute,hmin,_,hlow⟩ :=
    network_metric hr (k+1) ⟨_,network_spanning hr _⟩
  have hc (u v) : 0 ≤ c u v := by
    obtain ⟨j,_,hj⟩ := hroute u v
    rw [hj]
    positivity
  have he (e) : c (network r (k+1) e).1 (network r (k+1) e).2 ≤ length r (k+1) e :=
    hmin _ _ _ (.edge e)
  obtain ⟨a,l,ha,hopt⟩ := tour_minimum c
  refine ⟨c,h0,h1,ht,hroute,hmin,a,l,ha,hopt,?_⟩
  intro d hd hsize
  have hwide := hsize.elim id (order_from_size hr (k+1) _ d)
  obtain ⟨y,z,hsa,hsos,hn,heq,hgap⟩ := network_rate hh hk hwide c h0 hc ht he hlow
  have hH : (346:ℝ) ≤ H := by exact_mod_cast hh
  refine four_minima c h0 h1 hd (sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : (0:ℝ) < H)).mpr (by linarith))) ?_
    y z hsa hsos hn heq (hgap a l ha)
  intro x hx
  obtain ⟨b,s,hb,hcost⟩ := network_tour_le_balanced hr _ c h0 ht hroute he x hx
  exact (hopt b s hb).trans hcost

/-- The one-round gap tends to two as the width and depth increase. -/
theorem watson_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r k : ℕ) [NeZero r], N ≤ r → N ≤ k →
      WatsonGap r k (2-ε) ∧ ¬WatsonGap r k 2 := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (346/ε)
  let H := n+346
  let N := H*(H+4)^2*(1+1)^6 + H + 1
  have hh : 346 ≤ H := by dsimp [H]; omega
  have hH : (346:ℝ) ≤ H := by exact_mod_cast hh
  have hε' : 346/(H:ℝ) < ε := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < H)]
    have hn' : (n:ℝ) < H := by dsimp [H]; push_cast; linarith
    exact ((div_lt_iff₀ hε).mp hn).trans (by rw [mul_comm]; gcongr)
  refine ⟨N,?_⟩
  intro r k _ hr hk
  have hr' : 6 ≤ r := by dsimp [N] at hr; omega
  constructor
  · cases k with
    | zero => dsimp [N] at hk; omega
    | succ k =>
      obtain ⟨c,h0,h1,ht,hroute,hmin,a,l,ha,hopt,hall⟩ :=
        network_sharp hh (show H ≤ k by dsimp [N] at hk; omega) hr'
      obtain ⟨x,hx,hp,hbest,hg,_⟩ :=
        (hall 1 le_rfl (.inl (by dsimp [N] at hr; omega))).1
      exact ⟨c,h0,h1,ht,hroute,hmin,a,l,x,ha,hopt,hx,hp,hbest,
        (show 2-ε < 2-346/(H:ℝ) by linarith).trans hg⟩
  · rintro ⟨c,h0,_,ht,hroute,hmin,a,l,x,_,hopt,hx,hp,_,hg⟩
    letI : Nonempty (Vertex r k) := ⟨(0,.inl false)⟩
    obtain ⟨b,s,hb,hu⟩ := network_tour_le_balanced hr' k c h0 ht hroute
      (fun e => hmin _ _ _ (.edge e)) x hx.atbal
    exact (not_lt_of_ge ((div_le_iff₀ hp).mpr ((hopt b s hb).trans hu))) hg

#print axioms network_sharp
#print axioms watson_limit

end DirectedGap
