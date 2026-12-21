import InteriorEdgeRank

/-!
# From root distributions to prices

For each state at the root, minimize the repair cost plus the vertex prices.
The distributions bound these minima. A color reversal then gives the exact colors at the root.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem state_average {I : Type} [Fintype I] {p : I → ℝ} {f : I → Fin 4}
    {u : Fin 4 → ℝ} (h : ∀ k, (∑ i, if f i = k then p i else 0) = u k)
    (z : Fin 4 → ℝ) : ∑ k, u k * z k = ∑ i, p i * z (f i) := by
  simp only [← h,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

omit [DecidableEq V] [DecidableEq E] in
private theorem average_bound {I : Type} [Fintype I] {p : I → ℝ}
    {x : I → E → Bool} {H : I → Finset E} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {w : E → ℝ} (hH : 6 * (∑ i, p i * ∑ e ∈ H i, w e) ≤ ∑ e, w e)
    {C : V → (E → Bool) → ℝ} (hc : ∀ v, (∑ i, p i * C v (x i)) ≤ 0)
    {u : I → ℝ} (hu : ∀ i, u i ≤ 6*(∑ e ∈ H i, w e) + (∑ v, C v (x i)) - ∑ e, w e) :
    ∑ i, p i * u i ≤ 0 := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i)).trans ?_
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (p _) (6:ℝ),← mul_sum,← sum_mul,ht,one_mul]
  have hv : ∑ i, p i * (∑ v, C v (x i)) ≤ 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun v _ => hc v
  linarith only [hv,hH]

theorem EdgeResponses.prices (hg : Quartic g) (hr : EdgeResponses g) : OpenPrices g := by
  intro w hw C hC
  choose A B D ha hb hd hab had hbd hcost using fun v => (hC v).pairs
  obtain ⟨e,he,hm⟩ := number_star _ (hg.degree none)
  have hport : Ports g e := ⟨he,hm⟩
  have h := hr A B D (fun v => ⟨ha v,hb v,hd v,hab v,had v,hbd v⟩) e hport
  let cost := fun (x : E → Bool) (H : Finset E) =>
    6 * (∑ d ∈ H, w d) + (∑ v, C v x) - ∑ d, w d
  choose X F hX hstate hconn hmin using EdgeLaw.minimum hg h cost
  let z := fun k => cost (X k) (F k)
  have hz : PriceBound z := by
    apply h.bound
    rintro u ⟨r,I,t,p,x,hp,ht,hx,hb',hl,hu,hroot⟩
    obtain ⟨H,hH,hprice⟩ := EdgeRank.repair hg hb' hp hw
    rw [state_average hroot z]
    apply average_bound hp ht hprice (C := C) (x := x)
    · exact fun v => hcost v p x hp ht (fun i => hx i _) (hl v) (hu v)
    · exact fun i => hmin _ _ _ (hx i) rfl (hH i)
  refine ⟨fun y => z (cutState (y ∘ e)),⟨e,he,hm,z,hz,fun _ => rfl⟩,?_⟩
  intro y hy
  let s := cutState (y ∘ e)
  rw [← hm,sum_image he.injOn] at hy
  obtain ⟨b,hb'⟩ := state_flip (X s ∘ e) (y ∘ e) (hport.even (hX s)) hy (hstate s)
  let Y := fun d => X s d ^^ b
  refine ⟨Y,F s,Parity.flip hg (hX s) b,?_,?_,?_⟩
  · intro d hmem
    rw [← hm] at hmem
    obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
    exact hb' i
  · intro v k
    have heq : color Y k = color (X s) (k ^^ b) := by
      ext d
      simp only [color,mem_filter,mem_univ,true_and,Y]
      cases b <;> cases k <;> cases X s d <;> decide
    rw [heq]
    exact hconn s v _
  · have heq : ∀ v, C v Y = C v (X s) := by
      intro v
      obtain ⟨q,_,_,_,_,hq⟩ := hC v
      rw [hq,hq,show cutState (Y ∘ q) = cutState (X s ∘ q) from cutState_flip _ b]
    simp_rw [heq]
    change 6 * (∑ d ∈ F s, w d) + (∑ v, C v (X s)) ≤ (∑ d, w d) + cost (X s) (F s)
    unfold cost
    exact le_of_eq (by ring)

#print axioms EdgeResponses.prices

/-- Only edges between parts pay for the rank loss.
The marked response test implies this hypothesis by `Responds.edge`. -/
theorem atomic_prices_of_laws {n : ℕ}
    (h : ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
      Fintype.card (Option W) ≤ n → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
      SixCuts G → EdgeResponses G) : AtomicPrices n :=
  fun G h4 hn hg hl h6 => EdgeResponses.prices hg (h G h4 hn hg hl h6)

#print axioms atomic_prices_of_laws
end
end RailBridge.Paired
