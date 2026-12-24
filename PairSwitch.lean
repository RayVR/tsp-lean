import PairCharges

/-!
# The price of an even change of colors

Keep one copy of each row. Change the colors on an even set
for the second copy. Select one of these versions for the third.
The last two copies can use new repair sets inside a specified region.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K : Finset E}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}
    {a : J → ℝ} {y z : J → E → Bool} {F T U : J → Finset E} {Y : E → Bool}

omit [Fintype V] in
/-- A second distribution can replace the colors and repairs inside
a region. The initial edge budget pays for the rest of the graph. -/
theorem BalancedTest.rebuild {c : (E → Bool) → ℝ}
    (h : BalancedTest g u r s w c ρ p x H) (b : AffordableTest g u r s a y F)
    (hi : univ.image r = star g u)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hz : ∀ i, Parity g (z i)) (ho : ∀ i d, d ∉ K → z i d = y i d)
    (ht : ∀ i, T i ⊆ K)
    (hs : ∀ i t, Spans g (T i ∪ (color (z i) t ∩ K)) K) :
    6 * ρ - 1 + (∑ d ∈ K, w d) ≤
      6 * (∑ i, a i * ∑ d ∈ T i, w d) + ∑ i, a i * c (z i) := by
  have hr (i) : z i ∘ r = y i ∘ r := by
    funext j
    refine ho i (r j) fun hj => ?_
    have he : r j ∈ star g u := hi ▸ mem_image_of_mem _ (mem_univ j)
    simp [star,(hK _ hj).1,(hK _ hj).2] at he
  have hroot : RootMass s a (fun i => cutState (z i ∘ r)) := by
    simp only [hr]
    exact b.root
  have hc := h.alternative b.mass hz hroot
    (fun i => transfer_repair hK (b.away i) (ho i) (ht i) (hs i))
  have hd (i) : Disjoint (F i \ K) (T i) :=
    disjoint_left.mpr fun _ hf he => (mem_sdiff.mp hf).2 (ht i he)
  simp only [sum_union (hd _),mul_add,sum_add_distrib] at hc
  have hp := b.price (w := fun d => if d ∈ K then 0 else w d)
    (fun d => by dsimp only; split; exact le_rfl; exact h.prices.1 d)
  simp only [edge_costs] at hp
  have hk := sum_sdiff (f := w) (subset_univ K)
  linarith only [hc,hp,hk,h.prices.2]

/-- The only state prices that can increase the cost are on changed pairs
that agree in the third copy. Each of the last two copies can choose its
own repairs in each row. -/
theorem BalancedTest.switch_cost
    (h : BalancedTest g u r s w (fun d => (∑ v, C v d) + l * (2 - 3 * diff (d e) (d f))) ρ p x H)
    (b : AffordableTest g u r s a y F) (P : PairCharges g u C)
    (hi : univ.image r = star g u) (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hY : Parity g Y) (ho : ∀ d, d ∉ K → Y d = false)
    (hc : (∑ i, a i * P.retained Y (y i)) ≤ 0)
    (hz : ∀ i, z i = y i ∨ z i = fun d => y i d ^^ Y d)
    (ht : ∀ i, T i ⊆ K)
    (hs : ∀ i t, Spans g (T i ∪ (color (fun d => y i d ^^ Y d) t ∩ K)) K)
    (hu : ∀ i, U i ⊆ K) (hv : ∀ i t, Spans g (U i ∪ (color (z i) t ∩ K)) K) :
    6 * ρ - 1 + 2/3 * (∑ d ∈ K, w d) ≤
      2 * (∑ i, a i * ((∑ d ∈ T i, w d) + ∑ d ∈ U i, w d)) +
      ∑ i, a i * (P.changed Y (z i) +
        if Y e = Y f then l * (2 - 3 * diff (y i e) (y i f))
        else if z i e = z i f then l else 0) := by
  let c d := (∑ v, C v d) + l * (2 - 3 * diff (d e) (d f))
  let y' (i) (d) := y i d ^^ Y d
  have hy' (i) : Parity g (y' i) := (b.even i).xor hY
  have ho' (i d) (hd : d ∉ K) : y' i d = y i d := by simp [y',ho d hd]
  have he (i) : Parity g (z i) := (hz i).elim
    (fun h => h.symm ▸ b.even i) (fun h => h.symm ▸ hy' i)
  have hout (i d) (hd : d ∉ K) : z i d = y i d := by
    rcases hz i with h|h
    · rw [h]
    rw [h]
    exact ho' i d hd
  have hh := h.rebuild b hi hK hy' ho' ht hs
  have hh' := h.rebuild b hi hK he hout hu hv
  have hprice (i) : c (y i) + c (y' i) + c (z i) = 3 * (P.retained Y (y i) +
      (P.changed Y (z i) + if Y e = Y f then l * (2 - 3 * diff (y i e) (y i f))
        else if z i e = z i f then l else 0)) := by
    have hp := P.three_prices hY (b.even i) (hz i)
    have hb := PairCharges.three_bits (hz i) e f l
    unfold c y'
    by_cases hbit : Y e = Y f <;>
      simp only [hbit,↓reduceIte,zero_add,add_zero] at hb ⊢ <;> linarith only [hb,hp]
  have hs' := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
    congrArg (a i * ·) (hprice i)
  simp only [c,mul_add,sum_add_distrib,mul_left_comm (a _) (3:ℝ),← mul_sum] at hs'
  have hfirst := h.charge_gap b
  simp only [mul_add,sum_add_distrib] at hh hh' hfirst ⊢
  linarith only [hc,hh,hh',hfirst,hs']

#print axioms BalancedTest.rebuild
#print axioms BalancedTest.switch_cost

end
end RailBridge.Paired
