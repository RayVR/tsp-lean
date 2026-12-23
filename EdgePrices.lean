import InteriorEdgeRank

/-!
# From root distributions to prices

For each state at the root, minimize the repair cost plus the vertex prices.
The distributions bound these minima. A color reversal then gives the exact colors at the root.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

theorem state_average {I : Type} [Fintype I] {p : I → ℝ} {f : I → Fin 4}
    {u : Fin 4 → ℝ} (h : ∀ k, (∑ i, if f i = k then p i else 0) = u k)
    (z : Fin 4 → ℝ) : ∑ k, u k * z k = ∑ i, p i * z (f i) := by
  simp only [← h,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

omit [DecidableEq V] [DecidableEq E] in
theorem average_row_bound {I : Type} [Fintype I] {p : I → ℝ}
    {x : I → E → Bool} {H : I → Finset E} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {w : E → ℝ} {t : V → ℝ}
    (hH : 6 * (∑ i, p i * ∑ e ∈ H i, w e) + ∑ v, t v ≤ ∑ e, w e)
    {C : V → (E → Bool) → ℝ} (hc : ∀ v, (∑ i, p i * C v (x i)) ≤ t v)
    {u : I → ℝ} (hu : ∀ i, u i ≤ 6*(∑ e ∈ H i, w e) + (∑ v, C v (x i)) - ∑ e, w e) :
    ∑ i, p i * u i ≤ 0 := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i)).trans ?_
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (p _) (6:ℝ),← mul_sum,← sum_mul,ht,one_mul]
  have hv : ∑ i, p i * (∑ v, C v (x i)) ≤ ∑ v, t v := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun v _ => hc v
  linarith only [hv,hH]

/-- A split distribution supplies rows for all four states.
The same rows minimize the cost for each distribution on the root. -/
theorem price_rows (hg : Quartic g) {e : Fin 4 → E} {w : E → ℝ}
    {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g (some v)) (C v))
    (hr : ∀ A B D : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧
      D v ∈ star g (some v) ∧ A v ≠ B v ∧ A v ≠ D v ∧ B v ≠ D v) →
      PaidLaw g A B D e w (omitState 0)) :
    ∃ (A B D : V → E) (X : Fin 4 → E → Bool) (F : Fin 4 → Finset E),
      (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ D v ∈ star g (some v) ∧
        A v ≠ B v ∧ A v ≠ D v ∧ B v ≠ D v) ∧
      (∀ k, Parity g (X k)) ∧ (∀ k, cutState (X k ∘ e) = k) ∧
      (∀ k v b, Connected (interior g v) (color (X k) b ∪ F k)) ∧
      ∀ u, PaidLaw g A B D e w u →
        ∑ k, u k * (6 * (∑ d ∈ F k, w d) + (∑ v, C v (X k)) - ∑ d, w d) ≤ 0 := by
  choose A B D ha hb hd hab had hbd hcost using fun v => (hC v).pairs
  have h := hr A B D (fun v => ⟨ha v,hb v,hd v,hab v,had v,hbd v⟩)
  let cost := fun (x : E → Bool) (H : Finset E) =>
    6 * (∑ d ∈ H, w d) + (∑ v, C v x) - ∑ d, w d
  choose X F hX hstate hconn hmin using fun s => minimum_row (e := e) hg cost s (by
    intro hs
    obtain ⟨I,hI,p,x,_,_,_,hx,_,_,_,_,hu⟩ := h
    have hp : 0 < omitState 0 s := by norm_num [omitState,Ne.symm hs]
    rw [← hu] at hp
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨x i,hx i,by by_contra hne; simp [hne] at hi⟩)
  refine ⟨A,B,D,X,F,fun v => ⟨ha v,hb v,hd v,hab v,had v,hbd v⟩,hX,hstate,hconn,?_⟩
  rintro u ⟨I,t,p,x,H,hp,ht,hx,hH,hprice,hl,hu,hroot⟩
  rw [state_average hroot (fun k => cost (X k) (F k))]
  apply average_row_bound hp ht (t := fun _ => 0) (w := w) (H := H) (C := C) (x := x)
  · simpa using hprice
  · exact fun v => hcost v p x hp ht (fun i => hx i _) (hl v) (hu v)
  · exact fun i => hmin _ _ _ (hx i) rfl (hH i)

#print axioms price_rows

/-- Each row gives both choices of colors in its root state. -/
theorem prices_of_rows (hg : Quartic g) {e : Fin 4 → E} (hport : Ports g e)
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g (some v)) (C v))
    {X : Fin 4 → E → Bool} {F : Fin 4 → Finset E}
    (hX : ∀ k, Parity g (X k)) (hstate : ∀ k, cutState (X k ∘ e) = k)
    (hconn : ∀ k v b, Connected (interior g v) (color (X k) b ∪ F k))
    (hz : PriceBound fun k => 6 * (∑ d ∈ F k, w d) + (∑ v, C v (X k)) - ∑ d, w d) :
    ∃ P, StarPrice (star g none) P ∧ ∀ y : E → Bool,
      Even (∑ d ∈ star g none, (y d).toNat) →
      ∃ x H, Parity g x ∧ (∀ d ∈ star g none, x d = y d) ∧
        (∀ v b, Connected (interior g v) (color x b ∪ H)) ∧
        6 * (∑ d ∈ H, w d) + ∑ v, C v x ≤ (∑ d, w d) + P y := by
  have he := hport.1
  have hm := hport.2
  let cost := fun (x : E → Bool) (H : Finset E) =>
    6 * (∑ d ∈ H, w d) + (∑ v, C v x) - ∑ d, w d
  let z := fun k => cost (X k) (F k)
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

/-- The four root tests at one price vector give an admissible root price. -/
theorem prices_of_paid (hg : Quartic g) {e : Fin 4 → E} (hport : Ports g e)
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g (some v)) (C v))
    (hr : ∀ A B D : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧
      D v ∈ star g (some v) ∧ A v ≠ B v ∧ A v ≠ D v ∧ B v ≠ D v) →
      RootTests (PaidLaw g A B D e w)) :
    ∃ P, StarPrice (star g none) P ∧ ∀ y : E → Bool,
      Even (∑ d ∈ star g none, (y d).toNat) →
      ∃ x H, Parity g x ∧ (∀ d ∈ star g none, x d = y d) ∧
        (∀ v b, Connected (interior g v) (color x b ∪ H)) ∧
        6 * (∑ d ∈ H, w d) + ∑ v, C v x ≤ (∑ d, w d) + P y := by
  obtain ⟨A,B,D,X,F,hmark,hX,hstate,hconn,ha⟩ :=
    price_rows hg hC (w := w) (e := e) (fun A B D h => (hr A B D h).1)
  exact prices_of_rows hg hport hC hX hstate hconn ((hr A B D hmark).bound _ ha)

/-- One order of the four root edges suffices for all prices. -/
theorem prices_at_ports (hg : Quartic g) {e : Fin 4 → E} (hport : Ports g e)
    (hr : ∀ A B C : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧
      C v ∈ star g (some v) ∧ A v ≠ B v ∧ A v ≠ C v ∧ B v ≠ C v) →
      RootTests (EdgeLaw g A B C e)) : OpenPrices g := by
  intro w hw C hC
  apply prices_of_paid hg hport hC
  intro A B D h
  obtain ⟨h₀,hij⟩ := hr A B D h
  refine ⟨h₀.paid hg hw, fun i j hi hj hn => ?_⟩
  obtain ⟨a,b,ha,hb,hab,hp⟩ := hij i j hi hj hn
  exact ⟨a,b,ha,hb,hab,hp.paid hg hw⟩

theorem EdgeResponses.prices (hg : Quartic g) (hr : EdgeResponses g) : OpenPrices g := by
  obtain ⟨e,he,hm⟩ := number_star _ (hg.degree none)
  have hport : Ports g e := ⟨he,hm⟩
  exact prices_at_ports hg hport fun A B C h => hr A B C h e hport

#print axioms prices_at_ports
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
