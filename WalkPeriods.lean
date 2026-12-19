import LoadPeriod
import SharpWalks
import WalkRows

/-!
# The exact metric factor and the period of the integer budgets

One normalized metric certifies the optimal ratio.
Each tour in the list is optimal for this metric.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

omit [DecidableEq V] in
theorem WalkPacking.add {m n : ℕ} {A B : ℝ}
    (h : WalkPacking x m A) (h' : WalkPacking x n B) :
    WalkPacking x (m+n) (A+B) := by
  obtain ⟨f,hf,hc,hb⟩ := h
  obtain ⟨g,hg,hd,he⟩ := h'
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let w := fun j => Sum.elim f g (e.symm j)
  have hl (j) : w (e (.inl j)) = f j := by simp [w]
  have hr (j) : w (e (.inr j)) = g j := by simp [w]
  refine ⟨w,?_,?_,?_⟩
  · intro j
    obtain ⟨j|j,rfl⟩ := e.surjective j
    · rw [hl]
      exact hf j
    rw [hr]
    exact hg j
  · intro j
    obtain ⟨j|j,rfl⟩ := e.surjective j
    · simp only [hl]
      exact hc j
    simp only [hr]
    exact hd j
  intro u v
  rw [← e.sum_comp (fun j => w j u v), Fintype.sum_sum_type]
  simp only [hl, hr, Nat.cast_add, add_mul]
  exact add_le_add (hb u v) (he u v)

theorem WalkPacking.mono (hx : SubtourFeasible x) {m : ℕ} {A B : ℝ}
    (h : WalkPacking x m A) (hle : A ≤ B) : WalkPacking x m B := by
  obtain ⟨f,hs,hc,hb⟩ := h
  exact ⟨f,hs,hc,fun u v => (hb u v).trans (mul_le_mul_of_nonneg_right hle (hx.nonneg u v))⟩

/-- For a rational subtour point, one list gives the sharp factor for all
metrics. Its length and total budget give an affine period for integer budgets. -/
theorem sharp_walk_period (hn : 3 ≤ Fintype.card V) (r : V) (hx : SubtourFeasible x)
    {d : ℕ} (hd : 0 < d) (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m) :
    ∃ q p : ℕ, 0 < q ∧ WalkPacking x q p ∧
      (∀ {m b : ℕ}, WalkPacking x m b → p * m ≤ q * b) ∧
      (∃ N, ∀ m, N ≤ m → ∀ b : ℕ,
        WalkPacking x (m + q) ↑(b + p) ↔ WalkPacking x m b) ∧
      ∃ (c : V → V → ℝ) (l : Fin q → List V),
        (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
        (∀ i j k, c i k ≤ c i j + c j k) ∧ objective c x = 1 ∧
        (∀ L, IsTour r L → (p : ℝ) / q ≤ pathCost c r L r) ∧
        (∀ j, IsTour r (l j) ∧ pathCost c r (l j) r = (p : ℝ) / q) ∧
        ∀ C : V → V → ℝ, (∀ i j, C i j = C j i) → (∀ i, C i i = 0) →
          (∀ i j k, C i k ≤ C i j + C j k) →
          (∑ j, pathCost C r (l j) r) ≤ p * objective C x := by
  choose M hM using hden
  let D := fun e : V × V => M e.1 e.2
  obtain ⟨J,inst,L,hrows⟩ := walk_packing_iff_rows x d hd D hM
  let P := fun m b : ℕ => WalkPacking x m b
  have hdiag (m : ℕ) : P m (d * m) := by
    simpa only [P,Nat.cast_mul] using walk_packing_diagonal hx hd D hM m
  let A := fun j e => d * L j e
  have hiff (m b : ℕ) : P m b ↔ ∃ f : Fin m → J, ∀ e, (∑ i, A (f i) e) ≤ b * D e := by
    simp only [P,hrows,A,← mul_sum]
  obtain ⟨q,p,hq,hf,hlower⟩ := optimal_load A D (Nat.zero_lt_one) ((hiff 1 _).mp (hdiag 1))
  have hp := (hiff q p).mpr hf
  have hmin {m b} (h : P m b) : p * m ≤ q * b := hlower ((hiff m b).mp h)
  refine ⟨q,p,hq,hp,fun h => hmin h,?_,?_⟩
  · apply load_period P (fun m => ⟨_,hdiag m⟩) _ _ hq hp (fun h => hmin h)
    · exact fun h hle => WalkPacking.mono hx h (by exact_mod_cast hle)
    · intro m b n c h g
      simpa only [P, Nat.cast_add] using WalkPacking.add h g
  obtain ⟨c,hs,h0,ht,h1,hlo⟩ := metric_of_walk_lower_bound hn r hx hd (fun i j => ⟨_,hM i j⟩) hq (p := p)
    (fun h => hmin h)
  obtain ⟨l,hl,hcost⟩ := WalkPacking.tours hn r hp
  refine ⟨c,l,hs,h0,ht,h1,hlo,fun j => ⟨hl j,?_⟩,hcost⟩
  refine le_antisymm ?_ (hlo _ (hl j))
  apply le_of_not_gt
  intro hj
  have hlt := sum_lt_sum (s := univ)
    (f := fun _ : Fin q => (p : ℝ) / q) (g := fun i => pathCost c r (l i) r)
    (fun i _ => hlo _ (hl i)) ⟨j,mem_univ _,hj⟩
  have hb := hcost c hs h0 ht
  rw [h1, mul_one] at hb
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)] at hlt
  exact not_lt_of_ge hb hlt

#print axioms sharp_walk_period

end RailBridge.Subdivision
