import LayerMetric
import UniformBound
import RealTourExchange

/-!
# The exact metric bound from approximate tests with cyclic symmetry

For each orbit count n and each accuracy q, test one period m and one price scale k.
Both must be at least q. The additive error per city is k/q.
-/

namespace RailBridge.Layers

open Finset FractionalCuts CutObjectives TSPRealTours
noncomputable section

variable {V I : Type}

def rotate (σ : Equiv.Perm I) (p : I × V) : I × V := (σ p.1, p.2)

theorem rotate_eq (σ : Equiv.Perm I) (p q : I × V) :
    rotate σ p = rotate σ q ↔ p = q := by
  simp [rotate,Prod.ext_iff]

theorem point_rotate [DecidableEq V] [DecidableEq I] (σ : Equiv.Perm I)
    (r : V) (S : Finset V) (x : V → V → ℝ) (p q : I × V) :
    point σ r S x (rotate σ p) (rotate σ q) = point σ r S x p q := by
  have h (a b i) : (shift σ r S a b).symm (σ i) = σ ((shift σ r S a b).symm i) := by
    unfold shift
    split <;> simp
  simp only [rotate,point,h,Equiv.apply_eq_iff_eq]

theorem price_rotate [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) (r : V)
    (c : V → V → ℝ) (p q : I × V) :
    price r c (rotate σ p) (rotate σ q) = price r c p q := by
  symm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  simp [project,rotate]

/-- Test one order and one integer price scale at each requested accuracy.
The point and the cost table have the same rotation. The tour can break this symmetry. -/
def SparseTest (ρ : ℝ) (d : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ q : ℕ, 2 ≤ q →
    ∃ k m : ℕ, q ≤ k ∧ q ≤ m ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (r : Fin m × V) (y : Fin m × V → Fin m × V → ℝ), SubtourFeasible y →
      (∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)) →
      (∀ i j, y (rotate (finRotate m) i) (rotate (finRotate m) j) = y i j) →
      ∀ z : Fin m × V → Bool, (∀ i j, z i = z j → y i j = 0) →
      ∀ f : Fin m × V → Fin m × V → ℕ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, i ≠ j → 0 < f i j) → (∀ i j l, f i l ≤ f i j + f j l) →
      (∀ i j, f i j ≤ k+1) →
      (∀ i j, f (rotate (finRotate m) i) (rotate (finRotate m) j) = f i j) →
      ∃ l, IsTour r l ∧ pathCost (fun i j => (f i j : ℝ)) r l r ≤
        ρ * objective (fun i j => (f i j : ℝ)) y + (k : ℝ) * m * n / q

private theorem strict_gain {ρ t n q k m : ℝ} (hρ : 0 ≤ ρ) (hn : 0 ≤ n)
    (hq : 0 < q) (hk : q ≤ k) (hm : 0 < m) (hg : (ρ + 1) * n < q * (t - ρ)) :
    ρ * (k * m + m * n) + k * m * n / q < k * (m * t) := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hq]
  have h₁ := mul_lt_mul_of_pos_left hg (mul_pos (hq.trans_le hk) hm)
  have h₂ := mul_le_mul_of_nonneg_right hk (show 0 ≤ ρ * m * n by positivity)
  linarith only [h₁,h₂]

/-- Approximate tests on periodic tables suffice for exact bounds on all uniform inputs. -/
theorem uniform_iff_sparse {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ} (hd : 0 < d) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ)) →
      ∀ z : V → Bool, (∀ i j, z i = z j → x i j = 0) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    SparseTest ρ d := by
  constructor
  · intro H n hn q hq
    refine ⟨q,q,le_rfl,le_rfl,?_⟩
    intro V _ _ hv r y hy hu _ z hz f hs h₀ _ ht _ _
    have hw : 3 ≤ Fintype.card (Fin q × V) := by
      rw [Fintype.card_prod,Fintype.card_fin,hv]
      exact hn.trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨l,hl,he⟩ := H _ hw r y hy hu z hz (fun i j => (f i j : ℝ))
      (fun i j => by dsimp only; rw [hs]) (fun i => by simp [h₀]) (fun i j => by positivity)
      (fun i j k => by dsimp only; exact_mod_cast ht i j k)
    exact ⟨l,hl,he.trans (le_add_of_nonneg_right (by positivity))⟩
  intro H V _ _ hn r x hx hu z hz D hDs hD₀ hDn hDt
  classical
  by_contra! hgap
  obtain ⟨c,t,h₀,hs,hp,ht,hX,hgt,hmin,_,_⟩ :=
    metric_maximum hn r hx D hD₀ hDs hDn hDt ρ hgap
  have hb (a b) : 2 * c a b ≤ 1 := (metric_edge_bound hx c h₀ hs ht a b).trans_eq hX
  have hC (l) (hl : IsTour r l) : t ≤ pathCost c r l r := by
    obtain ⟨w,hw,he⟩ := TourHull.mem_of_tour hn hl
    exact (hmin w hw).trans_eq (he c hs)
  obtain ⟨a,ha⟩ := exists_nat_gt ((ρ + 1) * Fintype.card V / (t - ρ))
  let q := a + 2
  have hq : 2 ≤ q := by unfold q; omega
  have hg : (ρ + 1) * Fintype.card V < q * (t - ρ) := by
    apply (div_lt_iff₀ (sub_pos.mpr hgt)).mp
    exact ha.trans_le (by exact_mod_cast (show a ≤ q by unfold q; omega))
  obtain ⟨k,m,hk,hm,h⟩ := H _ hn q hq
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S,_,_,hS⟩ := half_neighbors hx r hd hu
  let y := point (finRotate m) r S x
  have hy : SubtourFeasible y := point_feasible hx hS (fin_rotate_constant (hq.trans hm))
  have hyu (i j) : y i j = 0 ∨ y i j = 1 / (d : ℝ) := by
    unfold y point
    split
    · exact hu i.2 j.2
    exact Or.inl rfl
  have hyz (i j) (he : z i.2 = z j.2) : y i j = 0 := by simp [y,point,hz _ _ he]
  let C : Fin m × V → Fin m × V → ℝ := price r c
  have cs (i j) : C i j = C j i := sum_congr rfl fun _ _ => hs _ _
  have cd (i) : C i i = 0 := by simp [C,price,h₀]
  have cn (i j) : 0 ≤ C i j := sum_nonneg fun _ _ => hp _ _
  have ct (i j w) : C i w ≤ C i j + C j w := by
    simp only [C,price,← sum_add_distrib]
    exact sum_le_sum fun _ _ => ht _ _ _
  obtain ⟨f,fs,fd,fp,ft,fb,fr,hf⟩ := integer_prices k cs cd cn ct (price_le h₀ hb r)
  let R : Fin m × V := (⟨0,by omega⟩,r)
  obtain ⟨l,hl,he⟩ := h V rfl R y hy hyu (point_rotate _ _ _ _) (fun i => z i.2) hyz
    f fs fd fp ft fb (fun i j => fr _ _ _ _ (rotate_eq _ _ _) (price_rotate _ _ _ _ _))
  have hval : objective C y = (m : ℝ) := by
    rw [show objective C y = _ from price_value (finRotate m) r S x h₀,
      Fintype.card_fin,hX,mul_one]
  have hcost := rounded_value hy (fun i j => (hf i j).2)
  rw [hval,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hcost
  have hpath := pathCost_mono (fun i j => (k:ℝ) * C i j) (fun i j => (f i j : ℝ))
    (fun i j => (hf i j).1) R l R
  rw [pathCost_const_mul] at hpath
  have hlow := price_lower ht hC hl
  rw [Fintype.card_fin] at hlow
  apply (strict_gain (k := k) (m := m) hρ (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < q by omega))
    (by exact_mod_cast hk) (by exact_mod_cast (show 0 < m by omega)) hg).not_le
  exact (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg k)).trans
    (hpath.trans (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcost hρ) _)))

/-- In particular, d = 2 gives exactly the half-integral conjecture at ρ = 4/3. -/
theorem fixed_iff_sparse {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ} (hd : 0 < d) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (d : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    SparseTest ρ d :=
  (Join.fixed_denominator_iff ρ d hd).trans (uniform_iff_sparse hρ hd)

/-- Any lower limit on the denominator gives the same unrestricted metric bound. -/
theorem metric_iff_sparse {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℕ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    ∀ d : ℕ, b < d → SparseTest ρ d := by
  rw [Join.metric_iff_uniform_bipartite ρ b]
  exact forall_congr' fun d => forall_congr' fun hd => uniform_iff_sparse hρ (by omega)

#print axioms uniform_iff_sparse
#print axioms fixed_iff_sparse
#print axioms metric_iff_sparse

end
end RailBridge.Layers
