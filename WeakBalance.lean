import CompareBalance

/-!
# Two exact separation rates at the contracted vertex

The weaker price inequality permits two signed coefficients at the
specified vertex. Both corresponding pairs must differ with probability
two thirds. Only one upper bound remains at this star.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem signed_coefficients {z : Fin 4 → ℝ}
    (hz : z 1 + z 2 + z 3 ≤ 0) (hz3 : z 0 + 2*z 3 ≤ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ b : Fin 6 → ℝ, (∀ i, 0 ≤ b i) ∧ b 0 = γ ∧ ∀ j,
      z j ≤ (b 1 - b 2) * (2 - 3 * stateDiff j 1) +
        (b 3 - b 4) * (2 - 3 * stateDiff j 2) - b 5 * (2 - 3 * stateDiff j 3) := by
  let a := (z 0 - 2*z 2 - 2*z 3)/6
  let c := (z 0 + 2*z 2)/6
  let d := -(z 0 + 2*z 3)/6
  have hd : 0 ≤ d := by unfold d; linarith
  have hp (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  refine ⟨![γ,max a 0,max (-a) 0,max c 0,max (-c) 0,d],?_,rfl,?_⟩
  · intro i
    fin_cases i <;> simp <;> assumption
  intro j
  change z j ≤ (max a 0 - max (-a) 0) * (2 - 3 * stateDiff j 1) +
    (max c 0 - max (-c) 0) * (2 - 3 * stateDiff j 2) - d * (2 - 3 * stateDiff j 3)
  rw [hp,hp]
  fin_cases j <;> simp +decide [stateDiff,a,c,d] <;> linarith

private theorem signed_bounds (a : Fin 6 → ℝ) (ha : ∀ j, 0 ≤ a j) :
    let Z (j) := (a 1 - a 2) * (2 - 3 * stateDiff j 1) +
      (a 3 - a 4) * (2 - 3 * stateDiff j 2) - a 5 * (2 - 3 * stateDiff j 3)
    Z 1 + Z 2 + Z 3 = 0 ∧ Z 0 + 2 * Z 3 = -6 * a 5 ∧ Z 0 + 2 * Z 3 ≤ 0 := by
  simp +decide [stateDiff]
  constructor
  · ring
  constructor
  · ring
  linarith only [ha 5]

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {f : E} {r q : Fin 4 → E} {s k : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {z : Fin 4 → ℝ}

omit [Fintype E] [DecidableEq E] in
private theorem put_star (D : V → (E → Bool) → ℝ) (h : D t = fun _ => 0)
    (Z : (E → Bool) → ℝ) (y : E → Bool) :
    (∑ v, (if v = t then Z else D v) y) = (∑ v, D v y) + Z y := by
  have he (v) : (if v = t then Z else D v) y = D v y + if v = t then Z y else 0 := by
    by_cases hv : v = t <;> simp [hv,h]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

omit [Fintype V] in
private theorem expected_pair {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    {x : I → E → Bool} (hx : ∀ i, Parity g (x i))
    (hq : Function.Injective q) (hi : univ.image q = star g t) (j : Fin 4) (hj : j ≠ 0) :
    (∑ i, p i * (2 - 3 * stateDiff (cutState (x i ∘ q)) j)) =
      2 - 3 * sep p x (q 0) (q j) := by
  rw [← comparison_mean hp]
  refine sum_congr rfl fun i _ => ?_
  have he := hx i t
  rw [← hi,sum_image hq.injOn] at he
  rw [stateDiff.read (x i ∘ q) he j hj]
  rfl

/-- A weak star gives two exact rates and one upper bound.
The optimized comparison coefficient can vanish in this case. -/
theorem weak_balance (h4 : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ d, (g d).1 ≠ (g d).2) (h6 : SixCuts g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (ht : t ≠ u) (he : r k ≠ f) (hf : f ∈ star g t) (hw : ∀ d, 0 ≤ w d)
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v)) (hu : C u = fun _ => 0)
    (hq : Function.Injective q) (hq' : univ.image q = star g t)
    (hz : z 1 + z 2 + z 3 ≤ 0) (hz3 : z 0 + 2*z 3 ≤ 0)
    (hread : ∀ y, C t y = z (cutState (y ∘ q))) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbad : ∀ i y F, testRows g u r s i y F →
      0 < ∑ j, (rowExcess w C (y j) (F j) + γ * (2 - 3 * diff (y j (r k)) (y j f)))) :
    ∃ (W : E → ℝ) (D : V → (E → Bool) → ℝ) (Z : Fin 4 → ℝ) (l ρ : ℝ)
      (J : Type) (_ : Fintype J) (p : J → ℝ) (x : J → E → Bool) (H : J → Finset E),
      (∀ v, v ≠ t → StarPrice (star g v) (D v)) ∧ D u = (fun _ => 0) ∧
      Z 1 + Z 2 + Z 3 = 0 ∧ Z 0 + 2 * Z 3 ≤ 0 ∧
      (∀ y, D t y = Z (cutState (y ∘ q))) ∧ 0 ≤ l ∧
      BalancedTest g u r s W (fun y => (∑ v, D v y) + l * (2 - 3 * diff (y (r k)) (y f)))
        ρ p x H ∧ TightStars g {u,t} D p x ∧
      2/3 ≤ sep p x (r k) f ∧ (0 < l → sep p x (r k) f = 2/3) ∧
      sep p x (q 0) (q 1) = 2/3 ∧ sep p x (q 0) (q 2) = 2/3 ∧
      sep p x (q 0) (q 3) ≤ 2/3 ∧ (Z 0 + 2 * Z 3 ≠ 0 → sep p x (q 0) (q 3) = 2/3) := by
  classical
  letI : Nonempty E := ⟨f⟩
  let C₀ (v) := if v = t then fun _ => 0 else C v
  have hC₀ (v) : StarPrice (star g v) (C₀ v) := by
    unfold C₀
    split
    · exact StarPrice.zero (hg.degree v)
    exact hC _ ‹_›
  have h0 : ∀ v ∈ ({u,t} : Finset V), C₀ v = fun _ => 0 := by
    simp [C₀,hu,ht.symm]
  let R (j : Fin 4) (y : E → Bool) := 2 - 3 * stateDiff (cutState (y ∘ q)) j
  let L (i : Fin 6) (y : E → Bool) :=
    ![2 - 3 * diff (y (r k)) (y f),R 1 y,-R 1 y,R 2 y,-R 2 y,-R 3 y] i
  let Z (a : Fin 6 → ℝ) (j) := (a 1 - a 2) * (2 - 3 * stateDiff j 1) +
    (a 3 - a 4) * (2 - 3 * stateDiff j 2) - a 5 * (2 - 3 * stateDiff j 3)
  let B (a : Fin 6 → ℝ) (y : E → Bool) := Z a (cutState (y ∘ q))
  have hs (a : Fin 6 → ℝ) (y) : (∑ i, a i * L i y) =
      B a y + a 0 * (2 - 3 * diff (y (r k)) (y f)) := by
    simp [L,R,B,Z,Fin.sum_univ_six]
    ring
  have hfree (D : V → (E → Bool) → ℝ) (hD : ∀ v, StarPrice (star g v) (D v))
      (hd : ∀ v ∈ ({u,t} : Finset V), D v = fun _ => 0)
      (a : Fin 6 → ℝ) (ha : ∀ j, 0 ≤ a j) :
      ∃ i y F, testRows g u r s i y F ∧
        (∑ k, ((∑ v, D v (y k)) + ∑ j, a j * L j (y k))) ≤ 0 := by
    have hd' := hd t (by simp)
    have hu' := hd u (by simp)
    obtain ⟨i,y,F,hy,hfee⟩ := unpriced_comparison h4 hg hl h6 hr hi s ht he hf
      (C := fun v => if v = t then B a else D v)
      (fun v hv => by simpa [hv] using hD v)
      ⟨q,hq,hq',Z a,(signed_bounds a ha).1.le,by simp [B]⟩
      (by simp [ht.symm,hu']) (a 0)
    refine ⟨i,y,F,hy,?_⟩
    simpa only [put_star D hd',hs,add_assoc] using hfee
  obtain ⟨b,hb,hb0,hbz⟩ := signed_coefficients hz hz3 hγ
  have hfail (i y F) (hy : testRows g u r s i y F) :
      0 < ∑ j, (rowExcess w C₀ (y j) (F j) + ∑ a, b a * L a (y j)) := by
    have hp (x) : (∑ v, C v x) = (∑ v, C₀ v x) + C t x := by
      rw [← put_star C₀ (t := t) (by simp [C₀])]
      exact sum_congr rfl fun v _ => by by_cases hv : v = t <;> simp [C₀,hv]
    refine (hbad i y F hy).trans_le (sum_le_sum fun j _ => ?_)
    rw [rowExcess,rowExcess,hp,hread,hs,hb0]
    have hz' : z (cutState (y j ∘ q)) ≤ B b (y j) := hbz _
    linarith only [hz']
  obtain ⟨W,D,a,ρ,J,hJ,p,x,H,hD,hd,ha,htest,hlo,heq,hstars⟩ :=
    balanced_obstruction hC₀ h0 L hb hfree hw hfail
  let D' (v) := if v = t then B a else D v
  have hpay (y) : ((∑ v, D v y) + ∑ j, a j * L j y) =
      (∑ v, D' v y) + a 0 * (2 - 3 * diff (y (r k)) (y f)) := by
    unfold D'
    rw [hs,put_star D (hd t (by simp)),add_assoc]
  rw [show (fun y => (∑ v, D v y) + ∑ j, a j * L j y) = _ from funext hpay] at htest
  obtain ⟨hsum,hz5,h3⟩ := signed_bounds a ha
  refine ⟨W,D',Z a,a 0,ρ,J,hJ,p,x,H,fun v hv => by simpa [D',hv] using hD v,
    by simp [D',ht.symm,hd u (by simp)],hsum,h3,by simp [D',B],ha _,htest,?_,?_⟩
  · intro v hv
    have hv' : v ≠ t := fun h => hv (by simp [h])
    simpa only [D',if_neg hv'] using hstars v hv
  have hc : (∑ i, p i * L 0 (x i)) = 2 - 3 * sep p x (r k) f :=
    comparison_mean htest.mass x _ _
  have hray (j) (hj : j ≠ 0) : (∑ i, p i * R j (x i)) = 2 - 3 * sep p x (q 0) (q j) :=
    expected_pair htest.mass htest.even hq hq' _ hj
  have hneg (j) (hj : j ≠ 0) : (∑ i, p i * -R j (x i)) = -(2 - 3 * sep p x (q 0) (q j)) := by
    simp only [mul_neg,sum_neg_distrib,hray j hj]
  have h1 : (∑ i, p i * L 1 (x i)) = 2 - 3 * sep p x (q 0) (q 1) := hray 1 (by decide)
  have h2 : (∑ i, p i * L 2 (x i)) = -(2 - 3 * sep p x (q 0) (q 1)) := hneg 1 (by decide)
  have h3 : (∑ i, p i * L 3 (x i)) = 2 - 3 * sep p x (q 0) (q 2) := hray 2 (by decide)
  have h4 : (∑ i, p i * L 4 (x i)) = -(2 - 3 * sep p x (q 0) (q 2)) := hneg 2 (by decide)
  have h5 : (∑ i, p i * L 5 (x i)) = -(2 - 3 * sep p x (q 0) (q 3)) := hneg 3 (by decide)
  refine ⟨by linarith only [hc,hlo 0],fun h => by linarith only [hc,heq 0 h],
    by linarith only [h1,h2,hlo 1,hlo 2],by linarith only [h3,h4,hlo 3,hlo 4],
    by linarith only [h5,hlo 5],?_⟩
  intro hn
  have hh : 0 < a 5 := (ha _).lt_of_ne (fun h => hn (hz5.trans (by rw [← h,mul_zero])))
  linarith only [h5,heq 5 hh]

#print axioms weak_balance

end
end RailBridge.Paired
