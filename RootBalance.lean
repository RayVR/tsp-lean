import StarBalance

/-!
# One obstruction that balances all stars and all positive edges

Extra charges represent the comparison and, when necessary,
the price of a specified star. Each has a nonnegative multiplier.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}
omit [Fintype E] [DecidableEq E] in

/-- The two signs at the mark force equality. A strict price
inequality at another split forces equality for its pair too. -/
private theorem star_equalities {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    {x : I → E → Bool} {d : Fin 4 → E} {m : Fin 4} (hm : m ≠ 0)
    {a Z : Fin 4 → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hZ : ∀ j, j ≠ 0 → j ≠ m → Z 0 + 2 * Z j = -6 * a j)
    {F : Fin 4 → (E → Bool) → ℝ}
    (hF : ∀ i, F 0 (x i) = 2 - 3 * diff (x i (d 0)) (x i (d m)) ∧
      ∀ j, j ≠ 0 → F j (x i) = 3 * diff (x i (d 0)) (x i (d j)) - 2)
    (hle : ∀ j, (∑ i, p i * F j (x i)) ≤ 0)
    (heq : ∀ j, 0 < a j → (∑ i, p i * F j (x i)) = 0) :
    sep p x (d 0) (d m) = 2/3 ∧
    ∀ j, j ≠ 0 → sep p x (d 0) (d j) ≤ 2/3 ∧
      (Z 0 + 2 * Z j ≠ 0 → sep p x (d 0) (d j) = 2/3) := by
  have lower := hle 0
  simp only [(fun i => (hF i).1),mul_sub,sum_sub_distrib,← sum_mul,hp.2,
    mul_left_comm (p _) (3:ℝ),← mul_sum] at lower
  have hupper (j : Fin 4) (hj : j ≠ 0) : (∑ i, p i * F j (x i)) =
      3 * sep p x (d 0) (d j) - 2 := by
    simp only [(fun i => (hF i).2 j hj),mul_sub,sum_sub_distrib,← sum_mul,hp.2,
      mul_left_comm (p _) (3:ℝ),← mul_sum,sep,rate,one_mul]
  have h₁ : 2/3 ≤ sep p x (d 0) (d m) := by unfold sep rate; linarith only [lower]
  have h₂ (j : Fin 4) (hj : j ≠ 0) : sep p x (d 0) (d j) ≤ 2/3 := by linarith only [hupper j hj,hle j]
  have he := le_antisymm (h₂ m hm) h₁
  refine ⟨he,fun j hj => ⟨h₂ j hj,fun h => ?_⟩⟩
  by_cases hne : j = m
  · exact hne ▸ he
  have hpos : 0 < a j := lt_of_le_of_ne (ha _) (fun hh =>
    h (by rw [hZ j hj hne,← hh,mul_zero]))
  linarith only [heq j hpos,hupper j hj]

/-- All ordinary stars have mean charge zero. A strict pair inequality
at a split forces its separation rate to equal two thirds. -/
def TightStars (g : E → V × V) (T : Finset V) (D : V → (E → Bool) → ℝ)
    (p : I → ℝ) (x : I → E → Bool) : Prop :=
  ∀ v ∉ T, (∑ i, p i * D v (x i)) = 0 ∧
    ∃ (d : Fin 4 → E) (m : Fin 4) (Z : Fin 4 → ℝ),
      Function.Injective d ∧ univ.image d = star g v ∧ m ≠ 0 ∧
      PriceBound Z ∧ Z 1 + Z 2 + Z 3 = 0 ∧ (∀ y, D v y = Z (cutState (y ∘ d))) ∧
      (∀ j, j ≠ 0 → j ≠ m → Z 0 + 2 * Z j ≤ 0) ∧ sep p x (d 0) (d m) = 2/3 ∧
      ∀ j, j ≠ 0 → sep p x (d 0) (d j) ≤ 2/3 ∧
        (Z 0 + 2 * Z j ≠ 0 → sep p x (d 0) (d j) = 2/3)

variable {K : Type} [Fintype K]

omit [Fintype E] [DecidableEq E] in
private theorem sum_charges (a : ((V × Fin 4) ⊕ K) → ℝ) (T : Finset V)
    (F : V → Fin 4 → (E → Bool) → ℝ) (L : K → (E → Bool) → ℝ) (y : E → Bool) :
    (∑ j, a j * (match j with
      | .inl (v,k) => if v ∈ T then 0 else F v k y
      | .inr k => L k y)) =
      (∑ v, if v ∈ T then 0 else ∑ k, a (.inl (v,k)) * F v k y) +
        ∑ k, a (.inr k) * L k y := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun v _ => by by_cases h : v ∈ T <;> simp [h]

/-- The local prices at the optimum have split sum zero. All marked
differences occur with probability two thirds. All positive edges
have the same repair probability, strictly above one sixth. -/
theorem balanced_obstruction [Nonempty E] {C : V → (E → Bool) → ℝ}
    {T : Finset V} (hC : ∀ v, StarPrice (star g v) (C v))
    (hT : ∀ v ∈ T, C v = fun _ => 0) (L : K → (E → Bool) → ℝ)
    {b₀ : K → ℝ} (hb₀ : ∀ j, 0 ≤ b₀ j)
    (hzero : ∀ D : V → (E → Bool) → ℝ, (∀ v, StarPrice (star g v) (D v)) →
      (∀ v ∈ T, D v = fun _ => 0) → ∀ l : K → ℝ, (∀ j, 0 ≤ l j) →
      ∃ i x H, testRows g u r s i x H ∧
        (∑ k, ((∑ v, D v (x k)) + ∑ j, l j * L j (x k))) ≤ 0)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hbad : ∀ i x H, testRows g u r s i x H →
      0 < ∑ k, (rowExcess w C (x k) (H k) + ∑ j, b₀ j * L j (x k))) :
    ∃ (W : E → ℝ) (D : V → (E → Bool) → ℝ) (l : K → ℝ) (ρ : ℝ)
      (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
      (∀ v, StarPrice (star g v) (D v)) ∧ (∀ v ∈ T, D v = fun _ => 0) ∧
      (∀ j, 0 ≤ l j) ∧
      BalancedTest g u r s W (fun y => (∑ v, D v y) + ∑ j, l j * L j y) ρ p x H ∧
      (∀ j, (∑ i, p i * L j (x i)) ≤ 0) ∧
      (∀ j, 0 < l j → (∑ i, p i * L j (x i)) = 0) ∧ TightStars g T D p x := by
  classical
  choose d m F b hd hi hm hb hmajor hF hc using fun v => (hC v).coordinates
  let J := (V × Fin 4) ⊕ K
  let z (j : J) (y : E → Bool) := match j with
    | .inl (v,k) => if v ∈ T then 0 else F v k y
    | .inr k => L k y
  let A (a : J → ℝ) (v : V) (k : Fin 4) := a (.inl (v,k))
  let B (a : J → ℝ) (v : V) (y : E → Bool) :=
    if v ∈ T then 0 else ∑ k, A a v k * F v k y
  have he (a : J → ℝ) (y : E → Bool) : (∑ j, a j * z j y) =
      (∑ v, B a v y) + ∑ j, a (.inr j) * L j y := sum_charges a T F L y
  have ht (a : J → ℝ) (v : V) (hv : v ∈ T) : B a v = fun _ => 0 := by simp [B,hv]
  have hil (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (v) : StarPrice (star g v) (B a v) := by
    by_cases hv : v ∈ T
    · rw [ht a v hv,← hT v hv]
      exact hC v
    obtain ⟨Z,hZ,_,_,h⟩ := hc v (A a v) (fun j => ha _)
    exact ⟨d v,hd v,hi v,Z,hZ,fun y => (if_neg hv).trans (h y)⟩
  have hfeas (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
      ∃ i x H, testRows g u r s i x H ∧ (∑ k, ∑ j, a j * z j (x k)) ≤ 0 := by
    simp_rw [he]
    exact hzero _ (hil a ha) (ht a) _ (fun j => ha (.inr j))
  let a₀ : J → ℝ
    | .inl (v,j) => b v j
    | .inr j => b₀ j
  have ha₀ : ∀ j, 0 ≤ a₀ j := by rintro (⟨v,j⟩|j); exact hb v j; exact hb₀ j
  have hpay (i y H) (hy : testRows g u r s i y H) :
      3 * (∑ e, w e) < ∑ k, (6 * (∑ e ∈ H k, w e) + ∑ j, a₀ j * z j (y k)) := by
    have he' (x) : (∑ v, C v x) + (∑ j, b₀ j * L j x) ≤ ∑ j, a₀ j * z j x := by
      rw [he]
      refine add_le_add (sum_le_sum fun v _ => ?_) le_rfl
      by_cases hv : v ∈ T
      · rw [hT v hv,ht a₀ v hv]
      exact (hmajor v x).trans_eq (if_neg hv).symm
    have hh := hbad i y H hy
    simp only [rowExcess,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at hh ⊢
    have hl := sum_le_sum (s := univ) fun k _ => he' (y k)
    rw [sum_add_distrib] at hl
    linarith only [hh,hl]
  obtain ⟨W,a,ρ,I,hI,p,x,H,ha,htest,hz,hze⟩ := balance_test z hfeas hw ha₀ hpay
  rw [show (fun y => ∑ j, a j * z j y) = _ from funext (he a)] at htest
  refine ⟨W,B a,fun j => a (.inr j),ρ,I,hI,p,x,H,hil a ha,ht a,fun _ => ha _,htest,
    fun j => hz (.inr j),fun j => hze (.inr j),?_⟩
  intro v hv
  constructor
  · simp only [B,if_neg hv]
    rw [mean_exchange p (A a v) (fun i j => F v j (x i))]
    apply sum_eq_zero
    intro j _
    rcases (ha (.inl (v,j))).eq_or_lt with hh|hh
    · simp [A,← hh]
    have hx : (∑ i, p i * F v j (x i)) = 0 := by simpa [z,hv] using hze _ hh
    rw [hx,mul_zero]
  obtain ⟨Z,hZ,hZ',hcut,hread⟩ := hc v (A a v) (fun k => ha _)
  refine ⟨d v,m v,Z,hd v,hi v,hm v,hZ,hZ',fun y => (if_neg hv).trans (hread y),?_,?_⟩
  · intro j hj hne
    rw [hcut j hj hne]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (ha _)
  exact star_equalities htest.mass (hm v) (fun k => ha (.inl (v,k))) hcut
    (fun i => hF v (x i) (htest.even i v))
    (fun j => by simpa [z,hv] using hz (.inl (v,j)))
    (fun j h => by simpa [z,hv] using hze (.inl (v,j)) h)

#print axioms balanced_obstruction

end
end RailBridge.Paired
