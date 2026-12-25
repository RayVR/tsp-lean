import LevelTrade

/-!
# The charge after subtraction of the excess of each row

Select the cheapest row in each root state. Subtract the difference in
cost from the charge of each coloring. All rows with minimum repairs
then cost the same in a fixed root state. The new charge retains
the original lower bound on the cost of a triple.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype I] {g : E → V × V} {G : E → W × W}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {c : (E → Bool) → ℝ}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {a d y z : E → Bool} {δ : ℝ}

/-- Price differences for fixed root state equal the changes in
minimum repair price, with the opposite sign. -/
structure LevelCharge (g : E → V × V) (G : E → W × W) (u : V)
    (r : Fin 4 → E) (s : Fin 4) (w : E → ℝ) (c : (E → Bool) → ℝ) (δ : ℝ) : Prop where
  total : ∑ e, w e = 1
  floor : TestFloor g u r s w c δ
  change : ∀ a y, Parity g a → Parity g y → cutState (y ∘ r) = cutState (a ∘ r) →
    ∃ f : E → ℝ, c a - c y = 6 * ∑ e, w e * f e ∧
      ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
        (∑ e ∈ P, f e) = (∑ b, (repairRank G (color y b) P : ℝ)) -
          ∑ b, (repairRank G (color a b) P : ℝ)

/-- One reduction of the charge applies to all alternative distributions.
The charge stays fixed in every row of positive mass. -/
theorem BalancedTest.level_charge [Fintype W] [DecidableEq W] [Nonempty W]
    (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ Y, Connected G Y ↔ Away g u Y) :
    ∃ B, LevelCharge g G u r s w B (6 * ρ - 1) ∧
      (∀ y, B y ≤ c y) ∧ ∀ i, 0 < p i → B (x i) = c (x i) := by
  classical
  choose R hR hmin using minimum_common_repair hall w
  let A (y : E → Bool) := 6 * (∑ e ∈ R y, w e) + c y
  let F (y : E → Bool) := univ.filter fun z =>
    (Parity g y → Parity g z) ∧ cutState (z ∘ r) = cutState (y ∘ r)
  have hm (y) : y ∈ F y := by simp [F]
  choose Z hZ hbest using fun y => exists_min_image (F y) A ⟨y,hm y⟩
  have he (y) : (Parity g y → Parity g (Z y)) ∧ cutState (Z y ∘ r) = cutState (y ∘ r) :=
    (mem_filter.mp (hZ y)).2
  let B (y) := A (Z y) - 6 * (∑ e ∈ R y, w e)
  have hle (y) : B y ≤ c y := sub_le_iff_le_add'.mpr (hbest y y (hm y))
  have hfix (i) (hi : 0 < p i) : B (x i) = c (x i) := by
    obtain ⟨_,hs,ho⟩ := h.optimal i hi
    have hc := ho (Z (x i)) _ ((he _).1 (h.even i))
      (fun b => (hg _).mp (hR (Z (x i)) b)) (by rw [(he _).2]; exact hs)
    have hm' := hmin (x i) _ (fun b => (hg _).mpr (h.away i b))
    refine le_antisymm (hle _) ?_
    unfold B A
    linarith only [hc,hm']
  refine ⟨B,⟨h.prices.2,⟨h.prices.1,?_⟩,?_⟩,hle,hfix⟩
  · intro j y D hy
    have hz : testRows g u r s j (Z ∘ y) (R ∘ Z ∘ y) :=
      ⟨hy.1,fun k => (he _).1 (hy.2.1 k),fun k b => (hg _).mp (hR _ b),
        fun k => (he _).2.trans (hy.2.2.2 k)⟩
    refine (h.floor.lower _ _ _ hz).trans (sum_le_sum fun k _ => ?_)
    have hm' := hmin (y k) _ (fun b => (hg _).mpr (hy.2.2.1 k b))
    dsimp only [Function.comp_apply,B,A]
    linarith only [hm']
  intro a y ha hy hr
  have hsame : F y = F a := by simp [F,ha,hy,hr]
  have hc : A (Z a) = A (Z y) := le_antisymm
    (hbest _ _ (hsame ▸ hZ y : Z y ∈ F a)) (hbest _ _ (hsame.symm ▸ hZ a : Z a ∈ F y))
  refine ⟨fun e => (if e ∈ R y then 1 else 0) - (if e ∈ R a then 1 else 0),?_,?_⟩
  · simp only [B,hc,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    ring
  intro l hl P hp
  rw [← Nat.cast_sum,← Nat.cast_sum,minimum_repair_level hall hl hp (hR a) (hmin a),
    minimum_repair_level hall hl hp (hR y) (hmin y)]
  simp only [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,
    inter_comm P]

#print axioms BalancedTest.level_charge

/-- A bound on the change in total deficit per paid edge at each level
bounds the drop in total charge. Equality requires equality at each level. -/
theorem LevelCharge.pair_levels (h : LevelCharge g G u r s w c δ)
    (ha : Parity g a) (hd : Parity g d) (hy : Parity g y) (hz : Parity g z)
    (hr : cutState (y ∘ r) = cutState (a ∘ r))
    (ht : cutState (z ∘ r) = cutState (d ∘ r)) (β : ℝ)
    (hle : ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
      (∑ b, ((repairRank G (color y b) P : ℝ) + repairRank G (color z b) P)) ≤
      (∑ b, ((repairRank G (color a b) P : ℝ) + repairRank G (color d b) P)) + β * P.card) :
    c a + c d ≤ c y + c z + 6 * β ∧ (c y + c z + 6 * β ≤ c a + c d →
      ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
      (∑ b, ((repairRank G (color y b) P : ℝ) + repairRank G (color z b) P)) =
      (∑ b, ((repairRank G (color a b) P : ℝ) + repairRank G (color d b) P)) + β * P.card) := by
  obtain ⟨f,hf,hf'⟩ := h.change a y ha hy hr
  obtain ⟨k,hk,hk'⟩ := h.change d z hd hz ht
  simp only [sum_add_distrib] at hle ⊢
  have htotal (l : ℝ) (hl : 0 ≤ l) :
      (∑ e ∈ univ.filter (fun e => l < w e), (f e + k e - β)) ≤ 0 := by
    rw [sum_sub_distrib,sum_add_distrib,hf' l hl _ (by simp),hk' l hl _ (by simp),
      sum_const,nsmul_eq_mul,mul_comm _ β]
    linarith only [hle l hl (univ.filter fun e => l < w e) (by simp)]
  obtain ⟨hs,he⟩ := level_sums h.floor.nonneg (fun e => f e + k e - β) htotal
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,h.total,one_mul] at hs he
  refine ⟨by linarith only [hs,hf,hk],fun hc l hl P hp => ?_⟩
  have hh := he (by linarith only [hf,hk,hc]) l hl
  rw [show univ.filter (fun e => l < w e) = P by ext; simp [hp],hf' l hl P hp,hk' l hl P hp,
    sum_const,nsmul_eq_mul,mul_comm _ β] at hh
  linarith only [hh]

#print axioms LevelCharge.pair_levels

end
end RailBridge.Paired
