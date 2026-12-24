import RootMass
import LevelBalance

/-!
# Alternative distributions at the same price levels

For each other distribution, add its mean state charge to the
change of the repair rate. Either this sum is positive at some
price level, or it is zero at all levels. The other distribution
can change all colors and select new repairs.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {w : E → ℝ}

/-- Finite summation by parts with an equality condition. -/
theorem level_sums (hw : ∀ e, 0 ≤ w e) (f : E → ℝ)
    (hle : ∀ t : ℝ, 0 ≤ t → (∑ e ∈ univ.filter (fun e => t < w e), f e) ≤ 0) :
    (∑ e, w e * f e) ≤ 0 ∧ (0 ≤ (∑ e, w e * f e) →
      ∀ t : ℝ, 0 ≤ t → (∑ e ∈ univ.filter (fun e => t < w e), f e) = 0) := by
  induction hn : (univ.filter (fun e => 0 < w e)).card using Nat.strong_induction_on
      generalizing w with
  | h n ih =>
    let P := univ.filter fun e => 0 < w e
    by_cases hp : P.Nonempty
    case neg =>
      have hz (e) : w e = 0 :=
        le_antisymm (not_lt.mp fun h => hp ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (hw e)
      simp [hz]
      intro t ht
      simp [not_lt.mpr ht]
    obtain ⟨d,hd,hmin⟩ := exists_min_image P w hp
    have hd' := (mem_filter.mp hd).2
    let v (e) := max 0 (w e - w d)
    have hv (t : ℝ) (ht : 0 ≤ t) :
        univ.filter (fun e => t < v e) = univ.filter (fun e => t + w d < w e) := by
      ext e
      simp [v,lt_max_iff,not_lt.mpr ht,lt_sub_iff_add_lt]
    have hlt : (univ.filter fun e => 0 < v e).card < n := by
      rw [← hn,hv _ le_rfl,zero_add]
      apply card_lt_card
      refine ⟨fun e he => mem_filter.mpr ⟨mem_univ _,hd'.trans (mem_filter.mp he).2⟩,?_⟩
      exact fun h => (lt_irrefl (w d)) (mem_filter.mp (h hd)).2
    have hs (e) : w e * f e = v e * f e + if e ∈ P then w d * f e else 0 := by
      by_cases he : e ∈ P
      · rw [if_pos he,show v e = w e - w d from max_eq_right (sub_nonneg.mpr (hmin e he))]
        ring
      have h0 := le_antisymm (not_lt.mp (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))) (hw e)
      simp [v,h0,he,neg_nonpos.mpr hd'.le]
    have he : (∑ e, w e * f e) = (∑ e, v e * f e) + w d * ∑ e ∈ P, f e := by
      simp only [hs,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
    obtain ⟨h₁,h₂⟩ := ih _ hlt (w := v) (fun _ => le_max_left _ _) (by
      intro t ht
      rw [hv _ ht]
      exact hle _ (add_nonneg ht hd'.le)) rfl
    have hP : (∑ e ∈ P, f e) ≤ 0 := hle 0 le_rfl
    have hn' := mul_nonpos_of_nonneg_of_nonpos hd'.le hP
    refine ⟨he.trans_le (add_nonpos h₁ hn'),?_⟩
    intro h0 t ht
    rcases le_or_gt (w d) t with ht'|ht'
    · have hk := h₂ (by linarith only [he,h0,hn']) (t - w d) (sub_nonneg.mpr ht')
      rwa [hv _ (sub_nonneg.mpr ht'),sub_add_cancel] at hk
    have heq : univ.filter (fun e => t < w e) = P := by
      ext e
      simp only [P,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ht.trans_lt h,fun h => ht'.trans_le (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
    rw [heq]
    apply hP.antisymm
    exact nonneg_of_mul_nonneg_right (by linarith only [h0,h₁,he] : 0 ≤ w d * ∑ e ∈ P, f e) hd'

theorem repair_load (w : E → ℝ) {J : Type} [Fintype J] (q : J → ℝ) (F : J → Finset E) :
    (∑ j, q j * ∑ e ∈ F j, w e) = ∑ e, w e * ∑ j, if e ∈ F j then q j else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset J))]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,mul_comm]

variable {V W I J : Type} [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype I] [Fintype J] {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E}
    {s : Fin 4} {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool}
    {H : I → Finset E} {q : J → ℝ} {y : J → E → Bool}

omit [Fintype W] [DecidableEq W] [Nonempty W] in
/-- One common repair with minimum price for a specified row. -/
theorem minimum_common_repair (hall : Connected G univ) (w : E → ℝ) (y : E → Bool) :
    ∃ F : Finset E, (∀ b, Connected G (color y b ∪ F)) ∧
      ∀ D, (∀ b, Connected G (color y b ∪ D)) → (∑ e ∈ F, w e) ≤ ∑ e ∈ D, w e := by
  classical
  let A := univ.filter fun F : Finset E => ∀ b, Connected G (color y b ∪ F)
  have ha : A.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,fun _ => connected_mono hall subset_union_right⟩⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image A (fun F => ∑ e ∈ F, w e) ha
  exact ⟨F,(mem_filter.mp hF).2,fun D hD => hmin D (mem_filter.mpr ⟨mem_univ _,hD⟩)⟩

namespace BalancedTest

variable (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ Y, Connected G Y ↔ Away g u Y)
include h hall hg

/-- If an alternative law has no larger total of rank and charge
at each level, it attains equality at all levels. Its repairs are free
to change at the time of the comparison. -/
theorem alternative_levels (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (hr : RootMass s q (fun i => cutState (y i ∘ r)))
    (hle : ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
      (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) ≤
        (ρ - (∑ j, q j * c (y j))/6) * P.card) :
    ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
      (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) =
        (ρ - (∑ j, q j * c (y j))/6) * P.card := by
  classical
  choose F hF hmin using fun j => minimum_common_repair hall w (y j)
  let β := ρ - (∑ j, q j * c (y j))/6
  let f (e : E) := (∑ j, if e ∈ F j then q j else 0) - β
  have hmean : 0 ≤ ∑ e, w e * f e := by
    have hbound := h.floor.alternative hq hy hr (F := F) (fun j b => (hg _).mp (hF j b))
    rw [h.prices.2] at hbound
    unfold f
    rw [show (∑ e, w e * ((∑ j, if e ∈ F j then q j else 0) - β)) =
        (∑ j, q j * ∑ e ∈ F j, w e) - β by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h.prices.2,one_mul,repair_load]]
    unfold β
    linarith only [hbound]
  have hcount (l : ℝ) (hl : 0 ≤ l) (P : Finset E) (hp : ∀ e, e ∈ P ↔ l < w e) :
      (∑ e ∈ P, f e) = (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) - β * P.card := by
    unfold f
    rw [sum_sub_distrib,← count_repairs,sum_const,nsmul_eq_mul,mul_comm _ β]
    refine congrArg (· - β * P.card) (sum_congr rfl fun j _ => ?_)
    rw [← Nat.cast_sum,minimum_repair_level hall hl hp (hF j) (hmin j)]
  have htotal (l : ℝ) (hl : 0 ≤ l) : (∑ e ∈ univ.filter (fun e => l < w e), f e) ≤ 0 := by
    rw [hcount l hl _ (by simp)]
    exact sub_nonpos.mpr (hle _ hl _ (by simp))
  intro l hl P hp
  have he := (level_sums h.prices.1 f htotal).2 hmean l hl
  rw [show univ.filter (fun e => l < w e) = P by ext; simp [hp],hcount l hl _ hp] at he
  exact sub_eq_zero.mp he

/-- Every alternative distribution of nonpositive charge must reach
the optimal repair rate on some nonempty level of the same prices. -/
theorem alternative_rank (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (hr : RootMass s q (fun i => cutState (y i ∘ r))) :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
      (ρ - (∑ j, q j * c (y j))/6) * P.card ≤
        ∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ) := by
  by_contra! hbad
  have hall' := h.alternative_levels hall hg hq hy hr (by
    intro l hl P hp
    by_cases hn : P.Nonempty
    · exact (hbad l P hl hp hn).le
    rw [not_nonempty_iff_eq_empty.mp hn]
    have hz (j b) := (repairRank_eq_zero_iff hall (color (y j) b) ∅).mpr (by
      rw [compl_empty]
      exact connected_mono hall subset_union_right)
    simp [hz])
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ e, w e) ≠ 0 by
    rw [h.prices.2]; norm_num)
  let P := univ.filter fun e => 0 < w e
  have hp (d) : d ∈ P ↔ 0 < w d := by simp [P]
  exact (not_lt.mpr (hall' 0 le_rfl P hp).ge)
    (hbad 0 P le_rfl hp ⟨e,(hp _).mpr (lt_of_le_of_ne (h.prices.1 e) he.symm)⟩)

end BalancedTest

#print axioms BalancedTest.alternative_levels
#print axioms BalancedTest.alternative_rank

end
end RailBridge.Paired
