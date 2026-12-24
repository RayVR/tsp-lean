import RecolorGain
import ColorBoundaries
import JointFee
import LiveRoot

/-!
# Recoloring costs at an optimum

The two forests omit more than a third of the paid edges on average.
A single mean price vector applies to all alternative rows.
Its total cost is twice the difference between a minimum tree cost
and the optimal repair rate.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {w : E → ℝ} {g : E → V × V} {u : V}
    {c : (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ}

theorem interior_rank_half {A : E → Option V × Option V} (hg : Quartic A) (o : V)
    (P : Finset E) : 2 * (repairRank (interior A o) ∅ P : ℝ) ≤ P.card := by
  letI : Nonempty V := ⟨o⟩
  have hr := parts_repair (interior_connected hg o) ∅ P
  rw [empty_union] at hr
  have h : 2 * (((clusters (interior A o) (univ \ P) univ).parts.card : ℝ) - 1)
      ≤ P.card := free_part_count hg o P
  rw [← compl_eq_univ_sdiff,hr] at h
  push_cast at h
  simpa using h

theorem interior_fee_half {A : E → Option V × Option V} (hg : Quartic A) (o : V)
    (hw : ∀ e, 0 ≤ w e) : 2 * fee (interior A o) w ∅ ≤ ∑ e, w e := by
  letI : Nonempty V := ⟨o⟩
  have ha := interior_connected hg o
  have hb : PartitionBounds (fun _ : Unit => interior A o) (fun _ => ∅) (fun _ => 2)
      (fun _ => 1) := by
    intro P f hf
    simp only [Fintype.sum_unique,sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (labels_le_repair_rank ha _ (hf ()))) (by norm_num)) (interior_rank_half hg o P)
  obtain ⟨F,hF,hc⟩ := joint_fee (fun _ => ha) (fun _ => by norm_num) hb w hw
  simp only [Fintype.sum_unique,one_mul] at hc
  exact (mul_le_mul_of_nonneg_left (fee_le ha (hF ())) (by norm_num)).trans hc

variable [Fintype W] [DecidableEq W] [Nonempty W] {G : E → W × W} {P : Finset E}
namespace BalancedTest
variable (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ Y, Connected G Y ↔ Away g u Y)
include h

omit [Fintype V] in
theorem repair_mean : (∑ i, p i * ∑ e ∈ H i, w e) = ρ := by
  rw [repair_load]
  calc
    _ = ∑ e, w e * ρ := by
      refine sum_congr rfl fun e _ => ?_
      rcases (h.prices.1 e).eq_or_lt with he|he
      · simp [← he]
      rw [h.paid e he]
    _ = ρ := by rw [← sum_mul,h.prices.2,one_mul]

include hall hg

omit [Fintype V] in
/-- A row of positive mass minimizes the state charge on a large
set of permitted changes. Charge the losses outside this set and
subtract the credit for the new connections. -/
theorem recolor_rows (hp : ∀ e, e ∈ P ↔ 0 < w e) :
    ∃ U : I → Finset E, (∀ i, U i ⊆ P ∧ H i ∩ P ⊆ U i) ∧
      P.card - 2 * (repairRank G ∅ P : ℝ) + 2 * ρ * P.card ≤
        ∑ i, p i * (U i).card ∧
      (∀ i (y : E → Bool), (∀ e ∈ P \ U i, x i e = y e) →
        ∀ b, Away g u (color y b ∪ (H i ∪ Pᶜ))) ∧
      ∃ q : I → E → ℝ,
        (∀ i e, 0 ≤ q i e ∧ q i e ≤ w e) ∧
        (∀ i e, e ∈ U i ∨ e ∉ P → q i e = 0) ∧
        (∀ i b, (∑ e ∈ color (x i) b, q i e) = fee G w (H i)) ∧
        ∀ i, 0 < p i → ∀ y, Parity g y → cutState (y ∘ r) = cutState (x i ∘ r) →
          let Y := univ.filter (fun e => x i e ≠ y e)
          c (x i) - c y + 6 * ((∑ e ∈ H i \ Y, w e) - ∑ b, fee G w (color (x i) b ∪ Y)) ≤
            6 * ∑ e ∈ Y, q i e := by
  have hz (e) (he : e ∉ P) : w e = 0 :=
    le_antisymm (not_lt.mp (mt (hp e).mpr he)) (h.prices.1 e)
  choose T ht hk ha q hq h0 hs hy using fun i => recolor_prices hall h.prices.1
    (fun b => (hg _).mpr (h.away i b)) P hz
  have ht' (i) := (ht i).trans sdiff_subset
  have he (i) : P \ (P \ T i) = T i := by rw [sdiff_sdiff_eq_self (ht' i)]
  refine ⟨fun i => P \ T i,fun i => ⟨sdiff_subset,fun {e} he => mem_sdiff.mpr
    ⟨(mem_inter.mp he).2,fun h' => (mem_sdiff.mp (ht i h')).2 (mem_inter.mp he).1⟩⟩,
    ?_,?_,q,hq,?_,hs,?_⟩
  · have hrow (i) : p i * ((P.card : ℝ) - 2 * (repairRank G ∅ P : ℝ) +
        2 * ∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤ p i * (P \ T i).card := by
      apply mul_le_mul_of_nonneg_left _ (h.mass.1 i)
      have h₁ : ((T i).card : ℝ) + 2 * ∑ b, (repairRank G (color (x i) b) P : ℝ)
          ≤ 2 * (repairRank G ∅ P : ℝ) := by exact_mod_cast hk i
      have h₂ : ((P \ T i).card : ℝ) + (T i).card = P.card := by
        exact_mod_cast card_sdiff_add_card_eq_card (ht' i)
      linarith only [h₁,h₂]
    have hu := sum_le_sum (s := univ) fun i _ => hrow i
    simp only [mul_add,mul_left_comm (p _) (2:ℝ),sum_add_distrib,← sum_mul,
      h.mass.2,one_mul,← mul_sum,h.level_eq hall hg le_rfl hp] at hu
    simpa only [mul_assoc] using hu
  · intro i y h' b
    rw [he i] at h'
    exact (hg _).mp (ha i y h' b)
  · intro i e h'
    exact h0 i e (h'.elim (fun h => (mem_sdiff.mp h).2) (fun h he' => h (ht' i he')))
  intro i hi y hpar hr Y
  have hdiff (e) : e ∈ Y ↔ x i e ≠ y e := by simp [Y]
  obtain ⟨F,hF,hcost⟩ := repair_gain hall h.prices.1
    (fun D hD => h.cheapest i hi D (fun b => (hg _).mp (hD b))) hdiff
  obtain ⟨k,hk,hmin⟩ := h.optimal i hi
  have hc := hmin y F hpar (fun b => (hg _).mp (hF b)) (by rw [hr]; exact hk)
  linarith only [hcost,hc,hy i Y]

omit [Fintype V] in
/-- All supported rows use the same mean price bound for each
fixed change. Each repair removes its own price from the bound.
The total removes the repair price once for each color. -/
theorem recolor_mean :
    ∃ Q : E → ℝ, (∀ e, 0 ≤ Q e ∧ Q e ≤ (1 - ρ) * w e) ∧
      (∑ e, Q e) = 2 * (fee G w ∅ - ρ) ∧
      ∀ Y : E → Bool, Parity g Y → (∀ j, Y (r j) = false) →
        (∑ i, p i * (c (x i) - c (fun d => x i d ^^ Y d))) +
          6 * (∑ i, p i * ((∑ e ∈ H i \ color Y true, w e) -
            ∑ b, fee G w (color (x i) b ∪ color Y true))) ≤
          6 * ∑ e ∈ color Y true, Q e := by
  let P := univ.filter fun e => 0 < w e
  have hp (e) : e ∈ P ↔ 0 < w e := by simp [P]
  obtain ⟨U,hU,_,_,q,hq,h0,hs,hy⟩ := h.recolor_rows hall hg hp
  refine ⟨fun e => ∑ i, p i * q i e,fun e =>
    ⟨sum_nonneg fun i _ => mul_nonneg (h.mass.1 i) (hq i e).1,?_⟩,?_,?_⟩
  · by_cases he : e ∈ P
    · have hle (i) : p i * q i e ≤ (p i - if e ∈ H i then p i else 0) * w e := by
        by_cases hm : e ∈ H i
        · simp [hm,h0 i e (.inl ((hU i).2 (mem_inter.mpr ⟨hm,he⟩)))]
        simp only [if_neg hm,sub_zero]
        exact mul_le_mul_of_nonneg_left (hq i e).2 (h.mass.1 i)
      have hsum := sum_le_sum (s := univ) fun i _ => hle i
      rwa [← sum_mul,sum_sub_distrib,h.mass.2,h.paid e ((hp e).mp he)] at hsum
    have hz := le_antisymm (not_lt.mp (mt (hp e).mpr he)) (h.prices.1 e)
    simp [hz,fun i => h0 i e (.inr he)]
  · have hi (i) : p i * ∑ e, q i e =
        2 * (p i * fee G w ∅ - p i * ∑ e ∈ H i, w e) := by
      rcases (h.mass.1 i).eq_or_lt with hi|hi
      · simp [← hi]
      have hh := repair_tree_cost hall h.prices.1 (fun b => (hg _).mpr (h.away i b))
        (fun D hD => h.cheapest i hi D (fun b => (hg _).mp (hD b)))
      have hc : (∑ e, q i e) = (∑ e ∈ color (x i) true, q i e) +
          ∑ e ∈ color (x i) false, q i e := by
        simpa only [color,Bool.not_eq_true] using
          (sum_filter_add_sum_filter_not univ (fun e => x i e = true) (q i)).symm
      rw [hc,hs,hs,← hh]
      ring
    rw [sum_comm]
    simp only [← mul_sum,hi,← mul_sum,sum_sub_distrib,← sum_mul,h.mass.2,one_mul,h.repair_mean]
  intro Y hY hr
  have hrow (i) : p i * (c (x i) - c (fun d => x i d ^^ Y d) +
        6 * ((∑ e ∈ H i \ color Y true, w e) - ∑ b, fee G w (color (x i) b ∪ color Y true))) ≤
      6 * (p i * ∑ e ∈ color Y true, q i e) := by
    rcases (h.mass.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    have he : (fun e => x i e ^^ Y e) ∘ r = x i ∘ r := by
      funext j
      simp [hr]
    have hc := hy i hi _ ((h.even i).xor hY) (congrArg cutState he)
    have hu : univ.filter (fun e => x i e ≠ (x i e ^^ Y e)) = color Y true := by
      ext e
      cases h' : Y e <;> cases h'' : x i e <;> simp [color,h',h'']
    dsimp only at hc
    rw [hu] at hc
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc hi.le
  have hh := sum_le_sum (s := univ) fun i _ => hrow i
  rw [← mul_sum] at hh
  rw [sum_comm (s := color Y true)]
  simp only [mul_add,mul_left_comm (p _) (6:ℝ),sum_add_distrib,← mul_sum] at hh
  simpa only [← mul_sum] using hh

omit hall hg in
/-- On average, more than a third of the positive price edges may
change together. For each such change the same repairs and all
zero price edges give a completion. A change across a monochrome
cut must use a repair across that cut or increase the state charge. -/
theorem free_recolor (h4 : Quartic g) (o : {v : V // v ≠ u})
    (hp : ∀ e, e ∈ P ↔ 0 < w e) :
    ∃ U : I → Finset E, (∀ i, U i ⊆ P ∧ H i ∩ P ⊆ U i) ∧
      P.card / (3:ℝ) < (∑ i, p i * (U i).card) ∧
      2 * ρ * P.card ≤ (∑ i, p i * (U i).card) ∧
      ρ * P.card ≤ (∑ i, p i * (U i \ H i).card) ∧
      ∀ i (y : E → Bool), (∀ e ∈ P \ U i, x i e = y e) →
        (∀ b, Away g u (color y b ∪ (H i ∪ Pᶜ))) ∧
        (0 < p i → Parity g y → cutState (y ∘ r) = cutState (x i ∘ r) →
          c (x i) ≤ c y ∧
          let G := interior (rootGraph u g) o
          ∀ d, x i d ≠ y d → ∀ t : ℝ, 0 ≤ t → ∀ f : {v : V // v ≠ u} → Bool,
            f (G d).1 ≠ f (G d).2 →
            (∀ e, f (G e).1 ≠ f (G e).2 → t < w e ∧ x i e = x i d) →
            (∃ a ∈ H i, x i a ≠ y a ∧ f (G a).1 ≠ f (G a).2) ∨ c (x i) + 6 * t < c y) := by
  letI : Nonempty {v : V // v ≠ u} := ⟨o⟩
  have ha := root_quartic u h4
  have hc (D) : Connected (interior (rootGraph u g) o) D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨U,hu,hk,hr,q,_,h0,_,hy⟩ := h.recolor_rows (interior_connected ha o) hc hp
  have hh := interior_rank_half ha o P
  have he : P.Nonempty := by
    by_contra hn
    have hz (e) := le_antisymm (not_lt.mp fun h' => hn ⟨e,(hp e).mpr h'⟩) (h.prices.1 e)
    simpa [hz] using h.prices.2
  have hp' : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr he
  have hle : 2 * ρ * P.card ≤ (∑ i, p i * (U i).card) := by linarith only [hk,hh]
  refine ⟨U,hu,by linarith only [hle,mul_lt_mul_of_pos_right h.high hp'],hle,?_,
    fun i y h' => ⟨hr i y h',?_⟩⟩
  · have hcard (i) : ((U i \ H i).card : ℝ) + (H i ∩ P).card = (U i).card := by
      have hd : U i \ H i = U i \ (H i ∩ P) := by
        ext e
        simp only [mem_sdiff,mem_inter]
        exact ⟨fun h' => ⟨h'.1,fun h'' => h'.2 h''.1⟩,
          fun h' => ⟨h'.1,fun h'' => h'.2 ⟨h'',(hu i).1 h'.1⟩⟩⟩
      rw [hd]
      exact_mod_cast card_sdiff_add_card_eq_card (hu i).2
    have hsum := sum_congr (s₁ := univ) rfl fun i _ => congrArg (p i * ·) (hcard i)
    simp only [mul_add,sum_add_distrib,count_repairs] at hsum
    rw [sum_congr rfl (fun d hd => h.paid d ((hp d).mp hd)),sum_const,nsmul_eq_mul] at hsum
    linarith only [hsum,hle]
  intro hi hpar hroot
  let Y := univ.filter fun d => x i d ≠ y d
  have hY : (∑ e ∈ Y, q i e) = 0 := by
    refine sum_eq_zero fun d hd => h0 i d ?_
    by_cases hdp : d ∈ P
    · exact .inl (by_contra fun hn => (mem_filter.mp hd).2 (h' d (mem_sdiff.mpr ⟨hdp,hn⟩)))
    exact .inr hdp
  have hy' := hy i hi y hpar hroot
  dsimp only at hy'
  rw [hY] at hy'
  have hi' := fun b => (hc _).mpr (h.away i b)
  have ht := free_repair_le (interior_connected ha o) hi' Y w
  refine ⟨by unfold Y at ht; linarith only [ht,hy'],?_⟩
  intro G d hd t _ f hf hcut
  by_cases hhit : ∃ a ∈ H i, x i a ≠ y a ∧ f (G a).1 ≠ f (G a).2
  · exact .inl hhit
  have hn (e) (he : e ∈ H i ∩ Y) : f (G e).1 = f (G e).2 :=
    by_contra fun hne => hhit ⟨e,(mem_inter.mp he).1,(mem_filter.mp (mem_inter.mp he).2).2,hne⟩
  obtain ⟨a,_,ha',_,hcost⟩ := free_repair_cut (interior_connected ha o) hi'
    (show d ∈ Y from mem_filter.mpr ⟨mem_univ _,hd⟩) f hf
    (fun e he => (hcut e he).2) hn w
  unfold Y at hcost
  exact .inr (by linarith only [hcost,hy',(hcut a ha').1])

omit hall hg in
/-- The total price for color changes is less than two thirds. -/
theorem recolor_bound (h4 : Quartic g) (o : {v : V // v ≠ u}) :
    ∃ Q : E → ℝ, (∀ e, 0 ≤ Q e ∧ Q e ≤ (1 - ρ) * w e) ∧
      (∑ e, Q e) ≤ 1 - 2 * ρ ∧
      ∀ Y : E → Bool, Parity g Y → (∀ j, Y (r j) = false) →
        (∑ i, p i * (c (x i) - c (fun d => x i d ^^ Y d))) +
          6 * (∑ i, p i * ((∑ e ∈ H i \ color Y true, w e) -
            ∑ b, fee (interior (rootGraph u g) o) w (color (x i) b ∪ color Y true))) ≤
          6 * ∑ e ∈ color Y true, Q e := by
  letI : Nonempty {v : V // v ≠ u} := ⟨o⟩
  have ha := root_quartic u h4
  have hc (D) : Connected (interior (rootGraph u g) o) D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨Q,hq,he,hY⟩ := h.recolor_mean (interior_connected ha o) hc
  exact ⟨Q,hq,by linarith only [he,interior_fee_half ha o h.prices.1,h.prices.2],hY⟩

end BalancedTest
#print axioms interior_rank_half
#print axioms interior_fee_half
#print axioms BalancedTest.recolor_rows
#print axioms BalancedTest.recolor_mean
#print axioms BalancedTest.free_recolor
#print axioms BalancedTest.recolor_bound

end
end RailBridge.Paired
