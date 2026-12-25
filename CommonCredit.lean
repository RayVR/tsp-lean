import ChangeMean

/-!
# Joint credit for even changes at every price level

Use one minimum tree and one distribution of changes for all rows.
At each level the mean credit is at least one third of the repair
rate times the number of edges above the level outside the tree.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E V I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ}
    {x : I → E → Bool} {H : I → Finset E}

omit [Fintype V] in
private theorem row_credit_mean {J : Type} [Fintype J] (h : BalancedTest g u r s w c ρ p x H)
    (q : J → ℝ) (A : I → J → ℝ) (B : I → ℝ) (ha : ∀ i, 0 < p i →
      B i ≤ 3 * ∑ j, q j * A i j) :
    (∑ i, p i * B i) ≤ 3 * ∑ j, q j * ∑ i, p i * A i j := by
  have hh (i) : p i * B i ≤ 3 * ∑ j, q j * (p i * A i j) := by
    rcases (h.mass.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    simpa only [mul_left_comm (p i) (3:ℝ),mul_left_comm (p i) (q _),mul_sum] using
      mul_le_mul_of_nonneg_left (ha i hi) hi.le
  have hb := sum_le_sum (s := univ) fun i _ => hh i
  rw [← mul_sum,sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))] at hb
  simpa only [mul_sum] using hb

/-- One distribution, independent of the row and the threshold,
realizes a positive mean credit at every nonempty level. -/
theorem BalancedTest.common_credit (h : BalancedTest g u r s w c ρ p x H)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u) :
    let G := interior (rootGraph u g) o
    ∃ (F : Finset E) (J : Type) (_ : Fintype J) (q : J → ℝ) (Y : J → Finset E),
      Connected G F ∧ fee G w ∅ = (∑ e ∈ F, w e) ∧ q ∈ stdSimplex ℝ J ∧
      (∀ j, Parity g (fun e => decide (e ∈ Y j)) ∧ Disjoint (Y j) (star g u)) ∧
      (∀ e ∉ star g u, (∑ j, if e ∈ Y j then q j else 0) =
        if e ∈ F then 2/3 else 1/3) ∧
      ρ / 2 ≤ ρ * (1 - fee G w ∅) ∧
      ρ * (1 - fee G w ∅) ≤ 3 * ∑ j, q j * ∑ i, p i *
        ((∑ e ∈ H i \ Y j, w e) - ∑ b, fee G w (color (x i) b ∪ Y j)) ∧
      ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
        ρ * P.card / 2 ≤ ρ * ((P.card : ℝ) - repairRank G ∅ P) ∧
        ρ * ((P.card : ℝ) - repairRank G ∅ P) ≤ 3 * ∑ j, q j * ∑ i, p i *
          (((H i ∩ (P \ Y j)).card : ℝ) -
            ∑ b, (repairRank G (color (x i) b) (P \ Y j) : ℝ)) := by
  intro G
  letI : Nonempty (Rest u) := ⟨o⟩
  have hg' := root_quartic u hg
  have hall : Connected G univ := interior_connected hg' o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨F,hF,hf⟩ := fee_attained (X := ∅) (w := w) hall
  rw [empty_union] at hF
  obtain ⟨J,hJ,q,Y,hq,he,hy⟩ := interior_changes hg'
    (fun d h' => hl d ((Equiv.optionSubtypeNe u).symm.injective h')) (root_six u h6)
    (by rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]) o F
  have hs : star (rootGraph u g) none = star g u := live_root_star u g none
  rw [hs] at he hy
  refine ⟨F,J,hJ,q,Y,hF,hf,hq,fun j =>
    ⟨rootGraph_parity.mp (bits_of_even (he j).1),(he j).2⟩,hy,?_⟩
  have hy' (d) (hd : 0 < w d) := hy d (fun h' => hd.ne' (h.root_free d h'))
  choose R hR hcR hmR using fun i => tree_choice hall h.prices.1 hF hf (x i)
  have hrow (i) (hi : 0 < p i) := change_credit hall h.prices.1 (Subset.refl F)
    (by rw [sdiff_eq_empty_iff_subset.mpr (hR i)]; exact empty_subset _)
    (hcR i) (hmR i) (fun b => (hc _).mpr (h.away i b))
    (fun D hD => h.cheapest i hi D (fun b => (hc _).mp (hD b))) hq hy'
  have hr : 0 ≤ ρ := by linarith only [h.high]
  refine ⟨?_,?_,?_⟩
  · have hb : 2 * fee G w ∅ ≤ 1 := (interior_fee_half hg' o h.prices.1).trans_eq h.prices.2
    linarith only [mul_le_mul_of_nonneg_left hb hr]
  · apply le_trans _ (row_credit_mean h q _ _ (fun i hi => (hrow i hi).1))
    rw [repair_load]
    have heq : ρ * (1 - fee G w ∅) = ∑ e, if e ∉ F then w e * ρ else 0 := by
      rw [← sum_filter,show (univ.filter fun e => e ∉ F) = univ \ F by ext; simp,
        ← sum_mul,← add_sub_cancel_right (∑ e ∈ univ \ F, w e) (∑ e ∈ F, w e),
        sum_sdiff (subset_univ F),h.prices.2,hf,mul_comm]
    rw [heq]
    apply sum_le_sum
    intro e _
    by_cases hm : e ∈ F
    · simp [hm]
    rcases (h.prices.1 e).eq_or_lt with hz|hw
    · simp [← hz]
    simp [hm,h.paid e hw]
  intro t P ht hp
  constructor
  · have hb : 2 * (repairRank G ∅ P : ℝ) ≤ P.card := interior_rank_half hg' o P
    linarith only [mul_le_mul_of_nonneg_left hb hr]
  apply le_trans _ (row_credit_mean h q _ _ (fun i hi => (hrow i hi).2 t P ht hp))
  have hc' : (P \ F).card + (F ∩ P).card = P.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter P F
  rw [tree_level hall hF hf ht hp,count_repairs,
    sum_congr rfl (fun d hd => h.paid d (ht.trans_lt ((hp d).mp (mem_sdiff.mp hd).1))),
    sum_const,nsmul_eq_mul,← hc']
  push_cast
  exact le_of_eq (by ring)

#print axioms BalancedTest.common_credit

end
end RailBridge.Paired
