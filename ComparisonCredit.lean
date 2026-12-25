import TreeOutside

/-!
# Even changes with joint credit and one exact comparison

Use only two distributions of changes. The initial comparison
selects the distribution. The two distributions have the same
edge probabilities except on the specified interior edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {w : E → ℝ} {u : V}
    {c : (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [Fintype E] in
private theorem change_comparison (y : E → Bool) {e f : E}
    {q : J → ℝ} {Y : J → Finset E} (hq : q ∈ stdSimplex ℝ J)
    (he : ∀ j, e ∉ Y j)
    (hf : (∑ j, if f ∈ Y j then q j else 0) = if y e = y f then 2/3 else 1/3) :
    sep q (fun j d => y d ^^ decide (d ∈ Y j)) e f = 2/3 := by
  unfold sep rate
  by_cases h : y e = y f
  · rw [if_pos h] at hf
    refine Eq.trans (sum_congr rfl fun j _ => ?_) hf
    by_cases hj : f ∈ Y j <;> cases hy : y f <;> simp [diff,he,h,hj,hy]
  rw [if_neg h] at hf
  have hs (j) : q j * diff (y e ^^ decide (e ∈ Y j)) (y f ^^ decide (f ∈ Y j)) =
      q j - if f ∈ Y j then q j else 0 := by
    by_cases hj : f ∈ Y j <;> cases hy : y f <;> cases hz : y e <;>
      simp [diff,he,hj,hy,hz] at h ⊢
  simp only [hs,sum_sub_distrib,hq.2,hf]
  norm_num

omit [Fintype V] in
/-- A fraction outside the same set at every level gives the same
fraction of the mean repair cost. -/
theorem BalancedTest.outside_mean (h : BalancedTest g u r s w c ρ p x H)
    {B : Finset E} (n : ℕ) (hn : 0 < n)
    (ht : ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
      P.card ≤ n * (P \ B).card) :
    ρ/n ≤ (∑ i, p i * ∑ d ∈ H i \ B, w d) ∧
      ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
        ρ * P.card / n ≤ ∑ i, p i * ((H i ∩ (P \ B)).card : ℝ) := by
  have hr : 0 ≤ ρ := by linarith only [h.high]
  have hc (t : ℝ) (P : Finset E) (ht' : 0 ≤ t) (hp : ∀ d, d ∈ P ↔ t < w d) :
      ρ * P.card / n ≤ ∑ i, p i * ((H i ∩ (P \ B)).card : ℝ) := by
    rw [count_repairs,sum_congr rfl (fun d hd =>
      h.paid d (ht'.trans_lt ((hp _).mp (mem_sdiff.mp hd).1))),sum_const,nsmul_eq_mul,
      div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    have hle : (P.card : ℝ) ≤ (n:ℝ) * (P \ B).card := by exact_mod_cast ht t P ht' hp
    linarith only [mul_le_mul_of_nonneg_left hle hr]
  refine ⟨?_,hc⟩
  let f (a) := ρ/n - ∑ i, if a ∈ H i \ B then p i else 0
  have hf (t : ℝ) (ht' : 0 ≤ t) :
      (∑ a ∈ univ.filter (fun a => t < w a), f a) ≤ 0 := by
    let P := univ.filter (fun a => t < w a)
    have h' := hc t P ht' (by simp [P])
    have he (i) : H i ∩ (P \ B) = (H i \ B) ∩ P := by
      ext
      simp only [mem_inter,mem_sdiff]
      tauto
    simp only [he] at h'
    rw [count_repairs (fun i => H i \ B)] at h'
    change (∑ a ∈ P, f a) ≤ 0
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,mul_comm _ ρ]
    exact sub_nonpos.mpr h'
  have hl := (level_sums h.prices.1 f hf).1
  simp only [f,mul_sub,sum_sub_distrib,← sum_mul,h.prices.2,one_mul] at hl
  rw [repair_load]
  exact sub_nonpos.mp hl

/-- Conditional on each row, the new colors differ on the
comparison with probability two thirds. Each row retains a joint
credit. Its mean is at least one ninth of the repair rate, in
price and in counts at every level. -/
theorem BalancedTest.comparison_credit (h : BalancedTest g u r s w c ρ p x H)
    (hg : Quartic g) (hl : ∀ d, (g d).1 ≠ (g d).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    {e f : E} (he : e ∈ star g u) (hf : f ∉ star g u) :
    let G := interior (rootGraph u g) o
    ∃ (F : Finset E) (L : Bool → Type) (_ : ∀ b, Fintype (L b))
      (q : ∀ b, L b → ℝ) (Y : ∀ b, L b → Finset E),
      Connected G F ∧ fee G w ∅ = (∑ d ∈ F, w d) ∧
      (∀ b, q b ∈ stdSimplex ℝ (L b)) ∧
      (∀ b j, Parity g (fun d => decide (d ∈ Y b j)) ∧ Disjoint (Y b j) (star g u)) ∧
      (∀ b d, d ∉ star g u → (∑ j, if d ∈ Y b j then q b j else 0) =
        if d ∈ (if b then insert f F else F.erase f) then 2/3 else 1/3) ∧
      let B := insert f F
      (ρ/3 ≤ ∑ i, p i * ∑ d ∈ H i \ B, w d) ∧
      (∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
        ρ * P.card / 3 ≤ ∑ i, p i * ((H i ∩ (P \ B)).card : ℝ)) ∧
      ∀ i, 0 < p i → let b := decide (x i e = x i f)
        sep (q b) (fun j d => x i d ^^ decide (d ∈ Y b j)) e f = 2/3 ∧
        (∑ d ∈ H i \ B, w d) ≤ 3 * ∑ j, q b j * ((∑ d ∈ H i \ Y b j, w d) -
          ∑ a, fee G w (color (x i) a ∪ Y b j)) ∧
        ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
          ((H i ∩ (P \ B)).card : ℝ) ≤ 3 * ∑ j, q b j *
            (((H i ∩ (P \ Y b j)).card : ℝ) -
              ∑ a, (repairRank G (color (x i) a) (P \ Y b j) : ℝ)) := by
  intro G
  letI : Nonempty (Rest u) := ⟨o⟩
  have hg' := root_quartic u hg
  have hall : Connected G univ := interior_connected hg' o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨F,hF,hcF,hR⟩ := comparison_tree hall h.prices.1 f
  let A (b : Bool) := if b then insert f F else F.erase f
  have hn' : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  choose L hL q Y hq hy hd using fun b => interior_changes hg'
    (fun d => (Equiv.optionSubtypeNe u).symm.injective.ne (hl d)) (root_six u h6) hn' o (A b)
  letI := hL
  have hs : star (rootGraph u g) none = star g u := live_root_star u g none
  rw [hs] at hy hd
  obtain ⟨_,ht⟩ := h.relabel_root.tree_extra hg' (root_six u h6) hn' o hF hcF f
  have hle (t : ℝ) (P : Finset E) (ht' : 0 ≤ t) (hp : ∀ d, d ∈ P ↔ t < w d) :
      P.card ≤ 3 * (P \ insert f F).card := by
    have := ht t P ht' hp
    rw [inter_comm] at this
    have := card_sdiff_add_card_inter P (insert f F)
    omega
  obtain ⟨hb,hp⟩ := h.outside_mean 3 (by decide) hle
  norm_num only [Nat.cast_ofNat] at hb hp
  refine ⟨F,L,hL,q,Y,hF,hcF,hq,
    fun b j => ⟨rootGraph_parity.mp (bits_of_even (hy b j).1),(hy b j).2⟩,hd,hb,hp,?_⟩
  intro i hi b
  have hH (a) := (hc _).mpr (h.away i a)
  have hm (D) (hD : ∀ a, Connected G (color (x i) a ∪ D)) :=
    h.cheapest i hi D (fun a => (hc _).mp (hD a))
  obtain ⟨R,hr,her,hcR,hmR⟩ := hR _ _ hH hm
  constructor
  · apply change_comparison _ (hq b) (fun j h' => disjoint_left.mp (hy b j).2 h' he)
    rw [hd _ _ hf]
    by_cases h' : x i e = x i f <;> simp [A,b,h']
  have hu : A b ⊆ insert f F := by
    unfold A
    split
    · exact Subset.rfl
    exact (erase_subset _ _).trans (subset_insert _ _)
  apply change_credit hall h.prices.1 hu _ hcR hmR hH hm (hq b)
    (fun d h' => hd b d (fun hk => h'.ne' (h.root_free _ hk)))
  intro d h'
  obtain ⟨hr',hnf⟩ := mem_sdiff.mp h'
  have heq : d = f := by
    by_contra hne
    exact hnf (by unfold A; split <;> simp [hne,hr hr'])
  subst d
  exact mem_inter.mpr ⟨her hr',mem_insert_self _ _⟩

#print axioms BalancedTest.comparison_credit

end
end RailBridge.Paired
