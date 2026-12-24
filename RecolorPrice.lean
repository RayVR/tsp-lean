import ExchangeForest
import LocalFee

/-!
# A common bound for all changes of color

Fix a repair H for both colors. For each color, use a forest over H
and assign each edge its decrease in the minimum cost to connect.
The same prices bound the cost to restore connectivity for every
new choice of colors. Each color needs exactly the cost to connect H.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] {G : E → W × W}
    {w : E → ℝ} {x : E → Bool} {H : Finset E}

theorem fee_purchase (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (X D : Finset E) :
    fee G w X ≤ (∑ e ∈ D, w e) + fee G w (X ∪ D) := by
  obtain ⟨F,hF,hc⟩ := fee_attained (X := X ∪ D) (w := w) hall
  rw [union_assoc] at hF
  rw [hc]
  exact (fee_le hall hF).trans ((le_add_of_nonneg_right
    (sum_nonneg fun e _ => hw e)).trans_eq sum_union_inter)

/-- The marginal decreases in one order give a lower bound on the
saving from any subset of the edges. -/
theorem fee_marginals (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (H K : Finset E) :
    ∃ q : E → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ w e) ∧ (∀ e ∉ K, q e = 0) ∧
      (∑ e, q e) = fee G w H - fee G w (H ∪ K) ∧
      ∀ S ⊆ K, (∑ e ∈ S, q e) ≤ fee G w H - fee G w (H ∪ S) := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun e => ⟨le_rfl, hw e⟩, fun _ _ => rfl, by simp, ?_⟩
    intro S hS
    simp [subset_empty.mp hS]
  | @insert d K hd ih =>
    obtain ⟨q,hq,hk,hs,hm⟩ := ih
    let a := fee G w (H ∪ K) - fee G w (H ∪ insert d K)
    have ha : 0 ≤ a := by
      apply sub_nonneg.mpr
      apply fee_of_links hall
      exact fun _ hf i hi => hf i ((union_subset_union (Subset.refl H)
        (subset_insert d K)) hi)
    have hd' : a ≤ w d := by
      apply sub_le_iff_le_add.mpr
      have h := fee_purchase hall hw (H ∪ K) {d}
      rw [union_assoc,union_comm K,← insert_eq,sum_singleton] at h
      exact h
    refine ⟨fun e => q e + if e = d then a else 0, ?_, ?_, ?_, ?_⟩
    · intro e
      by_cases h : e = d
      · simpa [h,hk d hd] using And.intro ha hd'
      simpa [h] using hq e
    · intro e he
      rw [mem_insert,not_or] at he
      simp [he.1,hk e he.2]
    · rw [sum_add_distrib,hs]
      simp only [sum_ite_eq',mem_univ,if_true,a]
      ring
    intro S hS
    rw [sum_add_distrib,sum_ite_eq']
    split_ifs with h
    · have hs' : S.erase d ⊆ K := by
        intro e he
        exact (mem_insert.mp (hS (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
      have hu := fee_union (w := w) hall (H ∪ S.erase d) (H ∪ K) {d}
        (union_subset_union (Subset.refl H) hs')
      rw [union_assoc,union_comm (S.erase d),← insert_eq,insert_erase h,
        union_assoc H K,union_comm K,← insert_eq] at hu
      have hq' := S.sum_erase_add q h
      rw [hk d hd,add_zero] at hq'
      rw [← hq']
      dsimp [a]
      linarith [hm _ hs']
    rw [add_zero]
    exact hm S fun e he => (mem_insert.mp (hS he)).resolve_left fun he' => h (he' ▸ he)

/-- Both colors can use the same new purchases. -/
theorem repair_over (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (H : Finset E)
    (y : E → Bool) :
    ∃ F : Finset E, (∀ b, Connected G (color y b ∪ F)) ∧
      (∑ e ∈ F, w e) ≤ (∑ e ∈ H, w e) + ∑ b, fee G w (H ∪ color y b) := by
  choose A ha he using fun b => fee_attained (X := H ∪ color y b) (w := w) hall
  refine ⟨H ∪ (A true ∪ A false), fun b => connected_mono (ha b) ?_, ?_⟩
  · intro e h
    cases b <;> simp only [mem_union] at h ⊢ <;> tauto
  rw [Fintype.sum_bool,he,he]
  have hu (B D : Finset E) : (∑ e ∈ B ∪ D, w e) ≤ (∑ e ∈ B, w e) + ∑ e ∈ D, w e :=
    (le_add_of_nonneg_right (sum_nonneg fun d _ => hw d)).trans_eq sum_union_inter
  exact (hu _ _).trans (add_le_add le_rfl (hu _ _))

/-- The cost of a cheapest repair plus its completion equals the minimum tree cost. -/
theorem repair_tree_cost (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ b, Connected G (color x b ∪ H))
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) :
    (∑ e ∈ H, w e) + fee G w H = fee G w ∅ := by
  obtain ⟨F,hF,hc⟩ := repair_over hall hw ∅ x
  have hmin := (hm F hF).trans hc
  simp only [sum_empty,zero_add,Fintype.sum_bool,empty_union] at hmin
  have hsub : H \ color x true ⊆ color x false := by
    intro e he
    cases hx : x e <;> simp [color,hx] at he ⊢
  have hu : (H \ color x true) ∪ (H \ color x false) = H := by
    ext e
    cases hx : x e <;> simp [color,hx]
  have ht := fee_union (w := w) hall ∅ (color x true) (H \ color x true) (empty_subset _)
  have hf := fee_union (w := w) hall _ _ (H \ color x false) hsub
  rw [empty_union,fee_zero (opposite_repair h true) hw] at ht
  rw [hu,fee_zero (opposite_repair h false) hw] at hf
  apply le_antisymm
  · linarith
  simpa using fee_purchase hall hw ∅ H

variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- For one color, charge only edges in a forest over H. A change of
any set Y costs at most its total charge. -/
private theorem color_forest (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (X : Finset E)
    (hc : Connected G (X ∪ H)) :
    ∃ T ⊆ X, Disjoint H T ∧ Connected G (H ∪ T) ∧
      T.card + 1 ≤ (clusters G H univ).parts.card ∧
      ∃ q : E → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ w e) ∧ (∀ e ∉ T, q e = 0) ∧
        (∑ e, q e) = fee G w H ∧ ∀ Y, fee G w (H ∪ (X \ Y)) ≤ ∑ e ∈ Y, q e := by
  obtain ⟨T,ht,hs,hb,hc'⟩ := extension_forest hall H X
  have hd : Disjoint H T := by
    refine disjoint_left.mpr fun d he hd => hb d hd ?_
    intro f hf e he'
    rw [mem_singleton.mp he']
    exact hf d (mem_union_left _ he)
  have ha : Connected G (H ∪ T) := by
    intro f hf
    apply hc f
    exact fun e he => (mem_union.mp he).elim (hs f hf e)
      (fun h => hf e (mem_union_left _ h))
  obtain ⟨_,_,hp⟩ := parts_extension hall (H ∪ X)
  obtain ⟨q,hq,h0,he,hY⟩ := fee_marginals hall hw H T
  rw [fee_zero ha hw,sub_zero] at he
  refine ⟨T,ht,hd,ha,by omega,q,hq,h0,he,fun Y => ?_⟩
  have hu : fee G w (H ∪ (X \ Y)) ≤ fee G w (H ∪ (T \ Y)) := by
    apply fee_of_links hall
    exact fun _ hf i hi => hf i ((union_subset_union (Subset.refl H)
      (sdiff_subset_sdiff ht Subset.rfl)) hi)
  have h₁ := hY (T \ Y) sdiff_subset
  have h₂ := sum_sdiff (f := q) (subset_univ Y)
  have he' : ∑ e ∈ univ \ Y, q e = ∑ e ∈ T \ Y, q e := by
    symm
    apply sum_subset (sdiff_subset_sdiff (subset_univ T) Subset.rfl)
    intro e h h'
    exact h0 e fun hm => h' (mem_sdiff.mpr ⟨hm,(mem_sdiff.mp h).2⟩)
  rw [he',he] at h₂
  linarith

/-- Contract the free edges and the shared repair. The decrease of the
rank is at least the sum of the two deficits. -/
theorem repair_contraction (hall : Connected G univ) (h : ∀ b, Connected G (color x b ∪ H))
    (P : Finset E) :
    (clusters G (H ∪ Pᶜ) univ).parts.card + (∑ b, repairRank G (color x b) P)
      ≤ repairRank G ∅ P + 1 := by
  obtain ⟨T,_,hs,_,hc⟩ := extension_forest hall Pᶜ H
  have ht (b) : Connected G (color x b ∪ (Pᶜ ∪ T)) := by
    intro f hf
    apply h b f
    intro e he
    rcases mem_union.mp he with h'|h'
    · exact hf e (mem_union_left _ h')
    exact hs f (fun d hd => hf d (mem_union_right _ hd)) e h'
  have hr := repair_rank_pair_le hall ht P
  have hi : (Pᶜ ∪ T) ∩ P ⊆ T := by
    intro e he
    obtain ⟨he,hp⟩ := mem_inter.mp he
    exact (mem_union.mp he).resolve_left fun h' => mem_compl.mp h' hp
  have hv := hr.trans (card_le_card hi)
  have hu := parts_repair hall ∅ P
  rw [empty_union] at hu
  rw [union_comm H]
  omega

/-- A single price vector controls all changes of color. The two forests
use no repair edge. Both avoid all edges outside P. -/
theorem recolor_prices (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ b, Connected G (color x b ∪ H)) (P : Finset E) (hp : ∀ e ∉ P, w e = 0) :
    ∃ T ⊆ P \ H,
      T.card + 2 * (∑ b, repairRank G (color x b) P) ≤ 2 * repairRank G ∅ P ∧
      (∀ y : E → Bool, (∀ e ∈ T, x e = y e) →
        ∀ b, Connected G (color y b ∪ (H ∪ Pᶜ))) ∧
      ∃ q : E → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ w e) ∧ (∀ e ∉ T, q e = 0) ∧
        (∀ b, (∑ e ∈ color x b, q e) = fee G w H) ∧
        ∀ Y : Finset E, (∑ b, fee G w (H ∪ (color x b \ Y))) ≤ ∑ e ∈ Y, q e := by
  let B := H ∪ Pᶜ
  have hfree (X : Finset E) : fee G w (X ∪ Pᶜ) = fee G w X := by
    refine le_antisymm (fee_of_links hall fun _ hf i hi => hf i (mem_union_left _ hi)) ?_
    have hle := fee_purchase hall hw X Pᶜ
    rwa [sum_eq_zero (s := Pᶜ) (fun e he => hp e (mem_compl.mp he)),zero_add] at hle
  have hc (b) : Connected G (color x b ∪ B) :=
    connected_mono (h b) (union_subset_union Subset.rfl subset_union_left)
  choose T ht hd ha hk a hq h0 hs hb using fun b => color_forest hall hw _ (hc b)
  have hn (b) (e) (he : e ∈ T b) : e ∈ P \ H := by
    have hne : e ∉ B := fun hm => disjoint_left.mp (hd b) hm he
    simpa only [B,mem_union,mem_compl,not_or,not_not,mem_sdiff,and_comm] using hne
  refine ⟨T true ∪ T false, union_subset (fun {e} => hn _ e) (fun {e} => hn _ e),?_,?_,
    fun e => ∑ b, a b e,?_,?_,?_,?_⟩
  · have he := repair_contraction hall h P
    have ho := card_union_le (T true) (T false)
    have hl := hk true
    have hr := hk false
    unfold B at hl hr
    omega
  · intro y hy b
    apply connected_mono (ha b)
    intro e he
    rcases mem_union.mp he with he|he
    · exact mem_union_right _ he
    have hi : e ∈ T true ∪ T false := by cases b <;> simp [he]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hy e hi).symm.trans
      (mem_filter.mp (ht b he)).2⟩)
  · intro e
    have hz (b) (h' : x e ≠ b) : a b e = 0 :=
      h0 b e (fun he => h' (mem_filter.mp (ht b he)).2)
    simp only [Fintype.sum_bool]
    cases he : x e
    · rw [hz true (by simp [he]),zero_add]
      exact hq _ _
    rw [hz false (by simp [he]),add_zero]
    exact hq _ _
  · intro e he
    rw [mem_union,not_or] at he
    simp only [Fintype.sum_bool,h0 true _ he.1,h0 false _ he.2,add_zero]
  · intro b
    rw [show fee G w H = fee G w B from (hfree H).symm,← hs b]
    calc
      _ = ∑ e ∈ color x b, a b e := by
        refine sum_congr rfl fun e he' => sum_eq_single b ?_ (by simp)
        intro b' _ hne
        exact h0 b' e (fun hm => hne ((mem_filter.mp (ht b' hm)).2.symm.trans
          (mem_filter.mp he').2))
      _ = ∑ e, a b e := sum_subset (subset_univ _) fun e _ he' =>
        h0 b e (fun hm => he' (ht b hm))
  intro Y
  rw [sum_comm (s := Y)]
  refine sum_le_sum fun b _ => ?_
  have h' := hb b Y
  unfold B at h'
  rwa [union_right_comm,hfree] at h'

#print axioms fee_marginals
#print axioms repair_tree_cost
#print axioms repair_contraction
#print axioms recolor_prices

end
end RailBridge.Paired
