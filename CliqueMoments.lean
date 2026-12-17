import Mathlib.Data.Fintype.Prod
import OddConditioning
import SubtourMoments

/-!
Sherali-Adams moment composition for disjoint cliques and a fixed involution.
-/

namespace CliqueMoments

open Finset LiteralLifting LiftedSubtour OddConditioning

noncomputable section

section TightZero

private lemma matchingWeight_pos {k r : ℕ} (hr : r ≤ k) :
    0 < matchingWeight k r := by
  induction r with
  | zero => simp [matchingWeight]
  | succ r ih =>
    rw [matchingWeight]
    apply div_pos (ih (by omega))
    have hsub : 0 < k - r := by omega
    positivity

private lemma matchingWeight_eq_zero_of_lt {k r : ℕ} (hr : k < r) :
    matchingWeight k r = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    have hsub : k - r = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [matchingWeight, hsub]

private lemma tightMoment_insert_eq_zero_of_eq_zero {I : Type*} [DecidableEq I]
    (k : ℕ) (T : Finset (I × I)) (p : I × I)
    (h0 : tightMoment k T = 0) :
    tightMoment k (insert p T) = 0 := by
  unfold tightMoment at h0 ⊢
  split_ifs with hT'
  · have hT : IsMatching T :=
      ⟨fun q hq => hT'.1 q (mem_insert_of_mem hq),
       fun q hq r hr => hT'.2 q (mem_insert_of_mem hq) r (mem_insert_of_mem hr)⟩
    rw [if_pos hT] at h0
    have hlt : k < (covered T).card / 2 := by
      by_contra hle
      exact (matchingWeight_pos (Nat.le_of_not_lt hle)).ne' h0
    have hcov_sub : covered T ⊆ covered (insert p T) :=
      union_subset_union (image_subset_image (subset_insert p T))
        (image_subset_image (subset_insert p T))
    have hcard_le : (covered T).card ≤ (covered (insert p T)).card :=
      card_le_card hcov_sub
    exact matchingWeight_eq_zero_of_lt (lt_of_lt_of_le hlt (Nat.div_le_div_right hcard_le))
  · rfl

end TightZero

section LocalPairs

variable {W I : Type*} [DecidableEq W] [DecidableEq I]

/-- Second coordinates of the ordered pairs in clique `w`. -/
def localPairs (S : Finset ((W × I) × (W × I))) (w : W) : Finset (I × I) :=
  (S.filter (fun e => e.1.1 = w ∧ e.2.1 = w)).image (fun e => (e.1.2, e.2.2))

@[simp] theorem localPairs_empty (w : W) :
    localPairs (W := W) (I := I) ∅ w = ∅ := by
  simp [localPairs]

/-- An edge in clique `w` adds its second coordinates to `localPairs S w`. -/
theorem localPairs_insert_eq (S : Finset ((W × I) × (W × I))) {u v : W × I} {w : W}
    (hu : u.1 = w) (hv : v.1 = w) :
    localPairs (insert (u, v) S) w = insert (u.2, v.2) (localPairs S w) := by
  simp [localPairs, filter_insert, hu, hv, image_insert]

/-- An edge with an endpoint in a different clique from `w` does not change `localPairs S w`. -/
theorem localPairs_insert_of_ne (S : Finset ((W × I) × (W × I))) {u v : W × I} {w : W}
    (h : ¬ (u.1 = w ∧ v.1 = w)) :
    localPairs (insert (u, v) S) w = localPairs S w := by
  simp [localPairs, filter_insert, h]

/-- A cross-clique edge does not change `localPairs S w` for each clique `w`. -/
theorem localPairs_insert_cross (S : Finset ((W × I) × (W × I))) {u v : W × I}
    (h : u.1 ≠ v.1) (w : W) :
    localPairs (insert (u, v) S) w = localPairs S w :=
  localPairs_insert_of_ne S (fun ⟨hu, hv⟩ => h (hu.trans hv.symm))

/-- An involution edge does not change `localPairs S w` for each clique `w`. -/
theorem localPairs_insert_involution {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u : W × I) (w : W) :
    localPairs (insert (u, σ u) S) w = localPairs S w :=
  localPairs_insert_cross S (separate u).symm w

/-- Each clique pair count is at most the cardinality of `S`. -/
theorem localPairs_card_le (S : Finset ((W × I) × (W × I))) (w : W) :
    (localPairs S w).card ≤ S.card :=
  card_image_le.trans (card_filter_le S _)

/-- Conditional edge weight from the fixed involution and the matching moment of the clique. -/
def weight (k : ℕ) (σ : (W × I) → (W × I))
    (S : Finset ((W × I) × (W × I))) (u v : W × I) : ℝ :=
  (if σ u = v then (1 : ℝ) else 0) +
    (if u.1 = v.1 then
      tightMoment k (insert (u.2, v.2) (localPairs S u.1)) /
        tightMoment k (localPairs S u.1)
    else 0)

/-- Each conditional edge weight is nonnegative. -/
theorem weight_nonneg (k : ℕ) (σ : (W × I) → (W × I))
    (S : Finset ((W × I) × (W × I))) (u v : W × I) :
    0 ≤ weight k σ S u v := by
  unfold weight
  apply add_nonneg
  · split_ifs <;> norm_num
  · split_ifs
    · exact div_nonneg (tightMoment_nonneg k _) (tightMoment_nonneg k _)
    · exact le_rfl

/-- Each involution edge has conditional weight one. -/
theorem weight_involution (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u : W × I) :
    weight k σ S u (σ u) = 1 := by
  have hne : u.1 ≠ (σ u).1 := (separate u).symm
  simp [weight, hne]

/-- In a clique, the conditional weight depends only on `localPairs S u.1`. -/
theorem weight_same_clique (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) {u v : W × I} (h : u.1 = v.1) :
    weight k σ S u v =
      tightMoment k (insert (u.2, v.2) (localPairs S u.1)) /
        tightMoment k (localPairs S u.1) := by
  have hne : σ u ≠ v := fun heq => separate u (heq.symm ▸ h.symm)
  simp [weight, h, hne]

/-- Each cross-clique edge missing from the involution has conditional weight zero. -/
theorem weight_forbidden (k : ℕ) (σ : (W × I) → (W × I))
    (S : Finset ((W × I) × (W × I))) {u v : W × I}
    (hσ : σ u ≠ v) (hclique : u.1 ≠ v.1) :
    weight k σ S u v = 0 := by
  simp [weight, hσ, hclique]

/-- Each diagonal edge has conditional weight zero. -/
theorem weight_diag (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u : W × I) :
    weight k σ S u u = 0 := by
  rw [weight_same_clique k separate S rfl, tightMoment_loop, zero_div]

/-- The conditional edge weight is symmetric. -/
theorem weight_symm (k : ℕ) {σ : (W × I) → (W × I)}
    (inv : Function.Involutive σ) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u v : W × I) :
    weight k σ S u v = weight k σ S v u := by
  by_cases hσ : σ u = v
  · subst hσ
    rw [weight_involution k separate S u]
    have hvu : σ (σ u) = u := inv u
    simpa only [hvu] using (weight_involution k separate S (σ u)).symm
  · by_cases hcl : u.1 = v.1
    · rw [weight_same_clique k separate S hcl, weight_same_clique k separate S hcl.symm,
        hcl, tightMoment_swap]
    · have hσ' : σ v ≠ u := fun h => hσ (by rw [← h, inv v])
      rw [weight_forbidden k σ S hσ hcl, weight_forbidden k σ S hσ' (Ne.symm hcl)]

end LocalPairs

section Moments

variable {W I : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]

/-- The sum of the clique pair counts is at most the cardinality of `S`. -/
theorem sum_localPairs_card (S : Finset ((W × I) × (W × I))) :
    ∑ w : W, (localPairs S w).card ≤ S.card := by
  have hle : ∑ w : W, (localPairs S w).card ≤
      ∑ w : W, (S.filter (fun e => e.1.1 = w ∧ e.2.1 = w)).card :=
    sum_le_sum fun w _ => card_image_le
  have hdisj : Set.PairwiseDisjoint (univ : Finset W)
      (fun w => S.filter (fun e => e.1.1 = w ∧ e.2.1 = w)) := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro e he₁ he₂
    exact hne ((mem_filter.mp he₁).2.1.symm.trans (mem_filter.mp he₂).2.1)
  have hbi : ∑ w : W, (S.filter (fun e => e.1.1 = w ∧ e.2.1 = w)).card =
      (univ.biUnion (fun w => S.filter (fun e => e.1.1 = w ∧ e.2.1 = w))).card :=
    (card_biUnion hdisj).symm
  have hsub : univ.biUnion (fun w => S.filter (fun e => e.1.1 = w ∧ e.2.1 = w)) ⊆ S := by
    intro e he
    obtain ⟨w, _, hew⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hew).1
  exact hle.trans (hbi.trans_le (card_le_card hsub))

/-- Product of the matching moments of disjoint cliques on valid edge sets. -/
def moment (k : ℕ) (σ : (W × I) → (W × I)) (S : Finset ((W × I) × (W × I))) : ℝ :=
  if ∀ e ∈ S, e.2 = σ e.1 ∨ e.1.1 = e.2.1 then
    ∏ w : W, tightMoment k (localPairs S w)
  else 0

@[simp] theorem moment_empty (k : ℕ) (σ : (W × I) → (W × I)) :
    moment k σ (∅ : Finset ((W × I) × (W × I))) = 1 := by
  simp [moment, tightMoment_normalized]

/-- Each moment value is nonnegative. -/
theorem moment_nonneg (k : ℕ) (σ : (W × I) → (W × I)) (S : Finset ((W × I) × (W × I))) :
    0 ≤ moment k σ S := by
  unfold moment
  split_ifs
  · exact prod_nonneg fun w _ => tightMoment_nonneg k (localPairs S w)
  · exact le_rfl

/-- A positive global moment forces a positive matching moment in each clique. -/
theorem tightMoment_pos_of_moment_pos {k : ℕ} {σ : (W × I) → (W × I)}
    {S : Finset ((W × I) × (W × I))} (hpos : 0 < moment k σ S) (w : W) :
    0 < tightMoment k (localPairs S w) := by
  have hne : moment k σ S ≠ 0 := hpos.ne'
  unfold moment at hne
  split_ifs at hne with hall
  · have hwnz : tightMoment k (localPairs S w) ≠ 0 := fun hz =>
      hne (prod_eq_zero (mem_univ w) hz)
    exact lt_of_le_of_ne (tightMoment_nonneg k (localPairs S w)) hwnz.symm
  · exact absurd rfl hne

/-- One new edge multiplies the global moment by its conditional weight. -/
theorem moment_insert (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u v : W × I) :
    moment k σ (insert (u, v) S) = moment k σ S * weight k σ S u v := by
  by_cases hS : ∀ e ∈ S, e.2 = σ e.1 ∨ e.1.1 = e.2.1
  · by_cases hσ : σ u = v
    · subst hσ
      have hT : ∀ e ∈ insert (u, σ u) S, e.2 = σ e.1 ∨ e.1.1 = e.2.1 := by
        intro e he
        rcases mem_insert.mp he with rfl | heS
        · exact Or.inl rfl
        · exact hS e heS
      rw [weight_involution k separate S u, mul_one, moment, if_pos hT, moment, if_pos hS]
      refine prod_congr rfl fun w _ => ?_
      rw [localPairs_insert_involution separate S u w]
    · by_cases hcl : u.1 = v.1
      · have hT : ∀ e ∈ insert (u, v) S, e.2 = σ e.1 ∨ e.1.1 = e.2.1 := by
          intro e he
          rcases mem_insert.mp he with rfl | heS
          · exact Or.inr hcl
          · exact hS e heS
        rw [weight_same_clique k separate S hcl, moment, if_pos hT, moment, if_pos hS]
        rw [← mul_prod_erase univ (fun w => tightMoment k (localPairs (insert (u, v) S) w))
          (mem_univ u.1)]
        rw [← mul_prod_erase univ (fun w => tightMoment k (localPairs S w)) (mem_univ u.1)]
        have hlocal : localPairs (insert (u, v) S) u.1 = insert (u.2, v.2) (localPairs S u.1) :=
          localPairs_insert_eq S rfl hcl.symm
        have herase :
            ∏ w ∈ univ.erase u.1, tightMoment k (localPairs (insert (u, v) S) w) =
              ∏ w ∈ univ.erase u.1, tightMoment k (localPairs S w) := by
          refine prod_congr rfl fun w hw => ?_
          have hwu : u.1 ≠ w := (mem_erase.mp hw).1.symm
          rw [localPairs_insert_of_ne S (fun h => hwu h.1)]
        rw [hlocal, herase]
        by_cases h0 : tightMoment k (localPairs S u.1) = 0
        · rw [tightMoment_insert_eq_zero_of_eq_zero k (localPairs S u.1) (u.2, v.2) h0, h0]
          ring
        · rw [mul_right_comm, mul_div_cancel₀ _ h0]
      · have hnot : ¬ ∀ e ∈ insert (u, v) S, e.2 = σ e.1 ∨ e.1.1 = e.2.1 := by
          intro hT
          rcases hT (u, v) (mem_insert_self _ _) with h | h
          · exact hσ h.symm
          · exact hcl h
        rw [weight_forbidden k σ S hσ hcl, mul_zero, moment, if_neg hnot]
  · have hnot : ¬ ∀ e ∈ insert (u, v) S, e.2 = σ e.1 ∨ e.1.1 = e.2.1 :=
      fun hT => hS fun e he => hT e (mem_insert_of_mem he)
    rw [moment, if_neg hnot, moment, if_neg hS, zero_mul]

/-- Each involution edge keeps the global moment unchanged. -/
theorem moment_insert_involution (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u : W × I) :
    moment k σ (insert (u, σ u) S) = moment k σ S := by
  rw [moment_insert k separate S u (σ u), weight_involution k separate S u, mul_one]

/-- Each cross-clique edge missing from the involution gives moment zero. -/
theorem moment_insert_forbidden (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) {u v : W × I}
    (hσ : σ u ≠ v) (hcl : u.1 ≠ v.1) :
    moment k σ (insert (u, v) S) = 0 := by
  rw [moment_insert k separate S u v, weight_forbidden k σ S hσ hcl, mul_zero]

/-- An edge and its reverse give the same global moment. -/
theorem moment_swap (k : ℕ) {σ : (W × I) → (W × I)}
    (inv : Function.Involutive σ) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u v : W × I) :
    moment k σ (insert (u, v) S) = moment k σ (insert (v, u) S) := by
  rw [moment_insert k separate S u v, moment_insert k separate S v u,
    weight_symm k inv separate S u v]

/-- Each diagonal edge gives moment zero. -/
theorem moment_diag (k : ℕ) {σ : (W × I) → (W × I)}
    (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : Finset ((W × I) × (W × I))) (u : W × I) :
    moment k σ (insert (u, u) S) = 0 := by
  rw [moment_insert k separate S u u, weight_diag k separate S u, mul_zero]

end Moments

section RowSums

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

omit [Fintype W] in
/-- In clique `u.1`, the sum of the conditional weights equals one below depth `k`. -/
theorem weight_clique_row_sum {k : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    {S : Finset ((W × I) × (W × I))} {u : W × I}
    (hS : (localPairs S u.1).card < k)
    (hpos : 0 < tightMoment k (localPairs S u.1)) :
    ∑ j : I, weight k σ S u (u.1, j) = 1 := by
  have hcongr : ∑ j : I, weight k σ S u (u.1, j) =
      ∑ j : I, tightMoment k (insert (u.2, j) (localPairs S u.1)) /
        tightMoment k (localPairs S u.1) :=
    sum_congr rfl fun j _ => weight_same_clique k separate S rfl
  rw [hcongr, ← sum_div, tightMoment_row hcard (localPairs S u.1) hS u.2, div_self hpos.ne']

omit [Fintype W] in
/-- Each conditional edge weight is at most one below depth `k` in clique `u.1`. -/
theorem weight_le_one {k : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    {S : Finset ((W × I) × (W × I))} {u v : W × I}
    (hS : (localPairs S u.1).card < k) :
    weight k σ S u v ≤ 1 := by
  by_cases hσ : σ u = v
  · subst hσ
    rw [weight_involution k separate S u]
  · by_cases hcl : u.1 = v.1
    · rw [weight_same_clique k separate S hcl]
      have hle : tightMoment k (insert (u.2, v.2) (localPairs S u.1)) ≤
          tightMoment k (localPairs S u.1) := by
        rw [← tightMoment_row hcard (localPairs S u.1) hS u.2]
        exact single_le_sum
          (f := fun j : I => tightMoment k (insert (u.2, j) (localPairs S u.1)))
          (fun j _ => tightMoment_nonneg k _) (mem_univ v.2)
      exact div_le_one_of_le₀ hle (tightMoment_nonneg k _)
    · rw [weight_forbidden k σ S hσ hcl]
      exact zero_le_one

omit [DecidableEq I] in
private theorem sum_involution_add_clique
    {σ : (W × I) → (W × I)} (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (u : W × I) (g : W × I → ℝ)
    (hzero : ∀ v : W × I, σ u ≠ v → u.1 ≠ v.1 → g v = 0) :
    ∑ v : W × I, g v = g (σ u) + ∑ j : I, g (u.1, j) := by
  rw [Fintype.sum_prod_type]
  rw [← add_sum_erase univ (fun w : W => ∑ j : I, g (w, j)) (mem_univ u.1)]
  rw [add_comm]
  congr 1
  have hmem : (σ u).1 ∈ univ.erase u.1 := mem_erase.mpr ⟨separate u, mem_univ _⟩
  rw [sum_eq_single (σ u).1]
  · rw [Fintype.sum_eq_single (σ u).2]
    intro j hj
    apply hzero ((σ u).1, j)
    · intro h
      exact hj (congrArg Prod.snd h).symm
    · exact (separate u).symm
  · intro w hw hne
    refine sum_eq_zero fun j _ => ?_
    apply hzero (w, j)
    · intro h
      exact hne (congrArg Prod.fst h).symm
    · exact (mem_erase.mp hw).1.symm
  · intro h
    exact absurd hmem h

/-- In clique `u.1`, the sum of the global moments equals `moment k σ S` below depth `k`. -/
theorem moment_clique_row_sum {k : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    {S : Finset ((W × I) × (W × I))} {u : W × I}
    (hS : (localPairs S u.1).card < k) :
    ∑ j : I, moment k σ (insert (u, (u.1, j)) S) = moment k σ S := by
  by_cases h0 : moment k σ S = 0
  · rw [h0]
    refine sum_eq_zero fun j _ => ?_
    rw [moment_insert k separate S u (u.1, j), h0, zero_mul]
  · have hpos_m : 0 < moment k σ S := lt_of_le_of_ne (moment_nonneg k σ S) (Ne.symm h0)
    have hpos_w : 0 < tightMoment k (localPairs S u.1) :=
      tightMoment_pos_of_moment_pos hpos_m u.1
    calc
      ∑ j : I, moment k σ (insert (u, (u.1, j)) S)
          = ∑ j : I, moment k σ S * weight k σ S u (u.1, j) :=
            sum_congr rfl fun j _ => moment_insert k separate S u (u.1, j)
      _ = moment k σ S * ∑ j : I, weight k σ S u (u.1, j) := (mul_sum _ _ _).symm
      _ = moment k σ S := by rw [weight_clique_row_sum hcard separate hS hpos_w, mul_one]

/-- The sum of the conditional weights at vertex `u` equals two below depth `k`. -/
theorem weight_row_sum {k : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    {S : Finset ((W × I) × (W × I))} {u : W × I}
    (hS : (localPairs S u.1).card < k)
    (hpos : 0 < tightMoment k (localPairs S u.1)) :
    ∑ v : W × I, weight k σ S u v = 2 := by
  rw [sum_involution_add_clique separate u (weight k σ S u)
      (fun v hσ hcl => weight_forbidden k σ S hσ hcl),
    weight_involution k separate S u, weight_clique_row_sum hcard separate hS hpos]
  norm_num

/-- The sum of the global moments at vertex `u` equals `2 * moment k σ S` below depth `k`. -/
theorem moment_row_sum {k : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    {S : Finset ((W × I) × (W × I))} {u : W × I}
    (hS : (localPairs S u.1).card < k) :
    ∑ v : W × I, moment k σ (insert (u, v) S) = 2 * moment k σ S := by
  rw [sum_involution_add_clique separate u (fun v => moment k σ (insert (u, v) S))
      (fun v hσ hcl => moment_insert_forbidden k separate S hσ hcl),
    moment_insert_involution k separate S u, moment_clique_row_sum hcard separate hS, two_mul]

end RowSums

section SignedComposition

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- Ordered edges from `e.1` to all vertices in its clique. -/
def cliqueRowGroup (e : (W × I) × (W × I)) : Finset ((W × I) × (W × I)) :=
  univ.image (fun j : I => (e.1, (e.1.1, j)))

/-- Each positive test set of size at most `t` obeys all symmetric TSP constraints. -/
theorem feasible_positive {k t : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (ht : t < k)
    (inv : Function.Involutive σ) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (hsubtour : ∀ S : Finset ((W × I) × (W × I)), S.card ≤ t →
      (∀ w : W, 0 < tightMoment k (localPairs S w)) →
      ∀ f : (W × I) → Bool, (∃ a b : W × I, f a ≠ f b) →
        2 ≤ (1 / 2 : ℝ) * ∑ u : W × I,
          ∑ v ∈ univ.filter (fun v => f u ≠ f v), weight k σ S u v)
    (S : Finset ((W × I) × (W × I))) (hS : S.card ≤ t) :
    feasible (moment k σ S) (fun u v => moment k σ (insert (u, v) S)) where
  nonneg_q := moment_nonneg k σ S
  nonneg_x := fun u v => moment_nonneg k σ (insert (u, v) S)
  le_q := fun u v => by
    have hloc : (localPairs S u.1).card < k :=
      lt_of_le_of_lt ((localPairs_card_le S u.1).trans hS) ht
    rw [moment_insert k separate S u v]
    calc
      moment k σ S * weight k σ S u v ≤ moment k σ S * 1 :=
        mul_le_mul_of_nonneg_left (weight_le_one hcard separate hloc) (moment_nonneg k σ S)
      _ = moment k σ S := mul_one _
  symm := fun u v => moment_swap k inv separate S u v
  diag := fun u => moment_diag k separate S u
  row_sum := fun u => by
    have hloc : (localPairs S u.1).card < k :=
      lt_of_le_of_lt ((localPairs_card_le S u.1).trans hS) ht
    exact moment_row_sum hcard separate hloc
  subtour := fun f hf => by
    by_cases h0 : moment k σ S = 0
    · rw [h0, mul_zero]
      apply mul_nonneg (by norm_num)
      exact sum_nonneg fun u _ => sum_nonneg fun v _ => moment_nonneg k σ _
    · have hpos_m : 0 < moment k σ S := lt_of_le_of_ne (moment_nonneg k σ S) (Ne.symm h0)
      have hpos_w : ∀ w : W, 0 < tightMoment k (localPairs S w) :=
        tightMoment_pos_of_moment_pos hpos_m
      have hsub := hsubtour S hS hpos_w f hf
      have hmul := mul_le_mul_of_nonneg_left hsub hpos_m.le
      calc
        2 * moment k σ S = moment k σ S * 2 := mul_comm _ _
        _ ≤ moment k σ S *
            ((1 / 2 : ℝ) * ∑ u : W × I,
              ∑ v ∈ univ.filter (fun v => f u ≠ f v), weight k σ S u v) := hmul
        _ = (1 / 2 : ℝ) * ∑ u : W × I,
              ∑ v ∈ univ.filter (fun v => f u ≠ f v),
                moment k σ S * weight k σ S u v := by
              rw [mul_left_comm, mul_sum]
              congr 1
              refine sum_congr rfl fun u _ => ?_
              rw [mul_sum]
        _ = (1 / 2 : ℝ) * ∑ u : W × I,
              ∑ v ∈ univ.filter (fun v => f u ≠ f v),
                moment k σ (insert (u, v) S) := by
              congr 1
              refine sum_congr rfl fun u _ =>
                sum_congr rfl fun v _ => (moment_insert k separate S u v).symm

/-- The matching moments of disjoint cliques with a fixed involution obey `Signed` through level `t`. -/
theorem signed {k t : ℕ} {σ : (W × I) → (W × I)}
    (hcard : Fintype.card I = 2 * k + 1) (ht : t < k)
    (inv : Function.Involutive σ) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (hsubtour : ∀ S : Finset ((W × I) × (W × I)), S.card ≤ t →
      (∀ w : W, 0 < tightMoment k (localPairs S w)) →
      ∀ f : (W × I) → Bool, (∃ a b : W × I, f a ≠ f b) →
        2 ≤ (1 / 2 : ℝ) * ∑ u : W × I,
          ∑ v ∈ univ.filter (fun v => f u ≠ f v), weight k σ S u v) :
    LiftedSubtour.Signed t (moment k σ) where
  normalized := moment_empty k σ
  tests := by
    refine LiftedSubtour.feasible_eval (moment k σ) t cliqueRowGroup ?_
      (feasible_positive hcard ht inv separate hsubtour)
    intro ⟨u, v⟩
    by_cases hσ : σ u = v
    · left
      intro T _
      rw [← hσ]
      exact moment_insert_involution k separate T u
    · by_cases hcl : u.1 = v.1
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · refine mem_image.mpr ⟨v.2, mem_univ _, ?_⟩
          exact Prod.ext rfl (Prod.ext hcl rfl)
        · intro T hT
          unfold cliqueRowGroup
          rw [sum_image]
          · have hloc : (localPairs T u.1).card < k :=
              lt_of_le_of_lt ((localPairs_card_le T u.1).trans hT) ht
            exact moment_clique_row_sum hcard separate hloc
          · intro j₁ _ j₂ _ h
            exact congrArg (fun p : (W × I) × (W × I) => p.2.2) h
      · exact Or.inr (Or.inl fun T _ => moment_insert_forbidden k separate T hσ hcl)

#print axioms sum_localPairs_card
#print axioms moment_empty
#print axioms moment_insert
#print axioms moment_swap
#print axioms moment_diag
#print axioms moment_clique_row_sum
#print axioms moment_row_sum
#print axioms feasible_positive
#print axioms signed

end SignedComposition

end

end CliqueMoments
