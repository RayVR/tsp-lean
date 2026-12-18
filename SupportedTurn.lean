import EndCycle

/-!
# A specified turn in a triple projection

Keep only the specified pair of edges at the middle vertex.
If its group contains no other vertex, the separator contains the two ends.
The mass of the triple then increases the separator bound by one.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Each positive triple permits two specified incident edges of weight one. -/
theorem supported_turn (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {v a b : V} (ht : 0 < U v a b) :
    ∃ x, SubtourFeasible x ∧ x v a = 1 ∧ x v b = 1 ∧
      ∀ i j, used U i j = 0 → x i j = 0 := by
  classical
  have hva : 0 < used U v a := lt_of_lt_of_le ht
    (single_le_sum (fun j _ => hu.nonneg v a j) (mem_univ b))
  have hvb : 0 < used U v b := by
    rw [hu.arms] at ht
    exact lt_of_lt_of_le ht (single_le_sum (fun j _ => hu.nonneg v b j) (mem_univ a))
  have ha : v ≠ a := by rintro rfl; simp [hu.diagonal] at hva
  have hb : v ≠ b := by rintro rfl; simp [hu.diagonal] at hvb
  have hab : a ≠ b := by rintro rfl; simp [hu.diag] at ht
  let f (i j : V) : ℕ := if used U i j = 0 ∨
    (i = v ∧ j ∉ ({a,b} : Finset V)) ∨ (j = v ∧ i ∉ ({a,b} : Finset V)) then 1 else 0
  have hf (i j) : f i j = f j i := by
    simp only [f,hu.symmetric i j,or_comm (a := i = v ∧ _)]
  have hsep (J : Type) [Fintype J] (hj : 2 ≤ Fintype.card J) (A : J → Finset V)
      (hne : ∀ j, (A j).Nonempty)
      (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
      (hp : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, 0 < f x y) :
      2 * (Fintype.card J - 1) ≤ Fintype.card V - ∑ j, (A j).card := by
    let B j := (A j).erase v
    have hd' (i j) (h : i ≠ j) : Disjoint (B i) (B j) :=
      (hd i j h).mono (erase_subset _ _) (erase_subset _ _)
    have hz (i j) (h : i ≠ j) (x) (hx : x ∈ B i) (y) (hy : y ∈ B j) :
        used U x y = 0 := by
      obtain ⟨hxv,hxi⟩ := mem_erase.mp hx
      obtain ⟨hyv,hyj⟩ := mem_erase.mp hy
      apply Classical.byContradiction
      intro hxy
      have hc := hp i j h x hxi y hyj
      simp [f,hxv,hyv,hxy] at hc
    by_cases hall : ∀ j, (B j).Nonempty
    · have h := hu.support_bound hj B hall hd' hz
      have hsub : univ.biUnion A ⊆ insert v (univ.biUnion B) := by
        intro w hw
        obtain ⟨i,hi,hwi⟩ := mem_biUnion.mp hw
        by_cases he : w = v
        · exact mem_insert.mpr (Or.inl he)
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨he,hwi⟩⟩)
      have hcard := (card_le_card hsub).trans (card_insert_le _ _)
      rw [card_biUnion (fun i _ j _ => hd i j),card_biUnion (fun i _ j _ => hd' i j)] at hcard
      omega
    push_neg at hall
    obtain ⟨i,hi⟩ := hall
    have heq : A i = {v} := by
      have hsub : A i ⊆ {v} := by
        intro w hw
        exact mem_singleton.mpr (Classical.byContradiction fun h =>
          hi ⟨w,mem_erase.mpr ⟨h,hw⟩⟩)
      exact eq_of_subset_of_card_le hsub (by simpa using card_pos.mpr (hne i))
    let R := univ.erase i
    let D (j : R) := A j
    let S := (univ.biUnion D)ᶜ
    have hvi : v ∈ A i := by simp [heq]
    have hR (j : R) : j.val ≠ i := (mem_erase.mp j.property).1
    have hmiss (j : R) (w : V) (hw : w ∈ D j) :
        w ≠ v ∧ w ≠ a ∧ w ≠ b := by
      have hne : w ≠ v := fun h =>
        disjoint_left.mp (hd j i (hR j)) hw (h.symm ▸ hvi)
      have hcost := hp i j (hR j).symm v hvi w hw
      refine ⟨hne,?_,?_⟩
      · rintro rfl
        simp [f,hva.ne',hne] at hcost
      · rintro rfl
        simp [f,hvb.ne',hne] at hcost
    have hvS : v ∈ S := mem_compl.mpr fun h => by
      obtain ⟨j,_,hw⟩ := mem_biUnion.mp h
      exact (hmiss j _ hw).1 rfl
    have haS : a ∈ S := mem_compl.mpr fun h => by
      obtain ⟨j,_,hw⟩ := mem_biUnion.mp h
      exact (hmiss j _ hw).2.1 rfl
    have hbS : b ∈ S := mem_compl.mpr fun h => by
      obtain ⟨j,_,hw⟩ := mem_biUnion.mp h
      exact (hmiss j _ hw).2.2 rfl
    have hsum : (∑ j, (A j).card) = (∑ j : R, (D j).card) + 1 := by
      rw [← sum_erase_add univ _ (mem_univ i),heq,card_singleton]
      rw [sum_subtype R (fun _ => Iff.rfl)]
    have hRcard : Fintype.card R = Fintype.card J - 1 := by
      simp [R,card_erase_of_mem]
    have hdis (j k : R) (hjk : j ≠ k) : Disjoint (D j) (D k) :=
      hd j k (fun h => hjk (Subtype.ext h))
    by_cases h2 : 2 ≤ Fintype.card R
    · have hpos : 0 < tripleMass U S := by
        unfold tripleMass
        apply sum_pos' (fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => hu.nonneg x y z)
        refine ⟨v,hvS,?_⟩
        apply sum_pos' (fun y _ => sum_nonneg fun z _ => hu.nonneg v y z)
        exact ⟨a,haS,sum_pos' (fun z _ => hu.nonneg v a z) ⟨b,hbS,ht⟩⟩
      have h := hu.support_mass_bound h2 D (fun j => hne j) hdis
        (fun j k hjk x hx y hy => hz j k (fun he => hjk (Subtype.ext he))
          x (mem_erase.mpr ⟨(hmiss j _ hx).1,hx⟩)
          y (mem_erase.mpr ⟨(hmiss k _ hy).1,hy⟩))
      have hl : 2 * Fintype.card R + ∑ j, (D j).card < Fintype.card V := by
        exact_mod_cast lt_of_lt_of_le (lt_add_of_pos_right _
          (div_pos hpos (by norm_num : (0:ℝ) < 2))) h
      omega
    have hc : 3 ≤ S.card := by
      have hsub : ({v,a,b} : Finset V) ⊆ S := by simp [insert_subset_iff,hvS,haS,hbS]
      have h := card_le_card hsub
      rwa [card_insert_of_not_mem (by simp [ha,hb]),card_pair hab] at h
    have hsum' := card_add_card_compl (univ.biUnion D)
    change (univ.biUnion D).card + S.card = Fintype.card V at hsum'
    rw [card_biUnion (fun j _ k _ => hdis j k)] at hsum'
    omega
  obtain ⟨x,hx,_,h0⟩ := separator_cycle hn f hf hsep
  have hsum : x v a + x v b = 2 := by
    have h := sum_subset (f := x v) (subset_univ {a,b}) (by
      intro i _ hi
      exact h0 v i (by unfold f; rw [if_pos (Or.inr (Or.inl ⟨rfl,hi⟩))]; decide))
    rw [sum_pair hab,hx.row_sum] at h
    exact h
  have ha1 := subtour_edge_le_one hn hx ha
  have hb1 := subtour_edge_le_one hn hx hb
  exact ⟨x,hx,by linarith,by linarith,fun i j hij => h0 i j (by simp [f,hij])⟩

open CutObjectives in
/-- A potential bounds the cost of the edges that remain after the specified turn. -/
theorem turn_price (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {v a b : V} (ht : 0 < U v a b)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (p : V → ℝ) (hp : ∀ i j, used U i j ≠ 0 → c i j ≤ p i + p j) :
    ∃ x, SubtourFeasible x ∧ x v a = 1 ∧ x v b = 1 ∧
      objective c x ≤ 2 * (∑ i, p i) + (c v a - p v - p a) + (c v b - p v - p b) := by
  obtain ⟨x,hx,ha,hb,h0⟩ := supported_turn hu hn ht
  have hva : v ≠ a := by rintro rfl; simp [hx.diag_zero] at ha
  have hvb : v ≠ b := by rintro rfl; simp [hx.diag_zero] at hb
  have hab : a ≠ b := by rintro rfl; simp [hu.diag] at ht
  let P i j := p i + p j
  let t i j := edgeInd v a i j + edgeInd v b i j
  have ht' (i j) : t i j ≤ x i j := by
    have hz : edgeInd v a i j = 0 ∨ edgeInd v b i j = 0 := by
      by_cases h : i = v ∧ j = a ∨ i = a ∧ j = v
      · right
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [edgeInd,hva,hvb,hab,Ne.symm hva]
      left
      simp only [edgeInd,if_neg (not_or.mp h).1,if_neg (not_or.mp h).2,add_zero]
    unfold t
    rcases hz with h|h
    · rw [h,zero_add]
      exact edgeInd_le_of_one hx hvb hb _ _
    rw [h,add_zero]
    exact edgeInd_le_of_one hx hva ha _ _
  have hle : objective c x + objective P t ≤ objective P x + objective c t := by
    unfold objective
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hij : used U i j = 0
    · have ht0 : t i j = 0 := (le_trans (ht' i j) (h0 i j hij).le).antisymm
        (add_nonneg (edgeInd_nonneg _ _ _ _) (edgeInd_nonneg _ _ _ _))
      simp [h0 i j hij,ht0]
    have hcost : c i j ≤ P i j := hp i j hij
    nlinarith [mul_nonneg (sub_nonneg.mpr hcost) (sub_nonneg.mpr (ht' i j))]
  have htval (d : V → V → ℝ) (hd : ∀ i j, d i j = d j i) :
      objective d t = d v a + d v b := by
    rw [objective_comm,objective_add,objective_edge_value hd,objective_edge_value hd]
  rw [htval P (fun i j => add_comm _ _),htval c hs,
    objective_potential hx.symm hx.row_sum p] at hle
  unfold P at hle
  exact ⟨x,hx,ha,hb,by linarith⟩

#print axioms turn_price
#print axioms supported_turn
end
end HalfCuts
