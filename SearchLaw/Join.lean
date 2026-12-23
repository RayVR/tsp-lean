import SearchLaw.Shore

/-!
# A common choice of contact edges

The two interior walks can have different vertex sets and different prices.
If both use the same nonempty set of contact edges, their union with one copy
of these edges is connected and even.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {t j : E}
variable {A B C R F : Finset E}

private theorem interior_contacts (ha : A ⊆ inside g S) (hb : B ⊆ inside g Sᶜ) :
    Disjoint (A ∪ B) (star (sideGraph g S) none) := by
  rw [root_star,disjoint_left]
  intro e he h
  have hne := (mem_filter.mp h).2
  rcases mem_union.mp he with h|h
  · obtain ⟨h₁,h₂⟩ := mem_inside.mp (ha h)
    simp [h₁,h₂] at hne
  obtain ⟨h₁,h₂⟩ := mem_inside.mp (hb h)
  simp [mem_compl.mp h₁,mem_compl.mp h₂] at hne

private theorem sum_separate {W : Type} [AddCommMonoid W]
    (g : E → V × V) (w : E → W) {S : Finset V}
    (ha : A ⊆ inside g S) (hb : B ⊆ inside g Sᶜ)
    (hc : C ⊆ star (sideGraph g S) none) :
    (∑ e ∈ (A ∪ B) ∪ C, w e) = (∑ e ∈ A, w e) + (∑ e ∈ B, w e) + ∑ e ∈ C, w e := by
  have hab : Disjoint A B := disjoint_left.mpr fun e h k =>
    mem_compl.mp (mem_inside.mp (hb k)).1 (mem_inside.mp (ha h)).1
  have hd := (interior_contacts ha hb).mono_right hc
  rw [sum_union hd,sum_union hab]

omit [DecidableEq E] in
private theorem total_price (g : E → V × V) (w : E → ℝ) (S : Finset V) :
    (∑ e ∈ inside g S, w e) + (∑ e ∈ inside g Sᶜ, w e) +
      (∑ e ∈ star (sideGraph g S) none, w e) = ∑ e, w e := by
  rw [inside,inside,root_star,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases i : (g e).1 ∈ S <;> by_cases j : (g e).2 ∈ S <;> simp [i,j]

private theorem sum_side {J : Finset E} (hn : J ⊆ inside g Sᶜ)
    (he : EvenState (sideGraph g S) (A ∪ C)) (f : V → ZMod 2) :
    let z := fun x => if x ∈ S then f x else 0
    (∑ e ∈ (A ∪ J) ∪ C, (z (g e).1 + z (g e).2)) = 0 := by
  intro z
  let h := Option.elim' 0 (fun v : S => f v.val)
  have hh (i) : h (sideVertex S i) = z i := by
    by_cases hi : i ∈ S <;> simp [z,h,sideVertex,hi]
  specialize he h
  simp only [sideGraph,hh] at he
  rw [← he]
  symm
  apply sum_subset (union_subset_union subset_union_left (Subset.refl _))
  intro e hi ho
  have hne := not_or.mp (mt mem_union.mpr ho)
  have hj := (mem_union.mp ((mem_union.mp hi).resolve_right hne.2)).resolve_left hne.1
  obtain ⟨i,j⟩ := mem_inside.mp (hn hj)
  simp [z,mem_compl.mp i,mem_compl.mp j]

private theorem even_join (ha : A ⊆ inside g S) (hb : B ⊆ inside g Sᶜ)
    (he : EvenState (sideGraph g S) (A ∪ C))
    (he' : EvenState (sideGraph g Sᶜ) (B ∪ C)) :
    EvenState g ((A ∪ B) ∪ C) := by
  intro f
  have h₁ := sum_side hb he f
  have h₂ := sum_side (S := Sᶜ) (by simpa using ha : A ⊆ inside g Sᶜᶜ) he' f
  rw [union_comm B A] at h₂
  apply Eq.trans _ ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _))
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases i : (g e).1 ∈ S <;> by_cases j : (g e).2 ∈ S <;> simp [i,j,add_comm]

private theorem connected_join
    (ha : Joins g (A ∪ R) S) (hb : Joins g (B ∪ F) Sᶜ)
    (hc : C ⊆ star (sideGraph g S) none) (hne : C.Nonempty) :
    Connected g (((A ∪ B) ∪ C) ∪ (R ∪ F)) := by
  intro f hf u v
  have left (x y) (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
    apply ha x hx y hy f
    intro e he
    apply hf
    simp only [mem_inter,mem_union] at he ⊢
    tauto
  have right (x y) (hx : x ∉ S) (hy : y ∉ S) : f x = f y := by
    apply hb x (mem_compl.mpr hx) y (mem_compl.mpr hy) f
    intro e he
    apply hf
    simp only [mem_inter,mem_union] at he ⊢
    tauto
  obtain ⟨e,he⟩ := hne
  have hi := hf e (mem_union_left _ (mem_union_right _ he))
  have hm := hc he
  rw [root_star,mem_filter] at hm
  have eq (x) : f x = f (g e).1 := by
    by_cases i : (g e).1 ∈ S <;> by_cases j : (g e).2 ∈ S <;>
      by_cases k : x ∈ S <;> first
        | exact left _ _ k i
        | exact right _ _ k i
        | exact (left _ _ k j).trans hi.symm
        | exact (right _ _ k j).trans hi.symm
        | simp [i,j] at hm
  exact (eq u).trans (eq v).symm

/-- Prescribe a contact on the cut between two atoms. Three walks use it once each.
Each other contact occurs once in total. Only the interior price ranges enter the error. -/
theorem paired_cut_walks (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : 3 ≤ S.card) (hb : 3 ≤ Sᶜ.card) (hk : (star (sideGraph g S) none).card = 4)
    (h₁ : SixCuts (sideGraph g S)) (h₂ : SixCuts (sideGraph g Sᶜ))
    (ht : t ∈ star (sideGraph g S) none) (w : E → ℝ) {a d b f : ℝ} (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hA : ∀ e ∈ inside g S, a ≤ w e ∧ w e ≤ a+d)
    (hB : ∀ e ∈ inside g Sᶜ, b ≤ w e ∧ w e ≤ b+f) :
    let K := star (sideGraph g S) none
    ∃ X D : E → Finset E,
      (∀ j ∈ K.erase t, EvenState g (X j) ∧ Connected g (X j ∪ D j) ∧
        X j ∩ K = {t,j} ∧ Disjoint (D j) K) ∧
      (∑ j ∈ K.erase t, ((∑ e ∈ X j, w e) + 2 * ∑ e ∈ D j, w e)) ≤
        2 * (∑ e, w e) + (S.card - (1:ℝ))*d + (Sᶜ.card - (1:ℝ))*f -
          (∑ e ∈ K, w e) + 2*w t := by
  intro K
  have h₃ : S ≠ univ := by
    intro he
    simp [he] at hb
  have h₄ : Sᶜ ≠ univ := by
    intro he
    have := congrArg (fun s : Finset V => sᶜ) he
    simp at this
    simp [this] at ha
  obtain ⟨A,R,hL,hp⟩ := three_shore_choices hl (side_quartic hg h₃ hk) h₁ ha ht w hd hA
  have hk' := (congrArg card (other_root g S)).trans hk
  obtain ⟨B,F,hR,hq⟩ := three_shore_choices hl (side_quartic hg h₄ hk') h₂ hb
    (t := t) (by rw [other_root]; exact ht) w hf hB
  rw [other_root] at hR hq
  let X (j) := A j ∪ B j ∪ {t,j}
  let D (j) := R j ∪ F j
  have hsub j (hj : j ∈ K.erase t) : ({t,j} : Finset E) ⊆ K := by
    exact insert_subset ht (singleton_subset_iff.mpr (mem_erase.mp hj).2)
  refine ⟨X,D,?_,?_⟩
  · intro j hj
    obtain ⟨hA,hJ,hE⟩ := hL j hj
    obtain ⟨hB,hJ',hE'⟩ := hR j hj
    have h := subset_union_left.trans hA
    have h' := subset_union_left.trans hB
    refine ⟨even_join h h' hE hE',connected_join hJ hJ' (hsub j hj) (by simp),?_,
      interior_contacts (subset_union_right.trans hA) (subset_union_right.trans hB)⟩
    exact (union_inter_distrib_right _ _ _).trans (by rw [
      disjoint_iff_inter_eq_empty.mp (interior_contacts h h'),empty_union,
      inter_eq_left.mpr (hsub j hj)])
  have hc (j) (hj : j ∈ K.erase t) :
      ((∑ e ∈ X j, w e) + 2 * ∑ e ∈ D j, w e) =
        ((∑ e ∈ A j, w e) + 2 * ∑ e ∈ R j, w e) +
        ((∑ e ∈ B j, w e) + 2 * ∑ e ∈ F j, w e) + w t + w j := by
    have h := (hL j hj).1
    have h' := (hR j hj).1
    have hD : (∑ e ∈ D j, w e) = (∑ e ∈ R j, w e) + ∑ e ∈ F j, w e := by
      simpa [D] using sum_separate g w (subset_union_right.trans h)
        (subset_union_right.trans h') (empty_subset _)
    unfold X
    rw [hD,
      sum_separate g w (subset_union_left.trans h) (subset_union_left.trans h') (hsub j hj),
      sum_pair (mem_erase.mp hj).1.symm]
    ring
  have hsize : (K.erase t).card = 3 := by rw [card_erase_of_mem ht,hk]
  rw [sum_congr rfl hc,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul,hsize]
  push_cast
  linarith only [hp,hq,total_price g w S,sum_erase_add K w ht]

#print axioms paired_cut_walks

open TSPRealTours FractionalCuts

/-- On two atoms, half the total contact price offsets the interior price ranges.
The tour cost times three is at most four times the half-point cost if the offset
covers both range terms. -/
theorem paired_cut_tour (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : 3 ≤ S.card) (hb : 3 ≤ Sᶜ.card) (hk : (star (sideGraph g S) none).card = 4)
    (h₁ : SixCuts (sideGraph g S)) (h₂ : SixCuts (sideGraph g Sᶜ)) (o : V)
    {c : V → V → ℝ} (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z)
    {a d b f : ℝ} (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hA : ∀ e ∈ inside g S, a ≤ c (g e).1 (g e).2 ∧ c (g e).1 (g e).2 ≤ a+d)
    (hB : ∀ e ∈ inside g Sᶜ, b ≤ c (g e).1 (g e).2 ∧ c (g e).1 (g e).2 ≤ b+f) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o ≤ 4 * objective c (graphPoint 4 g) +
      (S.card - (1:ℝ))*d + (Sᶜ.card - (1:ℝ))*f -
      (∑ e ∈ star (sideGraph g S) none, c (g e).1 (g e).2) / 2 := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := card_le_univ S
    omega)
  let K := star (sideGraph g S) none
  let w (e) := c (g e).1 (g e).2
  obtain ⟨t,ht,hmin⟩ := exists_min_image K w (card_pos.mp (by rw [hk]; decide))
  have hprice := sum_le_sum (s := K) hmin
  rw [sum_const,nsmul_eq_mul,hk] at hprice
  push_cast at hprice
  obtain ⟨X,D,hm,hcost⟩ := paired_cut_walks hg hl ha hb hk h₁ h₂ ht w hd hf hA hB
  let p (j) := (∑ e ∈ X j, w e) + 2 * ∑ e ∈ D j, w e
  let B := 4 * objective c (graphPoint 4 g) + (S.card - (1:ℝ))*d +
    (Sᶜ.card - (1:ℝ))*f - (∑ e ∈ K, w e) / 2
  have hsize : (K.erase t).card = 3 := by rw [card_erase_of_mem ht,hk]
  have hs : (∑ j ∈ K.erase t, 3 * p j) ≤ ∑ _ ∈ K.erase t, B := by
    rw [← mul_sum,sum_const,nsmul_eq_mul,hsize]
    unfold B p
    rw [graphPoint_cost _ _ _ cs]
    push_cast
    linarith only [hcost,hprice]
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (card_pos.mp (by rw [hsize]; decide)) hs
  obtain ⟨he,hc,_⟩ := hm j hj
  obtain ⟨l,hl,h⟩ := parity_completion_tour o he hc
  exact ⟨l,hl,(mul_le_mul_of_nonneg_left (h c cs cz ct) (by norm_num : (0:ℝ) ≤ 3)).trans hj'⟩

#print axioms paired_cut_tour

end
end RailBridge.Paired
