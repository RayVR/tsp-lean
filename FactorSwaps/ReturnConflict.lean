import FactorSwaps.ReturnSet

/-!
# Two returns along the same end edges

Both returns use the same edges of color one on the first cycle.
Their next edges have color two. Four new vertices suffice only if
both returns have the same middle edge, which would need two colors.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y : Finset E} {A B P T : Finset V} {u v : V}
    {k l : E → Fin 4} {e : E}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem closed_pair (h₀ : Closed g (edges k 0) A)
    (h₁ : Closed g (edges k 1) A) : Closed g (firstPair k) A := by
  intro j hj
  rcases first_iff.mp hj with h|h
  · exact h₀ _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact h₁ _ (mem_filter.mpr ⟨mem_univ _,h⟩)

private theorem two_more (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (hc : P.card = 2) (hc₀ : Closed g (edges k 0) P)
    (hs : P ⊆ T) (ht : Closed g (edges k 1) T) : 4 ≤ T.card := by
  have hn := card_le_card hs
  have he := closed_match hl hp 1 ht
  by_contra! h
  have ht' := eq_of_subset_of_card_le hs (by omega)
  rw [← ht'] at ht
  have := hg.lower (first_two hl hp) (card_pos.mp (by omega : 0 < P.card)) (closed_pair hc₀ ht)
  omega

private theorem no_returns {R : Finset V}
    (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (ha : Closed g (firstPair k) A) (h8 : A.card ≤ 8)
    (hc : P.card = 2) (hc₀ : Closed g (edges k 0) P) (hs : P ⊆ A)
    (hT : P ⊆ T) (hT6 : T.card ≤ 6) (hT₁ : Closed g (edges k 1) (A ∩ T))
    (hT₀ : Closed g (edges k 0) (T \ A)) (hT₂ : Closed g (edges k 2) (T \ P))
    (hR : P ⊆ R) (hR6 : R.card ≤ 6) (hR₁ : Closed g (edges k 1) R)
    (hR₂ : Closed g (edges k 2) (R \ P)) : False := by
  let W := T ∩ R
  have hw : P ⊆ W := subset_inter hT hR
  have hw₁ : Closed g (edges k 1) (A ∩ W) := by
    rw [show A ∩ W = (A ∩ T) ∩ R from (inter_assoc _ _ _).symm]
    exact hT₁.inter hR₁
  have hw₂ : Closed g (edges k 2) (W \ P) := by
    rw [show W \ P = (T \ P) ∩ (R \ P) by ext; simp [W]; tauto]
    exact hT₂.inter hR₂
  have hi := two_more hg hl hp hc hc₀ (subset_inter hs hw) hw₁
  have ho := hg.half_outside hl hp ha h8 hw₂
  rw [show A ∩ (W \ P) = (A ∩ W) \ P by ext; simp [and_assoc]] at ho
  have hs₁ := card_sdiff_add_card_eq_card (subset_inter hs hw)
  have hs₂ := card_sdiff_add_card_eq_card hw
  have ht : W ⊆ T := inter_subset_left
  have hr : W ⊆ R := inter_subset_right
  have hwt := card_le_card ht
  have hwr := card_le_card hr
  have he : T = R :=
    (eq_of_subset_of_card_le ht (by omega)).symm.trans (eq_of_subset_of_card_le hr (by omega))
  subst R
  have h₁ : Closed g (edges k 1) A :=
    fun _ hj => ha _ (first_iff.mpr (.inr (mem_filter.mp hj).2))
  have hout := closed_pair hT₀ (hR₁.diff h₁)
  have hi' := card_le_card (subset_inter hs hT)
  have hi'' := card_sdiff_add_card_inter T A
  rw [inter_comm] at hi''
  have hn : 0 < (T \ A).card := by
    by_contra! hz
    have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (T \ A).card = 0))
    have : A ∩ (W \ P) = W \ P := inter_eq_right.mpr (sdiff_subset.trans (ht.trans hsub))
    have hx := hg.half_outside hl hp ha h8 hw₂
    rw [this] at hx
    omega
  have := hg.lower (first_two hl hp) (card_pos.mp hn) hout
  omega

private theorem split_return (ha : Closed g (firstPair k) (cell g (firstPair k) v))
    (ht : Closed g (edges (exchange g v k) 0) T) :
    let A := cell g (firstPair k) v
    Closed g (edges k 1) (A ∩ T) ∧ Closed g (edges k 0) (T \ A) := by
  intro A
  constructor
  · intro j hj
    have h₁ : k j = 1 := (mem_filter.mp hj).2
    have hi : (g j).1 ∈ A ↔ (g j).2 ∈ A := ha j (first_iff.mpr (.inr h₁))
    by_cases h : (g j).1 ∈ A
    · have he : j ∈ edges (exchange g v k) 0 := mem_filter.mpr
        ⟨mem_univ _,by rw [exchange,if_pos h,h₁]; decide⟩
      simp [h,hi.mp h,ht j he]
    simp [h,mt hi.mpr h]
  intro j hj
  have h₀ : k j = 0 := (mem_filter.mp hj).2
  have hi : (g j).1 ∈ A ↔ (g j).2 ∈ A := ha j (first_iff.mpr (.inl h₀))
  by_cases h : (g j).1 ∈ A
  · simp [h,hi.mp h]
  have he : j ∈ edges (exchange g v k) 0 :=
    mem_filter.mpr ⟨mem_univ _,by rw [exchange,if_neg h,h₀]⟩
  simp [h,mt hi.mpr h,ht j he]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem swap_first (k : E → Fin 4) :
    firstPair (Equiv.swap 0 1 ∘ k) = firstPair k := by
  ext j
  rw [first_iff,first_iff]
  simp only [Function.comp_apply]
  generalize k j = x
  revert x
  decide

theorem swap_exchange (g : E → V × V) (v : V) (k : E → Fin 4) :
    exchange g v (Equiv.swap 0 1 ∘ exchange g v k) = Equiv.swap 0 1 ∘ k := by
  funext j
  simp only [exchange,swap_first,exchange_first,Function.comp_apply]
  split <;> simp

theorem common_ends (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : (cell g (firstPair k) v).card ≤ 8)
    (hb : (cell g (nextPair k) v).card ≤ 6)
    (he : e ∈ star g v) (h₀ : k e = 0) :
    cell g (firstPair k) v ∩ cell g (nextPair k) v = {(g e).1,(g e).2} := by
  have hf := (mem_inter.mp (cell_edge hl he (first_iff.mpr (.inl h₀)))).2
  have hn := (mem_inter.mp (cell_edge hl he (next_iff.mpr (.inl h₀)))).2
  apply (eq_of_subset_of_card_le _ _).symm
  · simp [insert_subset_iff,(mem_inside.mp hf).1,(mem_inside.mp hf).2,
      (mem_inside.mp hn).1,(mem_inside.mp hn).2]
  rw [hg.short_inter hl hp (cell_closed _ _ _) (cell_closed _ _ _) ha hb
    (mem_cell _ _ _) (mem_cell _ _ _),card_pair (hl e)]

/-- A short cycle in colors zero and two before the exchange can share its end
edge with a short cycle in colors one and two afterwards only at a higher cost. -/
theorem Girth.two_returns (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : (cell g (firstPair k) v).card ≤ 8)
    (hb : (cell g (nextPair k) v).card ≤ 6)
    (hc : (cell g (nextPair (Equiv.swap 0 1 ∘ exchange g v k)) v).card ≤ 6) :
    10 < (cell g (nextPair (exchange g v k)) v).card ∨
    10 < (cell g (nextPair (Equiv.swap 0 1 ∘ k)) v).card := by
  by_contra hbad
  have hn := not_or.mp hbad
  replace hn := And.intro (le_of_not_gt hn.1) (le_of_not_gt hn.2)
  let l := Equiv.swap 0 1 ∘ exchange g v k
  have hpl : Proper g l := proper_permute (exchange_proper hl hp v) _
  have hal : (cell g (firstPair l) v).card ≤ 8 := by
    unfold l
    rw [swap_first,exchange_first]
    exact ha
  have hl' : (cell g (nextPair (exchange g v l)) v).card ≤ 10 := by
    unfold l
    rw [swap_exchange]
    exact hn.2
  obtain ⟨a,_,hs,hk⟩ := hp v
  have he : a 0 ∈ star g v := hs ▸ mem_image_of_mem a (mem_univ 0)
  have he' : l (a 0) = 0 := by
    unfold l
    rw [Function.comp_apply,exchange_at hl k v v he,if_pos (mem_cell _ _ _),hk]
    decide
  let A := cell g (firstPair k) v
  let P := A ∩ cell g (nextPair k) v
  have hP : cell g (firstPair l) v ∩ cell g (nextPair l) v = P :=
    (common_ends hg hl hpl hal hc he he').trans (common_ends hg hl hp ha hb he (hk 0)).symm
  obtain ⟨T,ht,ht6,ht₀,ht₂⟩ := hg.return_set hl hp ha hb hn.1
  obtain ⟨R,hr,hr6,hr₁,hr₂⟩ := hg.return_set hl hpl hal hc hl'
  have hr' : edges (exchange g v l) 0 = edges k 1 := by
    unfold l
    rw [swap_exchange]
    ext j
    simp only [edges,mem_filter,mem_univ,true_and,Function.comp_apply]
    generalize k j = x
    revert x
    decide
  have hr'' : edges l 2 = edges k 2 := by
    rw [← color_two_fixed g v k]
    unfold l
    ext j
    simp only [edges,mem_filter,mem_univ,true_and,Function.comp_apply]
    generalize exchange g v k j = x
    revert x
    decide
  rw [hr'] at hr₁
  rw [hr'',hP] at hr₂
  rw [hP] at hr
  have h₁ := split_return (cell_closed _ _ _) ht₀
  exact no_returns hg hl hp (cell_closed _ _ _) ha
    (hg.short_inter hl hp (cell_closed _ _ _) (cell_closed _ _ _) ha hb
      (mem_cell _ _ _) (mem_cell _ _ _))
    ((closed_zero_first (cell_closed _ _ _)).inter (closed_zero_next (cell_closed _ _ _)))
    inter_subset_left ht ht6 h₁.1 h₁.2 ht₂ hr hr6 hr₁ hr₂

#print axioms Girth.two_returns

end
end RailBridge.FactorSwap
