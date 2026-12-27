import TurnJoins.Discount

/-!
# A large part with few other vertices

If one free part omits fewer than six vertices, each cycle of
a factor must meet that part. Only the uniform law can need repairs.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

theorem covers_factor (hG : Girth g 6) (hX : Two g X) (hr : R ∈ (clusters g D univ).parts)
    (hs : (univ \ R).card < 6) :
    (clusters g (X ∪ D) univ).parts.card = 1 := by
  obtain ⟨v,hv⟩ := (clusters g D univ).nonempty_of_mem_parts hr
  let P := clusters g (X ∪ D) univ
  have ha (A) (hA : A ∈ P.parts) : v ∈ A := by
    have hc := part_closed hA
    have hn := hG.lower hX (P.nonempty_of_mem_parts hA) (hc.restrict subset_union_left)
    by_contra h
    have he : A ⊆ univ \ R := by
      intro u hu
      refine mem_sdiff.mpr ⟨mem_univ _,fun h' => h ((show R ⊆ A from ?_) hv)⟩
      have he := (hc.restrict (show D ⊆ X ∪ D from subset_union_right)).contains hu
      rwa [cell,(clusters g D univ).part_eq_of_mem hr h'] at he
    have := card_le_card he
    omega
  refine card_eq_one.mpr ⟨P.part v,?_⟩
  exact Subset.antisymm (fun A hA => mem_singleton.mpr (P.part_eq_of_mem hA (ha _ hA)).symm)
    (singleton_subset_iff.mpr (P.part_mem.mpr (mem_univ v)))

theorem covers_pair (hg : Quartic g) (hG : Girth g 6) (hX : Two g X)
    (hr : R ∈ (clusters g D univ).parts) (hs : (univ \ R).card < 6) :
    pairExcess g D X = 0 := by
  rw [pairExcess,covers_factor hG hX hr hs,
    covers_factor hG (hX.other hg (hG.loopless (by decide))) hr hs]
  norm_num

theorem four_discount (hw : Ten.CutBound g)
    (hr : R ∈ (clusters g D univ).parts) (hR : ∀ A ∈ (clusters g D univ).parts, A.card ≤ R.card)
    (hp : 5 ≤ (univ \ D).card) :
    2/5 * (∑ A ∈ (clusters g D univ).parts.erase R, levelFee 4 A) ≤
      (199/1200 : ℝ) * (((univ \ D).card : ℝ) - 4) := by
  let P := clusters g D univ
  have hn : (5:ℝ) ≤ (univ \ D).card := by exact_mod_cast hp
  by_cases h : (univ \ R).Nonempty
  · have hd : (4:ℝ) ≤ (border g R).card := by
      have he := shore_bound hw (by decide : 1 ≤ 1)
        (card_pos.mpr (P.nonempty_of_mem_parts hr)) (card_pos.mpr h)
      exact_mod_cast he
    have hu (A) (ha : A ∈ P.parts.erase R) :
        16 * levelFee 4 A ≤ ((border g A).card : ℝ) := by
      obtain ⟨hne,hA⟩ := mem_erase.mp ha
      have h1 : 1 ≤ A.card := card_pos.mpr (P.nonempty_of_mem_parts hA)
      have h2 : 1 ≤ (univ \ A).card := (h1.trans (hR A hA)).trans
        (card_le_card fun v hv => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
      have he : (4:ℝ) ≤ (border g A).card := by
        exact_mod_cast shore_bound hw (by decide : 1 ≤ 1) h1 h2
      have hpow : (2:ℝ)^2 ≤ 2^(min A.card 4 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      unfold levelFee
      exact le_trans (by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith only [hpow]) he
    have ht := sum_le_sum hu
    rw [← mul_sum] at ht
    have hb : (∑ A ∈ P.parts, ((border g A).card : ℝ)) ≤ 2 * (univ \ D).card := by
      have hb := border_sum_le (g := g) (univ \ D)
      rw [show univ \ (univ \ D) = D by ext; simp] at hb
      exact_mod_cast hb
    rw [← add_sum_erase _ (fun A => ((border g A).card : ℝ)) hr] at hb
    unfold P at ht
    linarith only [hn,hd,ht,hb]
  have h0 : P.parts.erase R = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha => by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts hA
    exact h ⟨v,mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hA hr hne) hv⟩⟩
  unfold P at h0
  rw [h0,sum_empty]
  linarith only [hn]

#print axioms covers_pair
#print axioms four_discount

end
end RailBridge.FactorSwap
