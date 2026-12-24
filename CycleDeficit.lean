import CyclePrices

/-!
# Necessary circuit counts in a failed price test

Use one free partition for every length threshold k.
Give each part of size a the weight min(k,a) / k.
A circuit of length d can leave at most (k - d) / k unpaid.
At the root, at most two circuits can each lose one more vertex.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {Q : Finpartition (univ : Finset V)}

omit [Fintype V] [DecidableEq E] in
private theorem part_four (hg : Quartic g) {B : Finset V} (hb : B.Nonempty) :
    4 ≤ (border g (B.image some)).card := by
  obtain ⟨v,hv⟩ := hb
  rw [card_border_eq_boundary]
  exact hg.cuts _ ⟨some v,none,by simp [hv]⟩

omit [DecidableEq E] in
/-- The part at the center meets every circuit. The other parts need to
pay for at most one missing color each, with probability at most one third. -/
private theorem common_part (hg : Quartic g) (P : Finset E)
    (hbound : (∑ B ∈ Q.parts, (border g (B.image some)).card) ≤ 2 * P.card + 4)
    (m : Finset V → ℝ) (hm : ∀ B ∈ Q.parts, m B ≤ 1/3)
    {A : Finset V} (ha : A ∈ Q.parts)
    (hit : ∀ X, Circuit g X → A ∈ (vertices g X).eraseNone.image Q.part) :
    ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
      (∀ X, Circuit g X → 1 ≤ ∑ B ∈ ((vertices g X).eraseNone.image Q.part), z B) ∧
      (∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B)) ≤
        2 + P.card / 6 := by
  let z (B : Finset V) : ℝ := if B = A then 1 else 0
  refine ⟨z,fun B _ => by unfold z; split <;> norm_num,fun X hX => ?_,?_⟩
  · simp [z,hit X hX]
  have hsize := (sum_le_sum fun B hB =>
    part_four hg (Q.nonempty_of_mem_parts hB)).trans hbound
  rw [sum_const,smul_eq_mul] at hsize
  have hsize' : 4 * (Q.parts.card : ℝ) ≤ 2 * P.card + 4 := by
    exact_mod_cast (show 4 * Q.parts.card ≤ 2 * P.card + 4 by omega)
  refine (sum_le_sum (g := fun B => 2 * z B + (1 - z B) * (1/3)) (fun B hB =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm B hB)
      (sub_nonneg.mpr (by unfold z; split <;> norm_num))))).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_const]
  simp only [z,sum_ite_eq',ha,if_true,nsmul_eq_mul]
  linarith only [hsize',Nat.cast_nonneg (α := ℝ) P.card]

private theorem root_loss (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {K : Finset (Finset E)} (hc : ∀ X ∈ K, Circuit g X)
    (hd : (K : Set (Finset E)).PairwiseDisjoint id) :
    (K.filter (fun X => none ∈ vertices g X)).card ≤ 2 := by
  let S := K.filter fun X => none ∈ vertices g X
  have hp : (S : Set (Finset E)).PairwiseDisjoint (fun X => X ∩ star g none) := by
    intro X hx Y hy hne
    exact (hd (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne).mono
      inter_subset_left inter_subset_left
  have he (X) (hX : X ∈ S) : (X ∩ star g none).card = 2 :=
    (hc X (mem_filter.mp hX).1).degree hl (mem_filter.mp hX).2
  have h : (∑ X ∈ S, (X ∩ star g none).card) ≤ 4 := by
    rw [← card_biUnion hp,← hg.degree none]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  rw [sum_congr rfl he,sum_const,smul_eq_mul] at h
  exact (show S.card ≤ 2 by omega)

omit [Fintype E] [DecidableEq E] in
private theorem short_vertices {k : ℕ} {S : Finset V} (hk : 0 < k)
    (h : (∑ B ∈ S.image Q.part, ((min k B.card : ℕ) : ℝ) / k) < 1) :
    k * (1 - ∑ B ∈ S.image Q.part, ((min k B.card : ℕ) : ℝ) / k) ≤
      (k : ℝ) - S.card := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hsmall (B) (hB : B ∈ S.image Q.part) : B.card < k := by
    by_contra! hge
    have he := single_le_sum (f := fun A : Finset V => ((min k A.card : ℕ) : ℝ) / k)
      (fun A _ => by positivity) hB
    simp only [min_eq_left hge,div_self hk'.ne'] at he
    exact not_lt.mpr he h
  have hsub : S ⊆ (S.image Q.part).biUnion id := by
    intro v hv
    exact mem_biUnion.mpr ⟨Q.part v,mem_image_of_mem _ hv,Q.mem_part_self.mpr (mem_univ _)⟩
  have ht : S.card ≤ ∑ B ∈ S.image Q.part, B.card :=
    (card_le_card hsub).trans card_biUnion_le
  rw [← sum_div,mul_sub,mul_one,mul_div_cancel₀ _ hk'.ne']
  apply sub_le_sub_left
  rw [← Nat.cast_sum,sum_congr rfl fun B hb => min_eq_right (hsmall B hb).le]
  exact_mod_cast ht

private theorem short_circuit (hl : ∀ e, (g e).1 ≠ (g e).2)
    {k : ℕ} (hk : 0 < k) {X : Finset E} (hx : Circuit g X)
    (h : (∑ B ∈ (vertices g X).eraseNone.image Q.part, ((min k B.card : ℕ) : ℝ) / k) < 1) :
    k * (1 - ∑ B ∈ (vertices g X).eraseNone.image Q.part, ((min k B.card : ℕ) : ℝ) / k) ≤
      ((k - X.card : ℕ) : ℝ) + if none ∈ vertices g X then 1 else 0 := by
  refine (short_vertices hk h).trans ?_
  have hsub : vertices g X ⊆ (vertices g X).eraseNone.image some ∪
      (if none ∈ vertices g X then {none} else ∅) := by
    rintro (_|v) hv
    · simp [hv]
    exact mem_union_left _ (mem_image_of_mem some (mem_eraseNone.mpr hv))
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  rw [card_image_of_injective _ (Option.some_injective V),← hx.card hl] at hcard
  rw [sub_le_iff_le_add]
  split_ifs at hcard ⊢ <;> simp only [card_empty,card_singleton] at hcard <;>
    norm_cast <;> omega

omit [Fintype E] in
/-- Forget the colors of the two families. Disjointness of their edges remains. -/
private theorem uncovered_family (hl : ∀ e, (g e).1 ≠ (g e).2)
    {z : Finset V → ℝ} {s : ℝ} (hf : ¬ CircuitPackingBound g Q z s) :
    ∃ K : Finset (Finset E), (∀ X ∈ K, Circuit g X ∧
        (∑ B ∈ (vertices g X).eraseNone.image Q.part, z B) < 1) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      s < ∑ X ∈ K, (1 - ∑ B ∈ (vertices g X).eraseNone.image Q.part, z B) := by
  unfold CircuitPackingBound at hf
  push_neg at hf
  obtain ⟨J,X,hX,hq,hopp,hlt⟩ := hf
  let I := univ.sigma J
  let Y (i : Σ _ : Bool, V) := X i.1 i.2
  have he (i) (hi : i ∈ I) := hX i.1 i.2 (mem_sigma.mp hi).2
  have hd : (I : Set (Σ _ : Bool, V)).PairwiseDisjoint Y := by
    rintro ⟨b,j⟩ hj ⟨c,k⟩ hk hne
    have hj' := (mem_sigma.mp hj).2
    have hk' := (mem_sigma.mp hk).2
    by_cases h : b = c
    · subst c
      have hn : j ≠ k := fun h => hne (by rw [h])
      refine disjoint_left.mpr fun e h1 h2 => ?_
      have hs := disjoint_left.mp (hq b j hj' k hk' hn)
      have h3 := ends_mem (g := g) h1
      have h4 := ends_mem (g := g) h2
      by_cases h0 : (g e).1 = none
      · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (show (g e).2 ≠ none from
          fun h => hl e (h0.trans h.symm))
        exact hs (mem_image_of_mem _ (mem_eraseNone.mpr (hv ▸ h3.2)))
          (mem_image_of_mem _ (mem_eraseNone.mpr (hv ▸ h4.2)))
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp h0
      exact hs (mem_image_of_mem _ (mem_eraseNone.mpr (hv ▸ h3.1)))
        (mem_image_of_mem _ (mem_eraseNone.mpr (hv ▸ h4.1)))
    cases b <;> cases c <;> first
      | contradiction
      | exact hopp j hj' k hk'
      | exact (hopp k hk' j hj').symm
  have hi : Set.InjOn Y I := by
    intro i hi j hj h
    by_contra hne
    obtain ⟨e,he'⟩ := (he i hi).1.ne
    exact disjoint_left.mp (hd hi hj hne) he' (h ▸ he')
  refine ⟨I.image Y,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact he i hi
  · intro A hA B hB hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hB
    exact hd hi hj (fun h => hn (congrArg Y h))
  rw [sum_image hi,sum_sigma]
  exact hlt

private theorem unpaid_length (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {k : ℕ} (hk : 0 < k) {s : ℝ}
    (hf : ¬ CircuitPackingBound g Q (fun B => ((min k B.card : ℕ) : ℝ) / k) s) :
    ∃ K : Finset (Finset E), (∀ X ∈ K, Circuit g X ∧ X.card < k) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      k * s < ((∑ X ∈ K, (k - X.card) : ℕ) : ℝ) + 2 := by
  obtain ⟨L,hc,hd,hlt⟩ := uncovered_family hl hf
  let K := L.filter (fun X => X.card < k)
  refine ⟨K,fun X hx => ⟨(hc X (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩,
    fun _ hx _ hy hne => hd (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne,?_⟩
  have hu := mul_lt_mul_of_pos_left hlt (Nat.cast_pos (α := ℝ) |>.mpr hk)
  rw [mul_sum] at hu
  have hsum := hu.trans_le (sum_le_sum fun X hx =>
    short_circuit hl hk (hc X hx).1 (hc X hx).2)
  rw [sum_add_distrib,← Nat.cast_sum,sum_boole] at hsum
  have he : (∑ X ∈ L, (k - X.card)) = ∑ X ∈ K, (k - X.card) := by
    refine (sum_subset (filter_subset _ L) ?_).symm
    intro X hx hy
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hy (mem_filter.mpr ⟨hx,h⟩)))
  rw [he] at hsum
  exact hsum.trans_le (add_le_add le_rfl (by
    exact_mod_cast root_loss hg hl (fun X hx => (hc X hx).1) hd))

omit [Fintype E] [DecidableEq E] in
private theorem part_cost {k : ℕ} (hk : 0 < k) (Q : Finpartition (univ : Finset V)) :
    let z (B : Finset V) := ((min k B.card : ℕ) : ℝ) / k
    6 * k * (∑ B ∈ Q.parts, (2 * z B + (1 - z B) * (1/6))) =
      11 * ((∑ B ∈ Q.parts, min k B.card : ℕ) : ℝ) + k * Q.parts.card := by
  intro z
  have hpart (B : Finset V) :
      6 * k * (2 * z B + (1 - z B) * (1/6)) = 11 * ((min k B.card : ℕ) : ℝ) + k := by
    have he : k * z B = ((min k B.card : ℕ) : ℝ) :=
      mul_div_cancel₀ _ (by positivity)
    linarith only [he]
  rw [mul_sum,sum_congr rfl (fun B _ => hpart B),sum_add_distrib,← mul_sum,← Nat.cast_sum,
    sum_const,nsmul_eq_mul,mul_comm (Q.parts.card : ℝ)]

private theorem length_deficit (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (P : Finset E) {d : ℕ} (m : Finset V → ℝ)
    (he : ∑ B ∈ Q.parts, max (6 * m B - 1) 0 ≤ d)
    (hf : ∀ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) →
        ¬ CircuitPackingBound g Q z (2 + P.card / 6 -
          ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B))) :
    ∀ k : ℕ, 0 < k → ∃ K : Finset (Finset E), (∀ X ∈ K, Circuit g X ∧ X.card < k) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      (12 + P.card) * k < 12 + 11 * (∑ B ∈ Q.parts, min k B.card) +
        k * Q.parts.card + (k - 1) * d + 6 * ∑ X ∈ K, (k - X.card) := by
  intro k hk
  let z (B : Finset V) := ((min k B.card : ℕ) : ℝ) / k
  have hz (B) (_ : B ∈ Q.parts) : 0 ≤ z B ∧ z B ≤ 1 := by
    unfold z
    refine ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < k)).mpr ?_⟩
    exact_mod_cast min_le_left _ _
  obtain ⟨K,hK,hdis,hcost⟩ := unpaid_length hg hl hk (hf z hz)
  refine ⟨K,hK,hdis,?_⟩
  have hc := part_cost hk Q
  change 6 * k * (∑ B ∈ Q.parts, (2 * z B + (1 - z B) * (1/6))) = _ at hc
  have hpart (B) (hB : B ∈ Q.parts) :
      6 * k * (2 * z B + (1 - z B) * m B) ≤
        6 * k * (2 * z B + (1 - z B) * (1/6)) + ((k:ℝ) - 1) * max (6 * m B - 1) 0 := by
    have hb : (1:ℝ) ≤ ((min k B.card : ℕ) : ℝ) := by
      exact_mod_cast le_min hk (Q.nonempty_of_mem_parts hB).card_pos
    have hz' : k * z B = ((min k B.card : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
    have h₁ : 0 ≤ k * (1 - z B) := mul_nonneg (by positivity) (sub_nonneg.mpr (hz B hB).2)
    have h₂ : k * (1 - z B) ≤ (k:ℝ) - 1 := by linarith only [hz',hb]
    have ht := mul_le_mul_of_nonneg_left (le_max_left (6 * m B - 1) 0) h₁
    have hu := mul_le_mul_of_nonneg_right h₂ (le_max_right (6 * m B - 1) 0)
    linarith only [ht,hu]
  have hsum := sum_le_sum hpart
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have ht := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr
    (show (1:ℝ) ≤ k by exact_mod_cast hk))
  have hreal : (12 + (P.card : ℝ)) * k <
      12 + 11 * ((∑ B ∈ Q.parts, min k B.card : ℕ) : ℝ) + k * Q.parts.card +
        ((k - 1 : ℕ) : ℝ) * d + 6 * ((∑ X ∈ K, (k - X.card) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    linarith only [hc,hcost,hsum,ht]
  exact_mod_cast hreal

/-- A partition that fails the circuit condition has a strict deficit at
every length threshold. Each part misses a circuit. The circuit families
can change with the length threshold. -/
theorem circuits_of_failure (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (o : V) (P : Finset E) {d : ℕ} (m : Finset V → ℝ)
    (hm : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, m B ≤ 1/3)
    (he : ∑ B ∈ (clusters (interior g o) (univ \ P) univ).parts, max (6 * m B - 1) 0 ≤ d)
    (hn : let Q := clusters (interior g o) (univ \ P) univ
      ¬ ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
        CircuitPackingBound g Q z (2 + P.card / 6 -
          ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B))) :
      let Q := clusters (interior g o) (univ \ P) univ
      (∀ A ∈ Q.parts, ∃ X, Circuit g X ∧ vertices g X ⊆ (A.image some)ᶜ) ∧
      ∀ k : ℕ, 0 < k → ∃ K : Finset (Finset E), (∀ X ∈ K, Circuit g X ∧ X.card < k) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      (12 + P.card) * k < 12 + 11 * (∑ B ∈ Q.parts, min k B.card) +
        k * Q.parts.card + (k - 1) * d + 6 * ∑ X ∈ K, (k - X.card) := by
  intro Q
  refine ⟨?_,length_deficit hg hl P m he (fun z hz h => hn ⟨z,hz,h⟩)⟩
  classical
  intro A hA
  by_contra! hh
  have hit (X) (hx : Circuit g X) :
      A ∈ (vertices g X).eraseNone.image Q.part := by
    obtain ⟨v,hv,hv'⟩ := not_subset.mp (hh X hx)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (not_not.mp (fun h => hv' (mem_compl.mpr h)))
    exact mem_image.mpr ⟨u,mem_eraseNone.mpr hv,Q.part_eq_of_mem hA hu⟩
  obtain ⟨z,hz,hcover,hbound⟩ :=
    common_part hg P (interior_partition_boundary hg o P) m hm hA hit
  exact hn ⟨z,hz,CircuitPackingBound.of_cover (sub_nonneg.mpr hbound) hcover⟩

#print axioms circuits_of_failure
end
end RailBridge.Paired
