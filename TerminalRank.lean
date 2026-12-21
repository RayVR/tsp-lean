import FirstPairs

/-!
# The rank on a subset of vertices

Select a nonempty set of terminals. Each state gives a graph on the same vertices.
For each other vertex, limit the total weight of the states with no path to a terminal.
Only partitions of the terminals require the full rank inequality.
-/

namespace RailBridge
open Finset
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
  {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ} {T : Finset V}

private theorem extra_labels (hT : T.Nonempty) (h f : V → V)
    (hr : ∀ u v, h u = h v → f u = f v) :
    (univ.image f).card - 1 ≤ (T.image f).card - 1 +
      (((univ.image h \ T.image h).filter fun j =>
        f (Function.invFun h j) ∉ T.image f).card) := by
  let J := (univ.image h \ T.image h).filter fun j =>
    f (Function.invFun h j) ∉ T.image f
  have hsub : univ.image f ⊆ T.image f ∪ J.image (f ∘ Function.invFun h) := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    by_cases hn : f v ∈ T.image f
    · exact mem_union_left _ hn
    have he : f (Function.invFun h (h v)) = f v := hr _ _ Function.apply_invFun_apply
    refine mem_union_right _ (mem_image.mpr ⟨h v,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_image_of_mem h (mem_univ v),?_⟩,by rw [he]; exact hn⟩,he⟩)
    intro hmem
    obtain ⟨u,hu,huv⟩ := mem_image.mp hmem
    exact hn (mem_image.mpr ⟨u,hu,hr _ _ huv⟩)
  have hc : (univ.image f).card ≤ (T.image f).card + J.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have ht := card_pos.mpr (hT.image f)
  change (univ.image f).card - 1 ≤ (T.image f).card - 1 + J.card
  omega

/-- Count one vertex for each part that contains no terminal. -/
theorem rank_from_terminals (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (hmiss : ∀ v ∉ T, (∑ i, if ∃ z : V → Bool,
        (∀ e ∈ S i, z (g e).1 = z (g e).2) ∧ ∀ u ∈ T, z v ≠ z u
        then p i else 0) ≤ t)
    (ht : ∀ (h : V → V) (f : I → V → V),
      (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
      (∀ i, ∀ u ∈ T, ∀ v ∈ T, h u = h v → f i u = f i v) →
      (∑ i, p i * (((T.image (f i)).card - 1 : ℕ) : ℝ)) ≤
        (((T.image h).card - 1 : ℕ) : ℝ) * t) :
    RankBound g S p t := by
  refine RankBound.of_vertex fun h f hc hf => ?_
  let J := univ.image h \ T.image h
  have hstep (i : I) :
      p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ) ≤
        p i * (((T.image (f i)).card - 1 : ℕ) : ℝ) +
        ∑ j ∈ J, if f i (Function.invFun h j) ∉ T.image (f i) then p i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (p i),← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast extra_labels hT h (f i) (hf i)) (hp i)
  refine (sum_le_sum fun i _ => hstep i).trans ?_
  rw [sum_add_distrib]
  have hj : (∑ i, ∑ j ∈ J, if f i (Function.invFun h j) ∉ T.image (f i)
      then p i else 0) ≤ (J.card : ℝ) * t := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hm
    have hv : v ∉ T := fun h' => hn (mem_image_of_mem h h')
    refine le_trans ?_ (hmiss v hv)
    refine sum_le_sum fun i _ => ?_
    rw [hf i _ v Function.apply_invFun_apply]
    split_ifs with he hm hm
    · exact hp i
    · exact le_rfl
    · exact le_rfl
    · exfalso
      refine hm ⟨fun w => decide (f i v = f i w),?_,?_⟩
      · intro e h'
        simp only [hc i e h']
      · intro u hu
        have hn' : f i v ≠ f i u := fun q => he (mem_image.mpr ⟨u,hu,q.symm⟩)
        simp [hn']
  refine (add_le_add (ht h f hc (fun i u _ v _ => hf i u v)) hj).trans_eq ?_
  have hs : T.image h ⊆ univ.image h := image_mono h (subset_univ _)
  have hpos := card_pos.mpr (hT.image h)
  have he : (T.image h).card - 1 + J.card = (univ.image h).card - 1 := by
    have := card_sdiff_add_card_eq_card hs
    unfold J
    omega
  rw [← add_mul,← Nat.cast_add,he]

#print axioms rank_from_terminals
end
end RailBridge

/-!
# A necessary rank inequality at the isolation limit

Keep distinct labels on the isolated nonterminals.
Their mean count pays for all parts without terminals.
The full rank bound then implies the rank bound on the terminals.
-/

namespace RailBridge
open Finset
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ} {T : Finset V}
  {A : I → Finset V}

theorem RankBound.restrict (hr : RankBound g S p t)
    (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v ∉ T, t ≤ ∑ i, if v ∈ A i then p i else 0)
    {α : Type} [DecidableEq α] (h : V → α) (f : I → V → α)
    (hc : ∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2)
    (hf : ∀ i, ∀ u ∈ T, ∀ v ∈ T, h u = h v → f i u = f i v) :
    (∑ i, p i * (((T.image (f i)).card - 1 : ℕ) : ℝ)) ≤
      (((T.image h).card - 1 : ℕ) : ℝ) * t := by
  let U := Tᶜ
  let K (i : I) := U ∩ A i
  let H : V → α ⊕ V := fun v => if v ∈ T then .inl (h v) else .inr v
  let F (i : I) (v : V) : α ⊕ V := if v ∈ K i then .inr v else .inl (f i v)
  have hflat (i) (e) (he : e ∈ S i) : F i (g e).1 = F i (g e).2 := by
    by_cases heq : (g e).1 = (g e).2
    · rw [heq]
    obtain ⟨hl,hv⟩ := ha i e he heq
    simp [F,K,hl,hv,hc i e he]
  have ht (i : I) (v : V) (hv : v ∈ T) : F i v = .inl (f i v) := by
    simp [F,K,U,hv]
  have heq (i u v) (hh : H u = H v) : F i u = F i v := by
    unfold H at hh
    split_ifs at hh with hu hv hv <;> try contradiction
    · rw [ht i u hu,ht i v hv,hf i u hu v hv (Sum.inl.inj hh)]
    · rw [Sum.inr.inj hh]
  have hu : (univ.image H).card ≤ (T.image h).card + U.card := by
    rw [← card_disjSum]
    refine card_le_card fun a ha' => ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha'
    by_cases hv : v ∈ T
    · simp only [H,if_pos hv,inl_mem_disjSum]
      exact mem_image_of_mem _ hv
    · simp [H,U,hv]
  have hl (i : I) : (T.image (f i)).card + (K i).card ≤ (univ.image (F i)).card := by
    rw [← card_disjSum]
    apply card_le_card
    intro a hm
    rcases mem_disjSum.mp hm with ⟨z,hz,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨v,mem_univ _,ht i v hv⟩
    · exact mem_image.mpr ⟨v,mem_univ _,if_pos hv⟩
  have hsum : (U.card : ℝ) * t ≤ ∑ i, p i * ((K i).card : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun v hv => hs v (mem_compl.mp hv)).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    simp [K,U,filter_mem_eq_inter]
  have htotal : (univ.image H).card = (T.image h).card + U.card := by
    refine le_antisymm hu ?_
    rw [← card_disjSum]
    apply card_le_card
    intro a hm
    rcases mem_disjSum.mp hm with ⟨z,hz,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨v,mem_univ _,if_pos hv⟩
    · exact mem_image.mpr ⟨v,mem_univ _,if_neg (mem_compl.mp hv)⟩
  suffices (∑ i, p i * (((T.image (f i)).card - 1 : ℕ) : ℝ)) + (U.card : ℝ) * t ≤
      (((T.image h).card - 1 : ℕ) : ℝ) * t + (U.card : ℝ) * t from
    le_of_add_le_add_right this
  refine (add_le_add le_rfl hsum).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun i _ => ?_).trans ((hr H F hflat heq).trans_eq ?_)
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    have := hl i
    have := card_pos.mpr (hT.image (f i))
    omega
  · have hpos := card_pos.mpr (hT.image h)
    rw [← add_mul,← Nat.cast_add,show (univ.image H).card - 1 =
      (T.image h).card - 1 + U.card by omega]

#print axioms RankBound.restrict
end
end RailBridge
