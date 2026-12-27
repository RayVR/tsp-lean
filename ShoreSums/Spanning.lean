import ShoreSums.Partitions

/-!
# A certificate on the quotient with two uses of each link

Nine connected spanning sets with at most two uses per link
give the partition bound for the boundary sum at scale nine.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}
    {A B : Finset V} {w r : ℕ}

omit [Fintype E] [DecidableEq I] in
private theorem spanning_changes {h : E → I × I} {W : Finset E}
    (hc : Connected h W) {Y : Type} [DecidableEq Y] (f : I → Y) (P : Finset E)
    (hp : ∀ e, e ∉ P → f (h e).1 = f (h e).2) :
    (univ.image f).card - 1 ≤ (W ∩ P).card := by
  have h : Connected h ((W \ P) ∪ W ∩ P) := connected_mono hc fun e he =>
    mem_union.mpr (by by_cases hh : e ∈ P <;> simp [hh,he])
  exact connected_rank h f fun e he => hp _ (mem_sdiff.mp he).2

theorem spanning_bound {h : E → I × I} {k : ℕ} {W : Fin k → Finset E}
    (hc : ∀ j, Connected h (W j)) (hu : ∀ e, copies W e ≤ 2)
    {F : Finset (Finset I)} (hd : (F : Set (Finset I)).PairwiseDisjoint id)
    (hn : ∀ Q ∈ F, Q.Nonempty) (he : F.biUnion id = univ) :
    k * F.card ≤ k + ∑ Q ∈ F, (border h Q).card := by
  have hex (i : I) (_hi : i ∈ univ) : ∃! Q, Q ∈ F ∧ i ∈ Q := by
    obtain ⟨Q,hQ,hi⟩ := mem_biUnion.mp (show i ∈ F.biUnion id from he.symm ▸ mem_univ i)
    refine ⟨Q,⟨hQ,hi⟩,fun R hR => ?_⟩
    exact Classical.byContradiction fun hne => disjoint_left.mp (hd hR.1 hQ hne) hR.2 hi
  let T : Finpartition (univ : Finset I) := Finpartition.ofExistsUnique F
    (fun _ _ => subset_univ _) hex (fun he => not_nonempty_empty (hn _ he))
  have ht : T.parts = F := rfl
  have hi : univ.image T.part = F := by
    rw [← ht]
    refine Subset.antisymm (image_subset_iff.mpr fun _ hv => T.part_mem.mpr hv) ?_
    intro Q hQ
    obtain ⟨i,hi⟩ := hn Q (ht ▸ hQ)
    exact mem_image.mpr ⟨i,mem_univ _,T.part_eq_of_mem hQ hi⟩
  let P := (inside h univ).filter fun e => T.part (h e).1 ≠ T.part (h e).2
  have hp (e) (he : e ∉ P) : T.part (h e).1 = T.part (h e).2 :=
    by simpa [P,inside] using he
  have hr := sum_le_sum (s := univ) fun j _ => spanning_changes (hc j) T.part P hp
  rw [hi,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← copies_sum] at hr
  have hs := sum_le_sum (s := P) fun e _ => hu e
  rw [sum_const,smul_eq_mul] at hs
  have hb : (∑ Q ∈ F, (border h Q).card) = 2 * P.card := by
    rw [← ht,border_sum,univ_border,card_empty,zero_add]
  rw [hb]
  have := Nat.mul_le_mul_left k (show F.card ≤ 1 + (F.card - 1) by omega)
  rw [mul_add,mul_one] at this
  omega

/-- Check the quotient by a finite list of connected spanning sets.
There is no upper bound on the number of ports in a block. -/
theorem nine_sum_of_blocks (hg : Quartic g) (hG : Girth g 5) (hs : LocalCuts g l 108 12)
    (hb : ∀ i, 60 * (border (Prod.map l l ∘ g) {i}).card ≤ 540 + (block l i).card)
    {W : Fin 9 → Finset E}
    (hc : ∀ j, Connected (Prod.map l l ∘ g) (W j)) (hu : ∀ e, copies W e ≤ 2) :
    ShoreSum g 108 12 := by
  refine hs.transfer (QuotientSum.of_partitions hb ?_) (by decide) hg hG
  intro F hd hn he
  have := spanning_bound hc hu hd hn he
  omega

#print axioms spanning_bound
#print axioms nine_sum_of_blocks

end
end RailBridge.FactorSwap
