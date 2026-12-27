import FactorContacts.Regions

/-!
# The cost of the group cuts

The boundary of the union pays for all group cuts.
An outside vertex with three contacts to one group saves two edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

private theorem boundary_tag (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : 2 ≤ t) (ht' : t ≤ 6)
    (he : e ∈ border g (region g L t f B)) :
    e ∈ border g (reach g L t) ∧
    (if (g e).1 ∈ reach g L t then tag g L f (g e).1 else tag g L f (g e).2) = B := by
  simp only [mem_border,in_region] at he
  rw [mem_border]
  by_cases hu : (g e).1 ∈ reach g L t <;> by_cases hv : (g e).2 ∈ reach g L t
  · exact False.elim (he (by rw [hs.internal hp hl ht ht' hu hv]; simp [hu,hv]))
  · simpa [hu,hv] using he
  · simpa [hu,hv] using he
  simp [hu,hv] at he

theorem region_total (hs : Separated L (labels g D k) t f) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : 2 ≤ t) (ht' : t ≤ 6) :
    ∑ B ∈ L.image f, (border g (region g L t f B)).card ≤ (border g (reach g L t)).card := by
  let F B := border g (region g L t f B)
  have hd : (↑(L.image f) : Set (Finset V)).PairwiseDisjoint F := by
    intro A _ B _ hab
    exact disjoint_left.mpr fun _ ha hb => hab
      ((boundary_tag hs hp hl ht ht' ha).2.symm.trans (boundary_tag hs hp hl ht ht' hb).2)
  rw [← card_biUnion hd]
  refine card_le_card fun e he => ?_
  obtain ⟨_,_,hb⟩ := mem_biUnion.mp he
  exact (boundary_tag hs hp hl ht ht' hb).1

theorem Separated.region_lower {n : ℕ} (hs : Separated (large g D) (labels g D k) t f)
    (hw : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → n ≤ (border g A).card)
    (ht' : t ≤ 6) (K : Finset V → Finset V)
    (hd : ∀ B, Disjoint (reach g (large g D) t) (K B)) :
    n * ((large g D).image f).card ≤ n +
      ∑ B ∈ (large g D).image f, (border g (region g (large g D) t f B ∪ K B)).card := by
  let S := (large g D).image f
  let R := region g (large g D) t f
  let T B := R B ∪ K B
  have hsiz (B) (hb : B ∈ S) : 4 ≤ (R B).card := hs.region_size ht' hb
  have hlower : n * S.card ≤ n + ∑ B ∈ S, (border g (T B)).card := by
    by_cases h : 1 < S.card
    · have hc (B) (hb : B ∈ S) : n ≤ (border g (T B)).card := by
        apply hw _ ((hsiz B hb).trans (card_le_card subset_union_left))
        obtain ⟨A,ha,hn⟩ := exists_mem_ne h B
        refine (hsiz A ha).trans (card_le_card ?_)
        intro v hv
        apply mem_compl.mpr
        intro hv'
        rcases mem_union.mp hv' with h₁|h₁
        · exact hn ((in_region.mp hv).2.symm.trans (in_region.mp h₁).2)
        exact disjoint_left.mp (hd B) (in_region.mp hv).1 h₁
      have := sum_le_sum hc
      rw [sum_const,smul_eq_mul,mul_comm] at this
      exact this.trans (Nat.le_add_left _ _)
    exact (Nat.mul_le_mul_left n (show S.card ≤ 1 by omega)).trans (by simp)
  exact hlower

theorem Separated.region_cuts (hs : Separated (large g D) (labels g D k) t f)
    (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (ht : 2 ≤ t) (ht' : t ≤ 6) :
    8 * ((large g D).image f).card +
      2 * (∑ B ∈ (large g D).image f,
        (additions g (reach g (large g D) t) (region g (large g D) t f B)).card) ≤
      8 + (border g (reach g (large g D) t)).card := by
  let S := (large g D).image f
  let W := reach g (large g D) t
  let R := region g (large g D) t f
  let T B := R B ∪ additions g W (R B)
  have hlower : 8 * S.card ≤ 8 + ∑ B ∈ S, (border g (T B)).card :=
    hs.region_lower h8 ht' (fun B => additions g W (R B)) fun _ =>
      disjoint_left.mpr fun _ hv hv' => mem_compl.mp (mem_filter.mp hv').1 hv
  have hu := sum_le_sum (s := S) (fun B _ => savings hg hl
    (show R B ⊆ W from region_subset _ _ _ _ _))
  rw [sum_add_distrib,← mul_sum] at hu
  have hh := region_total hs hp hl ht ht'
  unfold T R W S at *
  omega

end
end RailBridge.FactorSwap
