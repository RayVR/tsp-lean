import ShoreSums.Reserve

/-!
# Transfer a boundary sum from the quotient

It suffices to test disjoint sets of entire blocks in the quotient.
Each omitted vertex there has one fifth of the value of an omitted
vertex in the graph.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}
    {A B : Finset V} {w r : ℕ}

/-- A family of disjoint nonempty sets of blocks gets one exemption.
Its other costs use the boundary and the volume of the omitted blocks. -/
def QuotientSum (g : E → V × V) (l : V → I) (w r : ℕ) : Prop :=
  ∀ F : Finset (Finset I), (F : Set (Finset I)).PairwiseDisjoint id →
    (∀ Q ∈ F, Q.Nonempty) → 5*w * F.card + (∑ Q ∈ F, volume l Q) ≤ 5*w +
      5*r * (∑ Q ∈ F, (border (Prod.map l l ∘ g) Q).card) + Fintype.card V

omit [DecidableEq E] in
private theorem project_family (hq : QuotientSum g l w r) {F : Finset (Finset V)}
    (hd : (F : Set (Finset V)).PairwiseDisjoint id) :
    5*w * (F.filter fun A => (majorities l A).Nonempty).card +
      (∑ A ∈ F, volume l (majorities l A)) ≤ 5*w +
        5*r * (∑ A ∈ F, (border (Prod.map l l ∘ g) (majorities l A)).card) +
        Fintype.card V := by
  let R := F.filter fun A => (majorities l A).Nonempty
  let q := majorities l
  have hi : Set.InjOn q ↑R := by
    intro A ha B hb he
    by_contra h
    have hs : Disjoint (q A) (q B) :=
      disjoint_majorities _ (hd (mem_filter.mp ha).1 (mem_filter.mp hb).1 h)
    obtain ⟨i,hi⟩ := (mem_filter.mp ha).2
    exact disjoint_left.mp hs hi (he ▸ hi : i ∈ q B)
  have hd' : ((R.image q : Finset (Finset I)) : Set (Finset I)).PairwiseDisjoint id := by
    intro U hu W hw hn
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hw
    exact disjoint_majorities _ (hd (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (fun h => hn (congrArg q h)))
  have h := hq (R.image q) hd' (by
    intro U hu
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp ha).2)
  rw [card_image_iff.mpr hi,sum_image hi,sum_image hi] at h
  have ht : (∑ A ∈ F, volume l (majorities l A)) = ∑ A ∈ R, volume l (q A) := by
    refine (sum_subset (filter_subset _ _) fun A ha hn => ?_).symm
    have he : q A = ∅ := not_nonempty_iff_eq_empty.mp fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    simp [q] at he
    simp [volume,q,he]
  rw [ht]
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (filter_subset _ _))) _) _)

/-- The graph inherits the boundary sum for all disjoint large shores. -/
theorem LocalCuts.transfer (hs : LocalCuts g l w r) (hq : QuotientSum g l w r)
    (hw : w < 10*r) (hg : Quartic g) (hG : Girth g 5) : ShoreSum g w r := by
  intro F hd ha
  have ht := sum_le_sum (s := F) fun A h => hs.project hw hg hG (ha A h)
  simp only [sum_add_distrib,← mul_sum] at ht
  have hc := project_family hq hd
  have hn : 5*w * (F.filter fun A => (majorities l A).Nonempty).card +
      (∑ A ∈ F, if (majorities l A).Nonempty then 0 else 5*w) = 5*w * F.card := by
    rw [card_filter,mul_sum,← sum_add_distrib]
    have he (A : Finset V) : 5*w * (if (majorities l A).Nonempty then 1 else 0) +
        (if (majorities l A).Nonempty then 0 else 5*w) = 5*w := by split <;> simp
    simp only [he,sum_const,smul_eq_mul,mul_comm F.card]
  have hv : (∑ A ∈ F, A.card) + (F.biUnion id)ᶜ.card = Fintype.card V := by
    have := card_add_card_compl (F.biUnion id)
    rw [card_biUnion hd] at this
    exact this
  simp only [mul_assoc] at hn hc ht
  omega

#print axioms LocalCuts.transfer

end
end RailBridge.FactorSwap
