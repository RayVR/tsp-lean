import FactorSwaps.LargeParts
import FactorSwaps.Uncross

/-!
# The cut after the addition of exterior vertices

Each exterior vertex with three or more neighbors in the set can save
two boundary edges. Additional edges between these vertices only help.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

variable {I : Type} [Fintype I] {H : I → Finset V} {L : Finset V}

def additions (g : E → V × V) (L A : Finset V) : Finset V :=
  Lᶜ.filter fun v => 3 ≤ (portsTo g A v).card

omit [Fintype V] in
theorem border_union (g : E → V × V) (hd : Disjoint A B) :
    (border g (A ∪ B)).card + 2 * (border g A ∩ border g B).card =
      (border g A).card + (border g B).card := by
  simp only [border,inter_filter,inter_univ,filter_filter,card_filter,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h₁ : (g e).1 ∈ A → (g e).1 ∉ B := fun h => disjoint_left.mp hd h
  have h₂ : (g e).2 ∈ A → (g e).2 ∉ B := fun h => disjoint_left.mp hd h
  by_cases h : (g e).1 ∈ A <;> by_cases h' : (g e).2 ∈ A <;>
    by_cases t : (g e).1 ∈ B <;> by_cases t' : (g e).2 ∈ B <;> simp_all

omit [Fintype V] in
theorem external_ports (hl : ∀ e, (g e).1 ≠ (g e).2) (hd : Disjoint A B) :
    ∑ v ∈ B, (portsTo g A v).card = (border g A ∩ border g B).card := by
  have h : border g A ∩ inside g B = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun e he => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).2
    exact (mem_border.mp (mem_inter.mp he).1)
      (iff_of_false (disjoint_left.mp hd.symm h₁) (disjoint_left.mp hd.symm h₂))
  simpa [portsTo,h] using CycleMidpoint.shore_degrees hl (border g A) B

theorem savings (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hs : A ⊆ L) :
    (border g (A ∪ additions g L A)).card + 2 * (additions g L A).card ≤
      (border g A).card := by
  let T := additions g L A
  have hd : Disjoint A T :=
    disjoint_left.mpr fun v hv ht => mem_compl.mp (mem_filter.mp ht).1 (hs hv)
  have h₁ : ∑ _v ∈ T, 3 ≤ ∑ v ∈ T, (portsTo g A v).card :=
    sum_le_sum fun v hv => (mem_filter.mp hv).2
  rw [sum_const,smul_eq_mul,external_ports hl hd] at h₁
  have := paid_counts hg hl T
  have := border_union g hd
  change (border g (A ∪ T)).card + 2 * T.card ≤ _
  omega

theorem large_size (hc : Closed g D A) (hs : A ⊆ large g D) (hn : A.Nonempty) :
    4 ≤ A.card := by
  obtain ⟨v,hv⟩ := hn
  exact (in_large.mp (hs hv)).trans (card_le_card (hc.contains hv))

private theorem enlarged_cut (hw : Ten.CutBound g) (hc : Closed g D A)
    (hs : A ⊆ large g D) (hn : A.Nonempty) (hv : v ∈ large g D) (h : v ∉ A) :
    10 ≤ (border g (A ∪ additions g (large g D) A)).card := by
  refine Ten.ten_lower hw ((large_size hc hs hn).trans (card_le_card subset_union_left))
    ((in_large.mp hv).trans (card_le_card ?_))
  intro u hu
  apply mem_compl.mpr
  have hl := (large_closed g D).contains hv hu
  have hc' : Closed g D Aᶜ := fun e he => by simp [hc e he]
  exact fun ht => (mem_union.mp ht).elim (mem_compl.mp (hc'.contains (mem_compl.mpr h) hu))
    fun h' => mem_compl.mp (mem_filter.mp h').1 hl

/-- At most six sets contain a chosen root. The others have at least ten exits after enlargement. -/
theorem family_lower (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : Ten.CutBound g)
    (hs : ∀ i, H i ⊆ large g D) (hc : ∀ i, Closed g D (H i)) (hn : ∀ i, (H i).Nonempty)
    (hm : ∀ v ∈ large g D, multiplicity H v ≤ 6) :
    10 * Fintype.card I + 2 * (∑ i, (additions g (large g D) (H i)).card) ≤
      60 + ∑ i, (border g (H i)).card := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨v,hv⟩ := hn i
    have hv' := hs i hv
    have hterm (j : I) : 10 + 2 * (additions g (large g D) (H j)).card ≤
        10 * (if v ∈ H j then 1 else 0) + (border g (H j)).card := by
      have hs' := savings hg hl (hs j)
      split
      · omega
      next h =>
        have := enlarged_cut hw (hc j) (hs j) (hn j) hv' h
        omega
    have hsum := sum_le_sum (s := univ) fun j _ => hterm j
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,sum_add_distrib,← mul_sum,
      ← card_filter] at hsum
    have hm' := hm v hv'
    unfold multiplicity at hm'
    omega

#print axioms family_lower

end
end RailBridge.FactorSwap
