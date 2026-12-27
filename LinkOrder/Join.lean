import LinkOrder.Cross
import LinkPairs.Walks

/-!
# A repair budget that survives repeated binary joins
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}

omit [Fintype V] [DecidableEq E] in
theorem inside_mono (h : A ⊆ B) : inside g A ⊆ inside g B :=
  fun _ he => mem_inside.mpr ⟨h (mem_inside.mp he).1,h (mem_inside.mp he).2⟩

omit [Fintype V] in
private theorem paid_union (h : Disjoint A B) (D : Finset E) :
    (inside g A ∩ D).card + (inside g B ∩ D).card + (across g (A ∪ B) A ∩ D).card ≤
      (inside g (A ∪ B) ∩ D).card := by
  have hd : Disjoint (inside g A ∩ D) (inside g B ∩ D) := disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp h (mem_inside.mp (mem_inter.mp ha).1).1
      (mem_inside.mp (mem_inter.mp hb).1).1
  rw [← card_union_of_disjoint hd,← card_union_of_disjoint]
  · apply card_le_card
    intro e he
    rcases mem_union.mp he with he|he
    · rcases mem_union.mp he with ha|hb
      · obtain ⟨hx,hu⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨inside_mono subset_union_left hx,hu⟩
      obtain ⟨hx,hu⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨inside_mono subset_union_right hx,hu⟩
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp he).1).1,(mem_inter.mp he).2⟩
  apply disjoint_left.mpr
  intro e he hm
  apply (mem_across.mp (mem_inter.mp hm).1).2.2
  rcases mem_union.mp he with he|he
  · exact iff_of_true (mem_inside.mp (mem_inter.mp he).1).1
      (mem_inside.mp (mem_inter.mp he).1).2
  obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).1
  exact iff_of_false (fun h' => disjoint_left.mp h h' h₁) (fun h' => disjoint_left.mp h h' h₂)

omit [Fintype V] in
theorem LabelBudget.single (g : E → V × V) (v : V) (k : E → Fin 4) (Z : Finset E) :
    LabelBudget g {v} k Z := by
  intro Y _ P f _
  simp

omit [Fintype V] in
/-- The color witnesses can be protected. The two available edges
can be different from the two witnesses. -/
theorem LabelBudget.join (h₁ : LabelBudget g A k Z) (h₂ : LabelBudget g B k Z)
    (hd : Disjoint A B) (hc : JoinCost k (across g (A ∪ B) A) Z) :
    LabelBudget g (A ∪ B) k Z := by
  intro Y _ P f hf
  have hu := h₁ Y P f fun i e h => hf i e (inside_mono subset_union_left h)
  have hv := h₂ Y P f fun i e h => hf i e (inside_mono subset_union_right h)
  have hw := cross_price hc f hf
  refine (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ => image_join (A := A) (B := B) (f i))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
  exact (Nat.add_le_add (Nat.add_le_add hu hv) hw).trans (paid_union hd _)

omit [Fintype V] in
/-- Once both sides have internal budgets, the exact price of the
join is two units for each row that misses all its edges. -/
theorem LabelBudget.join_iff (h₁ : LabelBudget g A k Z) (h₂ : LabelBudget g B k Z)
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    LabelBudget g (A ∪ B) k Z ↔ JoinCost k (across g (A ∪ B) A) Z := by
  refine ⟨fun h => ?_,h₁.join h₂ hd⟩
  let D := across g (A ∪ B) A
  let X (i : Fin 3 × Bool) := color (cut k i.1) i.2
  let f (i : Fin 3 × Bool) (v : V) := decide (Disjoint D (X i) ∧ v ∈ A)
  have hu := h Bool D f (by
    intro i e he hx
    by_cases hw : Disjoint D (X i)
    · have hm : e ∉ D := fun hd => disjoint_left.mp hw hd (hx.resolve_right (not_not.mpr hd))
      have hs : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
        of_not_not fun h' => hm (mem_inter.mpr ⟨he,mem_border.mpr h'⟩)
      simp only [f,hs]
    simp [f,hw])
  refine le_trans ?_ (hu.trans (card_le_card inter_subset_right))
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hn : y ∉ A := fun h' => disjoint_left.mp hd h' hy
  refine Nat.mul_le_mul_left 2 (sum_le_sum fun i _ => ?_)
  split
  next hi =>
    have hm : 1 < ((A ∪ B).image (f i)).card := one_lt_card.mpr
      ⟨_,mem_image_of_mem _ (mem_union_left B hx),_,mem_image_of_mem _ (mem_union_right A hy),
        by simp [f,hx,hn,show Disjoint D (X i) from hi]⟩
    omega
  exact Nat.zero_le _

theorem LabelBudget.walks [Nonempty V] (h : LabelBudget g univ k Z)
    (hg : Quartic g) (hk : Proper g k) : TwelveTurns g Z :=
  twelve_turns hg hk (h.rank (connected_of_four_cuts hg.cuts))

#print axioms LabelBudget.join
#print axioms LabelBudget.join_iff
#print axioms LabelBudget.walks

end
end RailBridge.SixBlock
