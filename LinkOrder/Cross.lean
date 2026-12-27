import LinkPairs.Lift
import LinkPairs.Parallel

/-!
# The cost to join two sets

A row needs a unit only if the two sets have no common label.
This requires every edge between the sets to be paid and outside
the row. Two edges of different colors allow only one such row.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}

variable {Y : Type} [DecidableEq Y]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem image_join (f : V → Y) :
    ((A ∪ B).image f).card - 1 ≤
      ((A.image f).card - 1) + ((B.image f).card - 1) +
      if Disjoint (A.image f) (B.image f) then 1 else 0 := by
  rw [image_union]
  have h := card_union_add_card_inter (A.image f) (B.image f)
  split
  · omega
  next hd =>
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr
      (mt disjoint_iff_inter_eq_empty.mpr hd))
    omega

omit [Fintype V] in
theorem cross_change {f : V → Y} (hd : Disjoint (A.image f) (B.image f))
    {e : E} (he : e ∈ across g (A ∪ B) A) : f (g e).1 ≠ f (g e).2 := by
  obtain ⟨h₁,h₂,hn⟩ := mem_across.mp he
  intro hw
  by_cases h : (g e).1 ∈ A
  · have hu := (mem_union.mp h₂).resolve_left (fun h' => hn (iff_of_true h h'))
    exact disjoint_left.mp hd (mem_image_of_mem f h) (hw.symm ▸ mem_image_of_mem f hu)
  have hu := (mem_union.mp h₁).resolve_left h
  have hv : (g e).2 ∈ A := by tauto
  exact disjoint_left.mp hd (mem_image_of_mem f hv) (hw ▸ mem_image_of_mem f hu)

/-- Two copies of each absent row need one available edge each.
The test only counts the rows absent from the entire set. -/
def JoinCost (k : E → Fin 4) (D Z : Finset E) : Prop :=
  2 * (∑ i : Fin 3 × Bool, if Disjoint D (color (cut k i.1) i.2) then 1 else 0) ≤ (D \ Z).card

variable {D : Finset E}

theorem JoinCost.six (k : E → Fin 4) (h : 6 ≤ (D \ Z).card) : JoinCost k D Z := by
  obtain ⟨e,he⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 6) h)
  have hh : (∑ i : Fin 3 × Bool,
      if pattern i.1.succ (k e) = i.2 then 0 else 1 : ℕ) = 3 := by
    generalize k e = c
    revert c
    decide
  refine le_trans (Nat.mul_le_mul_left 2 (le_trans (sum_le_sum fun i _ => ?_) hh.le)) h
  by_cases hi : pattern i.1.succ (k e) = i.2
  · have hn : ¬ Disjoint D (color (cut k i.1) i.2) := fun hd =>
      disjoint_left.mp hd (mem_sdiff.mp he).1 (mem_filter.mpr ⟨mem_univ _,hi⟩)
    simp [hn]
  simp [hi]
  split <;> decide

theorem JoinCost.pair (ha : a ∈ D) (hb : b ∈ D)
    (hk : k a ≠ k b) (hc : 2 ≤ (D \ Z).card) : JoinCost k D Z := by
  refine le_trans (Nat.mul_le_mul_left 2 (le_trans (sum_le_sum fun i _ => ?_)
    (missed_once (k a) (k b) hk).le)) hc
  by_cases hd : Disjoint D (color (cut k i.1) i.2)
  · have hn (e) (he : e ∈ D) : pattern i.1.succ (k e) ≠ i.2 :=
      fun h => disjoint_left.mp hd he (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [hd,hn a ha,hn b hb]
  simp [hd]

omit [Fintype V] in
theorem cross_price (hc : JoinCost k (across g (A ∪ B) A) Z)
    (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i : Fin 3 × Bool, ∀ e ∈ inside g (A ∪ B), e ∈ color (cut k i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) :
    2 * (∑ i, if Disjoint (A.image (f i)) (B.image (f i)) then 1 else 0) ≤
      (across g (A ∪ B) A ∩ (P \ Z)).card := by
  let D i := Disjoint (A.image (f i)) (B.image (f i))
  have hx (i) (hi : D i) (e) (he : e ∈ across g (A ∪ B) A) :
      pattern i.1.succ (k e) ≠ i.2 ∧ e ∈ P := by
    have hn := mt (hf i e (mem_inter.mp he).1) (cross_change hi he)
    exact ⟨fun h => hn (.inl (mem_filter.mpr ⟨mem_univ _,h⟩)),by tauto⟩
  by_cases hh : ∃ i, D i
  · obtain ⟨i,hi⟩ := hh
    have hu : 2 * (∑ j, if D j then 1 else 0 : ℕ) ≤ (across g (A ∪ B) A \ Z).card := by
      refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => ?_)) hc
      by_cases hj : D j
      · have hd : Disjoint (across g (A ∪ B) A) (color (cut k j.1) j.2) :=
          disjoint_left.mpr fun e he ht => (hx j hj e he).1 (mem_filter.mp ht).2
        simp [hd,hj]
      simp [hj]
    have hv : across g (A ∪ B) A \ Z ⊆ across g (A ∪ B) A ∩ (P \ Z) := by
      intro e he
      obtain ⟨he,hz⟩ := mem_sdiff.mp he
      exact mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨(hx i hi e he).2,hz⟩⟩
    exact hu.trans (card_le_card hv)
  push_neg at hh
  simp [show ∀ i, ¬ Disjoint (A.image (f i)) (B.image (f i)) from hh]

#print axioms JoinCost.six
#print axioms JoinCost.pair
#print axioms cross_price

end
end RailBridge.SixBlock
