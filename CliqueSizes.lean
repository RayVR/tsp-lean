import CliqueTrees

/-!
# Size limits for clique trees

The sum of tooth degrees is equal to the sum of handle degrees.
The number of teeth is a minimum of `2 * F.card + 1`.
Each tooth contains a minimum of two vertices.
Its complement also contains a minimum of two vertices.
The vertex set contains a minimum of four vertices.
-/

namespace FractionalCuts.CliqueTree
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {F G : Finset (Finset V)}

omit [Fintype V] in
/-- The sum of tooth degrees is equal to the sum of handle degrees. -/
theorem incidence_count (F G : Finset (Finset V)) :
    (∑ A ∈ G, (hits F A).card) = ∑ H ∈ F, (hits G H).card := by
  calc
    ∑ A ∈ G, (hits F A).card
        = ∑ A ∈ G, ∑ H ∈ F, if (A ∩ H).Nonempty then 1 else 0 := by
          refine sum_congr rfl fun A _ => ?_
          rw [hits, card_filter]
    _ = ∑ H ∈ F, ∑ A ∈ G, if (A ∩ H).Nonempty then 1 else 0 := sum_comm
    _ = ∑ H ∈ F, ∑ A ∈ G, if (H ∩ A).Nonempty then 1 else 0 := by
          refine sum_congr rfl fun H _ => sum_congr rfl fun A _ => ?_
          rw [inter_comm]
    _ = ∑ H ∈ F, (hits G H).card := by
          refine sum_congr rfl fun H _ => ?_
          rw [hits, card_filter]

/-- The number of teeth is a minimum of `2 * F.card + 1`. -/
theorem teeth_lower (h : CliqueTree F G) : 2 * F.card + 1 ≤ G.card := by
  have hsum : 3 * F.card ≤ ∑ H ∈ F, (hits G H).card := by
    calc
      3 * F.card = ∑ _H ∈ F, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ F, (hits G H).card := sum_le_sum fun H hH => (h.degree H hH).1
  have hsize := h.size
  omega

/-- Each tooth and its complement contain a minimum of two vertices. -/
theorem tooth_sizes (h : CliqueTree F G) (A : Finset V) (ha : A ∈ G) :
    2 ≤ A.card ∧ 2 ≤ Aᶜ.card := by
  have htooth : ∀ B ∈ G, 2 ≤ B.card := by
    intro B hB
    obtain ⟨H, hH⟩ := h.meeting B hB
    rw [hits, mem_filter] at hH
    obtain ⟨u, hu⟩ := hH.2
    rw [mem_inter] at hu
    obtain ⟨v, hv⟩ := h.outer B hB
    rw [mem_inter, mem_compl] at hv
    have huv : u ≠ v := by
      intro heq
      apply hv.2
      rw [← heq, covered, mem_biUnion]
      exact ⟨H, hH.1, hu.2⟩
    have hpair : ({u, v} : Finset V) ⊆ B := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu.1
      · exact hv.1
    calc
      2 = ({u, v} : Finset V).card := (card_pair huv).symm
      _ ≤ B.card := card_le_card hpair
  refine ⟨htooth A ha, ?_⟩
  have hFpos : 1 ≤ F.card := card_pos.mpr h.handles
  have hGgt : 1 < G.card := by
    have hG := teeth_lower h
    omega
  obtain ⟨B, hB, hBA⟩ := exists_ne_of_one_lt_card hGgt A
  have hdisj : Disjoint B A := h.disjointT B hB A ha hBA
  have hsub : B ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr (disjoint_left.mp hdisj hx)
  exact le_trans (htooth B hB) (card_le_card hsub)

/-- The vertex set contains a minimum of four vertices. -/
theorem order_lower (h : CliqueTree F G) : 4 ≤ Fintype.card V := by
  have hFpos : 1 ≤ F.card := card_pos.mpr h.handles
  have hGpos : 0 < G.card := by
    have hG := teeth_lower h
    omega
  obtain ⟨A, ha⟩ := card_pos.mp hGpos
  obtain ⟨hA, hAc⟩ := tooth_sizes h A ha
  have htotal : A.card + Aᶜ.card = Fintype.card V := card_add_card_compl A
  omega

#print axioms incidence_count
#print axioms teeth_lower
#print axioms tooth_sizes
#print axioms order_lower

end FractionalCuts.CliqueTree
