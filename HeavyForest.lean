import HeavyCycle
import HeavyStar

/-!
# Edges of weight two thirds

On five or more cities, the graph is a forest of paths or a Hamiltonian cycle.
A proper subset cannot give each of its cities two heavy neighbors in the subset.
-/

namespace FractionalCuts
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [DecidableEq V] in
/-- An internal edge of a heavy path has positive mass in only two triples. -/
theorem TripleWeights.heavy_edge_support (hu : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    {v a b c : V} (ha : used U v a = 2/3) (hb : used U v b = 2/3)
    (hc : used U a c = 2/3) (hab : a ≠ b) (hvc : v ≠ c) :
    b ≠ c ∧ ∀ j, j ≠ b → j ≠ c → U v a j = 0 := by
  have hbc : b ≠ c := by
    rintro rfl
    linarith [hu.heavy_skip hn ha hb hab]
  have hav := (hu.symmetric _ _).trans ha
  have hu1 := (hu.heavy_pair (by omega) ha hb hab).1
  have hu2 := (hu.heavy_pair (by omega) hav hc hvc).1
  rw [hu.centers] at hu2
  have hsum := sum_add_sum_compl ({b,c} : Finset V) (U v a)
  rw [sum_pair hbc,hu1,hu2,show ∑ i, U v a i = 2/3 from ha] at hsum
  refine ⟨hbc,fun j hj hk => ?_⟩
  apply (sum_eq_zero_iff_of_nonneg (s := ({b,c} : Finset V)ᶜ)
    (fun i _ => hu.nonneg v a i)).mp (by linarith) j
  simp [hj,hk]

/-- Each nonempty proper subset has a city with at most one heavy neighbor in the subset. -/
theorem TripleWeights.heavy_endpoint (hu : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (hs : S.Nonempty) (hp : S ≠ univ) :
    ∃ i ∈ S, (S.filter fun j => used U i j = 2/3).card ≤ 1 := by
  by_contra! he
  have hex (i) (hi : i ∈ S) (j : V) :
      ∃ b ∈ S, j ≠ b ∧ used U i b = 2/3 := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (he i hi)
    by_cases h : j = a
    · exact ⟨b,(mem_filter.mp hb).1,h.symm ▸ hab,(mem_filter.mp hb).2⟩
    · exact ⟨a,(mem_filter.mp ha).1,h,(mem_filter.mp ha).2⟩
  have hout (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) : used U i j = 0 := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (he i hi)
    obtain ⟨has,hea⟩ := mem_filter.mp ha
    obtain ⟨hbs,heb⟩ := mem_filter.mp hb
    have hj' (x) (hx : x ∈ S) : j ≠ x := by
      rintro rfl
      exact mem_compl.mp hj hx
    apply sum_eq_zero
    intro l _
    by_cases hla : l = a
    · subst l
      obtain ⟨c,hcs,hic,hec⟩ := hex a has i
      rw [hu.arms]
      exact (hu.heavy_edge_support hn hea heb hec hab hic).2 j (hj' _ hbs) (hj' _ hcs)
    by_cases hlb : l = b
    · subst l
      obtain ⟨c,hcs,hic,hec⟩ := hex b hbs i
      rw [hu.arms]
      exact (hu.heavy_edge_support hn heb hea hec hab.symm hic).2 j (hj' _ has) (hj' _ hcs)
    exact (hu.heavy_pair (by omega) hea heb hab).2 j (hj' _ has) (hj' _ hbs) l hla hlb
  have hz : cutWeight (used U) S = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => hout i hi j hj
  linarith [hu.feasible.subtour S hs hp]

theorem TripleWeights.heavy_degree (hu : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    (v : V) : (heavyGraph U).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card ?_).trans (hu.heavy_degree_le_two hn v)
  intro a h
  exact mem_filter.mpr ⟨mem_univ _,((mem_neighborFinset _ _ _).mp h).2.1⟩

/-- Each nonempty proper set contains more cities than heavy edges. -/
theorem TripleWeights.heavy_sparse (hu : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (hs : S.Nonempty) (hp : S ≠ univ) :
    #((heavyGraph U).edgeFinset ∩ S.sym2) ≤ S.card - 1 := by
  let s : Set V := S
  let H := (heavyGraph U).induce s
  have hd (v : s) :
      H.degree v ≤ (S.filter fun i => used U v i = 2/3).card := by
    rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype s)]
    apply card_le_card
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
    have he : (heavyGraph U).Adj v w := (H.mem_neighborFinset _ _).mp hw
    exact mem_filter.mpr ⟨w.property,he.2.1⟩
  have hall (v : s) : H.degree v ≤ 2 :=
    (hd v).trans ((card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (hu.heavy_degree_le_two hn v))
  obtain ⟨i,hi,hsmall⟩ := hu.heavy_endpoint hn S hs hp
  let w : s := ⟨i,hi⟩
  have hstrict : ∑ v : s, H.degree v < ∑ _v : s, 2 :=
    sum_lt_sum (fun v _ => hall v) ⟨w,mem_univ w,lt_of_le_of_lt ((hd w).trans hsmall) (by decide)⟩
  have hc : Fintype.card s = S.card := by simp [s]
  rw [H.sum_degrees_eq_twice_card_edges,sum_const,card_univ,hc,nsmul_eq_mul] at hstrict
  have hmap := congrArg card ((heavyGraph U).map_edgeFinset_induce (s := s))
  rw [card_map] at hmap
  have he : #H.edgeFinset = #((heavyGraph U).edgeFinset ∩ S.sym2) := by
    refine Eq.trans ?_ (hmap.trans ?_)
    · apply congrArg Finset.card
      ext e
      simp [H]
    · congr 3
      ext
      simp [s]
  have hl : #H.edgeFinset < S.card :=
    Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_comm] using hstrict : 2 * _ < 2 * _)
  exact he.symm.trans_le (Nat.le_sub_one_of_lt hl)

#print axioms TripleWeights.heavy_edge_support
#print axioms TripleWeights.heavy_endpoint
#print axioms TripleWeights.heavy_sparse
end
end FractionalCuts
