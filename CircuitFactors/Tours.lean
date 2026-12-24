import CircuitFactors.Switches
import GirthPrice.Bound
import CycleTours

/-!
# Twelve tours from partitions that avoid prescribed circuits
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset E)}

open TSPRealTours FractionalCuts

omit [Fintype V] in
/-- A factor gives a cycle cover on every closed shore. -/
theorem restrict_factor {Y : Finset E} {A : Finset V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hy : ∀ v, (Y ∩ star g v).card = 2)
    (hd : Disjoint Y (border g A)) (v : V) (hv : v ∈ A) :
    (Y ∩ inside g A ∩ star g v).card = 2 := by
  have h : Y ∩ inside g A ∩ star g v = Y ∩ star g v := by
    apply Subset.antisymm (inter_subset_inter inter_subset_left (Subset.refl _))
    intro e he
    obtain ⟨hey,hes⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨mem_inter.mpr ⟨hey,?_⟩,hes⟩
    have hn := disjoint_left.mp hd hey
    rw [mem_border,not_not] at hn
    rw [mem_inside]
    rcases (star_iff hl).mp hes with heq|heq <;> rw [heq] at hn ⊢ <;> tauto
  rw [h,hy]

/-- A part closed under one factor contains a spanning cycle cover from that factor. -/
theorem factor_partition_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) {X : Finset E}
    (hv : ∀ v, (X ∩ star g v).card = 2)
    (hw : ∀ v, ((univ \ X) ∩ star g v).card = 2)
    (hpack : ∀ Y, (Y = X ∨ Y = univ \ X) → ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ Disjoint Y (border g A) ∧
        ∃ D ⊆ inside g A, (∀ v ∈ A, (D ∩ star g v).card = 2) ∧ D ⊆ Y) →
      12 * C.parts.card ≤ 12 + ∑ A ∈ C.parts, (border g A).card) :
    ∃ l : Fin 6 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  have he := even_of_degree_two (g := g) hv
  have hf := even_of_degree_two (g := g) hw
  have test (Y) (hy : Y = X ∨ Y = univ \ X) (C : Finpartition (univ : Finset V))
      (ha : ∀ A ∈ C.parts, Joins g univ A ∧ A.card ≤ (inside g A).card ∧
        Disjoint Y (border g A)) :
      2 * 6 * C.parts.card ≤ 2 * 6 + 0 + ∑ A ∈ C.parts, (border g A).card := by
    apply hpack Y hy C
    intro A hA
    have hdeg : ∀ v, (Y ∩ star g v).card = 2 := by
      rcases hy with rfl|rfl
      · exact hv
      · exact hw
    exact ⟨(ha A hA).1,(ha A hA).2.2,Y ∩ inside g A,inter_subset_right,
      restrict_factor hl hdeg (ha A hA).2.2,inter_subset_left⟩
  obtain ⟨l,ht,hcost⟩ := fixed_deficit_tours (q := 6) (d := 0) o hg hl he hf
    (fun v => card_pos.mp (by rw [hv]; decide))
    (fun v => card_pos.mp (by rw [hw]; decide)) test (connected_of_four_cuts hg.cuts)
  refine ⟨l,ht,fun c cs cz cn ct => ?_⟩
  let w := fun e => c (g e).1 (g e).2
  have hp (e) (_ : e ∈ (univ : Finset E)) : 0 ≤ w e := cn _ _
  have h := hcost c cs cz cn ct (∑ e, w e) (sum_nonneg hp)
    (fun e he => single_le_sum hp he)
  norm_num at h
  linarith

#print axioms factor_partition_tours

omit [Fintype V] in
/-- The complementary factor has the other two edges at each vertex. -/
theorem rest_factor (hg : Quartic g) {X : Finset E}
    (hv : ∀ v, (X ∩ star g v).card = 2) (v : V) :
    ((univ \ X) ∩ star g v).card = 2 := by
  rw [show (univ \ X) ∩ star g v = star g v \ X by ext; simp [and_comm]]
  have := card_sdiff_add_card_inter (star g v) X
  rw [inter_comm,hg.degree,hv] at this
  omega

/-- Each color omits an edge of every prescribed circuit. -/
theorem split_factors (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ A ∈ P, Circuit g A) (hd : (P : Set (Finset E)).PairwiseDisjoint id) :
    ∃ X : Finset E, EvenState g X ∧ EvenState g (univ \ X) ∧
      (∀ v, (X ∩ star g v).card = 2) ∧ (∀ v, ((univ \ X) ∩ star g v).card = 2) ∧
      ∀ A ∈ P, ¬ A ⊆ X ∧ ¬ A ⊆ univ \ X := by
  obtain ⟨q,hq,R,he,hv,hs,_⟩ := split_circuit_rows hg hl h6 hn hc hd
  let i : Fin (3 * q) := ⟨0,by omega⟩
  let X := R i
  refine ⟨X,he i,rest_even (quartic_even hg) (he i) (subset_univ _),hv i,?_,?_⟩
  · exact rest_factor hg (hv i)
  intro A hA
  obtain ⟨v,hvA,hm⟩ := hs i A hA
  change (X ∩ (A ∩ star g v)).card = 1 at hm
  constructor
  · intro h
    rw [inter_eq_right.mpr (inter_subset_left.trans h),(hc _ hA).degree hl hvA] at hm
    contradiction
  · intro h
    obtain ⟨e,he₀⟩ := card_pos.mp (show 0 < (X ∩ (A ∩ star g v)).card by omega)
    obtain ⟨he,he'⟩ := mem_inter.mp he₀
    exact (mem_sdiff.mp (h (mem_inter.mp he').1)).2 he

#print axioms split_factors

/-- A part needs a spanning 2-factor that contains none of the selected circuits.
Only partitions of this kind need the boundary sum. -/
theorem circuit_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ A ∈ P, Circuit g A) (hd : (P : Set (Finset E)).PairwiseDisjoint id)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ ∃ D ⊆ inside g A,
        (∀ v ∈ A, (D ∩ star g v).card = 2) ∧ ∀ K ∈ P, ¬ K ⊆ D) →
      12 * C.parts.card ≤ 12 + ∑ A ∈ C.parts, (border g A).card) :
    ∃ l : Fin 6 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨X,_,_,hv,hw,havoid⟩ := split_factors hg hl h6 hn hc hd
  apply factor_partition_tours o hg hl hv hw
  intro Y hy C ha
  apply hpack C
  intro A hA
  obtain ⟨hj,_,D,hd,hdeg,hs⟩ := ha A hA
  refine ⟨hj,D,hd,hdeg,?_⟩
  intro K hK hsub
  rcases hy with rfl|rfl
  · exact (havoid K hK).1 (hsub.trans hs)
  exact (havoid K hK).2 (hsub.trans hs)

#print axioms circuit_tours

end
end RailBridge.Paired
