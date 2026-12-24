import CircuitFactors.Average
import CircuitFactors.Six

/-!
# A shared repair allowance across complementary factor pairs
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

open TSPRealTours FractionalCuts

/-- Each row can use a different set of repair capacities.
The sum at each edge must respect its total allowance. -/
theorem pooled_factor_tours [Nontrivial V] {n D : ℕ} (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hn : 0 < n) (hD : 0 < D)
    (X : Fin n → Finset E) (hx : ∀ i v, (X i ∩ star g v).card = 2)
    (w : Fin n → E → ℕ) (hw : ∀ e, ∑ i, w i e ≤ n * D)
    (hpack : ∀ i Y, (Y = X i ∨ Y = univ \ X i) →
      ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ Disjoint Y (border g A) ∧
        ∃ K ⊆ inside g A, ∀ v ∈ A, (K ∩ star g v).card = 2) →
      12 * D * C.parts.card ≤ 12 * D + ∑ A ∈ C.parts, ∑ e ∈ border g A, w i e) :
    ∃ l : Fin 6 × Fin n × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / (12 * (n : ℝ)) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  apply average_pair_tours o hg hn X (fun i => even_of_degree_two (g := g) (hx i))
  intro P
  have hside (i : Fin n) (Y : Finset E) (hy : Y = X i ∨ Y = univ \ X i) :
      12 * D * repairRank g Y P ≤ 2 * ∑ e ∈ P \ Y, w i e := by
    have hv : ∀ v, (Y ∩ star g v).card = 2 := by
      rcases hy with rfl|rfl
      · exact hx i
      exact rest_factor hg (hx i)
    have hp := weighted_factor_rank (q := 6 * D) (d := 0) (connected_of_four_cuts hg.cuts)
      (even_of_degree_two (g := g) hv) (fun v => card_pos.mp (by rw [hv]; decide))
      hl (w i) (fun C hC => by
        rw [← mul_assoc, show 2 * 6 = 12 by decide, add_zero]
        exact hpack i Y hy C fun A ha => ⟨(hC A ha).1,(hC A ha).2.2,Y ∩ inside g A,
          inter_subset_right,restrict_factor hl hv (hC A ha).2.2⟩) P
    rwa [← mul_assoc, show 2 * 6 = 12 by decide, add_zero] at hp
  have hrow (i : Fin n) :
      12 * D * (repairRank g (X i) P + repairRank g (univ \ X i) P) ≤
        2 * ∑ e ∈ P, w i e := by
    have hp := Nat.add_le_add (hside i _ (.inl rfl)) (hside i _ (.inr rfl))
    rw [← mul_add, ← mul_add, show P \ (univ \ X i) = P ∩ X i by ext; simp,
      ← sum_union (show Disjoint (P \ X i) (P ∩ X i) by
        exact disjoint_left.mpr fun _ hd hi => (mem_sdiff.mp hd).2 (mem_inter.mp hi).2),
      sdiff_union_inter] at hp
    exact hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * D by omega)
  calc
    _ = ∑ i, 12 * D * (repairRank g (X i) P + repairRank g (univ \ X i) P) := by
      rw [← mul_sum]; ring
    _ ≤ ∑ i, 2 * ∑ e ∈ P, w i e := sum_le_sum fun i _ => hrow i
    _ = 2 * ∑ e ∈ P, ∑ i, w i e := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _e ∈ P, n * D := Nat.mul_le_mul_left _ (sum_le_sum fun e _ => hw e)
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

#print axioms pooled_factor_tours

omit [DecidableEq V] in
private theorem share_sum {q D : ℕ} {B : V → Finset (Fin (3 * q))}
    (hb : ∀ v, 2 * q ≤ (B v).card) (d : ℕ) (w : V → ℕ) (hw : d + ∑ v, w v ≤ D) :
    (∑ i, (d + ∑ v, if i ∈ B v then 0 else 3 * w v)) ≤ 3 * q * D := by
  have hs (v : V) :
      (∑ i, if i ∈ B v then 0 else 3 * w v) ≤ 3 * q * w v := by
    rw [sum_ite,sum_const_zero,zero_add,← sdiff_eq_filter,sum_const,smul_eq_mul]
    have hc := card_sdiff_add_card_eq_card (subset_univ (B v))
    rw [card_univ,Fintype.card_fin] at hc
    have h := hb v
    calc
      _ ≤ q * (3 * w v) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_comm]
  apply le_trans _ (Nat.mul_le_mul_left (3 * q) hw)
  rw [mul_add, mul_sum]
  exact Nat.add_le_add_left (sum_le_sum fun v _ => hs v) _

/-- Give each edge a base allowance and shares at any vertices.
A share counts three times when all edges of a qualifying cut run between parts.
Only the edges between parts spend this allowance. -/
theorem six_share_tours [Nontrivial V] {D : ℕ} (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hD : 0 < D) (d : E → ℕ) (w : E → V → ℕ) (hw : ∀ e, d e + ∑ v, w e v ≤ D)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧
        ∃ K ⊆ inside g A, ∀ v ∈ A, (K ∩ star g v).card = 2) →
      ∃ W : Finset V, (∀ v ∈ W, ∃ A : Finset V, 4 ≤ A.card ∧ 4 ≤ (Aᶜ).card ∧
        (border g A).card = 6 ∧ (border g A ∩ star g v).card = 2 ∧
        border g A ⊆ C.parts.biUnion (border g)) ∧
      12 * D * C.parts.card ≤ 12 * D +
        ∑ A ∈ C.parts, ∑ e ∈ border g A, (d e + ∑ v ∈ W, 3 * w e v)) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin 6 × Fin (3 * q) × Bool → List V,
      (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / (12 * ((3 * q : ℕ) : ℝ)) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨q,hq,X,B,hx,hb,hs⟩ := six_incidence_rows hg hl h6 hn
  let p (i : Fin (3 * q)) (e : E) :=
    d e + ∑ v, if i ∈ B v then 0 else 3 * w e v
  refine ⟨q,hq,pooled_factor_tours o hg hl (by omega : 0 < 3 * q) hD X hx p
    (fun e => share_sum hb (d e) (w e) (hw e)) ?_⟩
  intro i Y hy C hc
  obtain ⟨W,hW,hwc⟩ := hpack C (fun A ha => ⟨(hc A ha).1,(hc A ha).2.2⟩)
  have hmiss (v) (hv : v ∈ W) : i ∉ B v := by
    obtain ⟨A,ha,ha',hd,hp,hsub⟩ := hW v hv
    have hdis : Disjoint Y (border g A) := by
      refine disjoint_left.mpr fun e he heb => ?_
      obtain ⟨S,hS,heS⟩ := mem_biUnion.mp (hsub heb)
      exact disjoint_left.mp (hc S hS).2.1 he heS
    exact fun hi => no_split_of_closed hy hdis hp (hs v i hi A ha ha' hd hp)
  refine hwc.trans (Nat.add_le_add_left (sum_le_sum fun A _ =>
    sum_le_sum fun e _ => Nat.add_le_add_left ?_ _) _)
  calc
    _ = ∑ v ∈ W, if i ∈ B v then 0 else 3 * w e v := by
      exact sum_congr rfl fun v hv => (if_neg (hmiss v hv)).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

#print axioms six_share_tours

omit [Fintype V] in
private theorem at_most_two {A : Finset V} {Y : Finset E} (hg : Quartic g)
    (hy : ∀ v, (Y ∩ star g v).card = 2) (hd : Disjoint Y (border g A)) (v : V) :
    (border g A ∩ star g v).card ≤ 2 := by
  have hs : border g A ∩ star g v ⊆ (univ \ Y) ∩ star g v := by
    intro e he
    obtain ⟨heA,hev⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd.symm heA⟩,hev⟩
  exact (card_le_card hs).trans_eq (rest_factor hg hy v)

/-- If a six-edge cut consists of edges between parts, it must be a matching.
This applies to unions of parts as well as to single parts. -/
theorem bipartite_six_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (h6 : SixCuts g) (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧
        ∃ K ⊆ inside g A, ∀ v ∈ A, (K ∩ star g v).card = 2) →
      (∀ A : Finset V, 4 ≤ A.card → 4 ≤ (Aᶜ).card → (border g A).card = 6 →
        border g A ⊆ C.parts.biUnion (border g) →
        ∀ v, (border g A ∩ star g v).card ≤ 1) →
      12 * C.parts.card ≤ 12 + ∑ A ∈ C.parts, (border g A).card) :
    ∃ l : Fin 6 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨X,hx,hy,hs⟩ := bipartite_six hg h6 b hb
  apply factor_partition_tours o hg (fun e h => hb e (congrArg b h)) hx hy
  intro Y hY C hc
  apply hpack C
  · intro A ha
    obtain ⟨hj,_,K,hh,hv,_⟩ := hc A ha
    exact ⟨hj,K,hh,hv⟩
  intro A ha ha' hd hsub v
  have hdis : Disjoint Y (border g A) := by
    refine disjoint_left.mpr fun e he heb => ?_
    obtain ⟨S,hS,heS⟩ := mem_biUnion.mp (hsub heb)
    exact disjoint_left.mp (hc S hS).2.1 he heS
  have hle : ∀ w, (Y ∩ star g w).card = 2 := by
    rcases hY with rfl|rfl
    · exact hx
    exact hy
  have := at_most_two hg hle hdis v
  by_contra! h
  have hp : (border g A ∩ star g v).card = 2 := by omega
  exact no_split_of_closed hY hdis hp (hs A ha ha' hd v hp)

#print axioms bipartite_six_tours

end
end RailBridge.Paired
