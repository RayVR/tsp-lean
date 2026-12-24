import CircuitFactors.Tours
import CircuitFactors.TwoPorts
import BipartiteMarks

/-!
# Two colors on each selected boundary
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset V)}

private theorem bipartite_halves (hg : Quartic g) (b : V → Bool)
    (hb : ∀ e, b (g e).1 ≠ b (g e).2) (M : V → Finset E)
    (hm : ∀ v, M v ⊆ star g v ∧ Even (M v).card) :
    ∃ X : Finset E, (∀ v, (X ∩ star g v).card = 2) ∧
      ∀ v, 2 * (X ∩ M v).card = (M v).card := by
  have h (v : V) : ∃ a b, (a ∈ star g v ∧ b ∈ star g v ∧ a ≠ b) ∧
      ((M v).card = 2 → M v = {a,b}) := by
    by_cases he : (M v).card = 2
    · obtain ⟨a,b,hne,hab⟩ := card_eq_two.mp he
      have hs := (hm v).1
      rw [hab,insert_subset_iff,singleton_subset_iff] at hs
      exact ⟨a,b,⟨hs.1,hs.2,hne⟩,fun _ => hab⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (star g v).card by rw [hg.degree]; decide)
    exact ⟨a,b,⟨ha,hb,hab⟩,fun q => (he q).elim⟩
  choose A B ha hb' using h
  obtain ⟨y,_,hy,hd⟩ := bipartite_marks hg b hb A B ha
  let X := univ.filter fun e => y e = 0
  have hv (v : V) : (X ∩ star g v).card = 2 := by
    rw [inter_comm,show star g v ∩ X = (star g v).filter fun e => y e = 0 by ext; simp [X]]
    exact hd v 0
  refine ⟨X,hv,fun v => ?_⟩
  have hs := card_le_card (hm v).1
  rw [hg.degree] at hs
  obtain ⟨k,hk⟩ := (hm v).2
  rcases (show (M v).card = 0 ∨ (M v).card = 2 ∨ (M v).card = 4 by omega) with hz|hp|hf
  · simp [card_eq_zero.mp hz]
  · rw [hp,hb' v hp,inter_comm]
    have ht := hy v
    rw [show ({A v,B v} : Finset E) ∩ X = ({A v,B v} : Finset E).filter
      (fun e => y e = 0) by ext; simp [X],filter_insert,filter_singleton]
    generalize y (A v) = a, y (B v) = d at ht ⊢
    fin_cases a <;> fin_cases d <;> simp at ht ⊢
  · have hm' := eq_of_subset_of_card_le (hm v).1 (by rw [hf,hg.degree])
    rw [hm',hv,hg.degree]

omit [Fintype V] in
private theorem one_red_port (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} {D X : Finset E} (hD : (D ∩ border g A).card = 2)
    (hi : Even (D ∩ inside g A).card)
    (hhalf : ∀ v ∈ A, 2 * (X ∩ (D ∩ star g v)).card = (D ∩ star g v).card) :
    (X ∩ (D ∩ border g A)).card = 1 := by
  have h := sum_congr (s₁ := A) rfl hhalf
  rw [← mul_sum, shore_degrees hl D A] at h
  simp_rw [← inter_assoc] at h ⊢
  rw [shore_degrees hl, hD] at h
  have hle := card_le_card (show (X ∩ D) ∩ border g A ⊆ D ∩ border g A from
    inter_subset_inter inter_subset_right (Subset.refl _))
  obtain ⟨k,hk⟩ := hi
  omega

omit [Fintype V] in
private theorem local_halves {D : Finset V → Finset E} (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (he : ∀ A ∈ P, ∀ v ∈ A, Even (D A ∩ star g v).card)
    (N : V → Finset E) (hn : ∀ v, N v ⊆ star g v ∧ Even (N v).card) :
    ∃ M : V → Finset E, (∀ v, M v ⊆ star g v ∧ Even (M v).card) ∧
      (∀ A ∈ P, ∀ v ∈ A, M v = D A ∩ star g v) ∧
      ∀ v, (∀ A ∈ P, v ∉ A) → M v = N v := by
  have h (v : V) : ∃ L : Finset E, (L ⊆ star g v ∧ Even L.card) ∧
      (∀ A ∈ P, v ∈ A → L = D A ∩ star g v) ∧
      ((∀ A ∈ P, v ∉ A) → L = N v) := by
    by_cases hv : ∃ A ∈ P, v ∈ A
    · obtain ⟨A,hA,hv⟩ := hv
      refine ⟨D A ∩ star g v,⟨inter_subset_right,he A hA v hv⟩,?_,
        fun h => (h A hA hv).elim⟩
      intro B hB hvB
      have hh : A = B := by
        by_contra hh
        exact disjoint_left.mp (hd hA hB hh) hv hvB
      rw [hh]
    exact ⟨N v,hn v,fun A hA hvA => (hv ⟨A,hA,hvA⟩).elim,fun _ => rfl⟩
  choose M hm hl hf using h
  exact ⟨M,hm,fun A hA v hv => hl v A hA hv,hf⟩

/-- On each disjoint connected region, specify three or more boundary edges.
Both factors meet each specification. The remaining vertices can carry a local split. -/
theorem split_regions (hg : Quartic g) (b : V → Bool)
    (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hj : ∀ A ∈ P, Joins g univ A)
    (B : Finset V → Finset E) (hB : ∀ A ∈ P, B A ⊆ border g A ∧ 3 ≤ (B A).card)
    (N : V → Finset E) (hn : ∀ v, N v ⊆ star g v ∧ Even (N v).card) :
    ∃ X : Finset E, (∀ v, (X ∩ star g v).card = 2) ∧
      (∀ v, ((univ \ X) ∩ star g v).card = 2) ∧
      (∀ A ∈ P, (X ∩ B A).Nonempty ∧ ((univ \ X) ∩ B A).Nonempty) ∧
      ∀ v, (∀ A ∈ P, v ∉ A) → 2 * (X ∩ N v).card = (N v).card := by
  have hl (e : E) : (g e).1 ≠ (g e).2 := fun h => hb e (congrArg b h)
  choose! D hs hp hi he using fun A hA =>
    two_ports b hb (hj A hA) (hB A hA).1 (hB A hA).2
  obtain ⟨M,hm,hM,hout⟩ := local_halves hd he N hn
  obtain ⟨X,hv,hhalf⟩ := bipartite_halves hg b hb M hm
  refine ⟨X,hv,?_,?_,fun v h => by rw [← hout v h,hhalf]⟩
  · intro v
    rw [show (univ \ X) ∩ star g v = star g v \ X by ext; simp [and_comm]]
    have := card_sdiff_add_card_inter (star g v) X
    rw [inter_comm,hg.degree,hv] at this
    omega
  intro A hA
  let L := D A ∩ border g A
  have hr : (X ∩ L).card = 1 := one_red_port hl (hp A hA) (hi A hA)
    (fun v h => by rw [← hM A hA v h,hhalf])
  have hb' : ((univ \ X) ∩ L).card = 1 := by
    rw [show (univ \ X) ∩ L = L \ X by ext; simp [and_comm]]
    have h := card_sdiff_add_card_inter L X
    rw [inter_comm,hr,show L.card = 2 from hp A hA] at h
    omega
  exact ⟨(card_pos.mp (by rw [hr]; decide)).mono
      (inter_subset_inter (Subset.refl _) (hs A hA)),
    (card_pos.mp (by rw [hb']; decide)).mono
      (inter_subset_inter (Subset.refl _) (hs A hA))⟩

#print axioms split_regions

open TSPRealTours FractionalCuts

/-- One triple of ports can exclude many parts in different partitions.
Every part left in the test must still support a 2-factor. -/
theorem region_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hj : ∀ A ∈ P, Joins g univ A)
    (B : Finset V → Finset E) (hB : ∀ A ∈ P, B A ⊆ border g A ∧ 3 ≤ (B A).card)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧ (∀ R ∈ P, ¬ B R ⊆ border g A) ∧
        ∃ D ⊆ inside g A, ∀ v ∈ A, (D ∩ star g v).card = 2) →
      12 * C.parts.card ≤ 12 + ∑ A ∈ C.parts, (border g A).card) :
    ∃ l : Fin 6 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨X,hv,hw,hs,_⟩ := split_regions hg b hb hd hj B hB (fun _ => ∅)
    (fun _ => by simp)
  apply factor_partition_tours o hg (fun e h => hb e (congrArg b h)) hv hw
  intro Y hy C ha
  apply hpack C
  intro A hA
  obtain ⟨hc,hdis,D,hd,hdeg,_⟩ := ha A hA
  refine ⟨hc,?_,D,hd,hdeg⟩
  intro R hR hsub
  have hn : (Y ∩ B R).Nonempty := by
    rcases hy with rfl|rfl
    · exact (hs R hR).1
    exact (hs R hR).2
  obtain ⟨e,he⟩ := hn
  exact disjoint_left.mp hdis (mem_inter.mp he).1 (hsub (mem_inter.mp he).2)

#print axioms region_tours

end
end RailBridge.Paired
