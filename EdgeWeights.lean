import EdgePorts
import WeightedPorts

namespace TourDecomposition.EdgePorts

open Finset TreeBalance
open TourDecomposition

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V

def edgePortCodes (D : Finset V) (s : ℕ) :
    Finset ((Finset V × Finset V) × (Finset V × Finset V)) :=
  (D.powerset ×ˢ D.powerset) ×ˢ (smallSets s ×ˢ smallSets s)

def edgePortCodeWeight
    (z : (Finset V × Finset V) × (Finset V × Finset V)) : ℕ :=
  2 ^ (symmDiff z.1.1 z.1.2).card * 2 ^ z.2.1.card * 2 ^ z.2.2.card

theorem portCode_mem_edgePortCodes (D : Finset V) (s : ℕ) {p : PortPair}
    (hp : p ∈ pools (fun _ => D) s C) :
    TourDecomposition.portCode D p ∈ edgePortCodes D s := by
  rw [pools,mem_product,mem_portSets,mem_portSets] at hp
  rw [TourDecomposition.portCode,edgePortCodes,mem_product,mem_product,mem_product]
  exact ⟨⟨mem_powerset.mpr inter_subset_right,
    mem_powerset.mpr inter_subset_right⟩,
    ⟨(mem_smallSets _ _).mpr hp.1,(mem_smallSets _ _).mpr hp.2⟩⟩

omit [Fintype V] in
theorem port_weight_le_edge_code (D : Finset V) (p : PortPair) :
    2 ^ (symmDiff p.1 p.2).card ≤
      edgePortCodeWeight (TourDecomposition.portCode D p) := by
  have hsub : symmDiff p.1 p.2 ⊆
      symmDiff (p.1 ∩ D) (p.2 ∩ D) ∪ ((p.1 \ D) ∪ (p.2 \ D)) := by
    intro x hx
    simp only [mem_symmDiff] at hx
    simp only [mem_union,mem_symmDiff,mem_inter,mem_sdiff]
    rcases hx with hx | hx
    · by_cases hD : x ∈ D
      · exact Or.inl (Or.inl ⟨⟨hx.1,hD⟩,fun h => hx.2 h.1⟩)
      · exact Or.inr (Or.inl ⟨hx.1,hD⟩)
    · by_cases hD : x ∈ D
      · exact Or.inl (Or.inr ⟨⟨hx.1,hD⟩,fun h => hx.2 h.1⟩)
      · exact Or.inr (Or.inr ⟨hx.1,hD⟩)
  have hcard : (symmDiff p.1 p.2).card ≤
      (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card +
        (p.1 \ D).card + (p.2 \ D).card := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    calc
      (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card +
          ((p.1 \ D) ∪ (p.2 \ D)).card ≤
          (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card +
            ((p.1 \ D).card + (p.2 \ D).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
      _ = (symmDiff (p.1 ∩ D) (p.2 ∩ D)).card +
          (p.1 \ D).card + (p.2 \ D).card := by omega
  unfold edgePortCodeWeight TourDecomposition.portCode
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) hcard

theorem weighted_smallSets_le (s : ℕ) :
    (∑ a ∈ smallSets (V := V) s, 2 ^ a.card) ≤
      (2 * (Fintype.card V + 1)) ^ s := by
  calc
    (∑ a ∈ smallSets (V := V) s, 2 ^ a.card) ≤
        (smallSets (V := V) s).card * 2 ^ s := by
      exact sum_le_card_nsmul _ _ _ fun a ha =>
        Nat.pow_le_pow_right (by omega) ((mem_smallSets s a).mp ha)
    _ ≤ (Fintype.card V + 1) ^ s * 2 ^ s :=
      Nat.mul_le_mul_right _ (smallSets_card_le s)
    _ = (2 * (Fintype.card V + 1)) ^ s := by
      rw [mul_pow]
      ring

theorem sum_edgePortCodeWeight (D : Finset V) (s : ℕ) :
    ∑ z ∈ edgePortCodes D s, edgePortCodeWeight z =
      dirtyPairWeight D * (∑ a ∈ smallSets (V := V) s, 2 ^ a.card) ^ 2 := by
  rw [edgePortCodes, sum_product, sum_product]
  simp_rw [sum_product]
  unfold edgePortCodeWeight dirtyPairWeight
  let W := ∑ a ∈ smallSets (V := V) s, 2 ^ a.card
  have hinner (c : ℕ) :
      (∑ a ∈ smallSets (V := V) s, ∑ b ∈ smallSets (V := V) s,
        c * 2 ^ a.card * 2 ^ b.card) = c * W ^ 2 := by
    calc
      (∑ a ∈ smallSets (V := V) s, ∑ b ∈ smallSets (V := V) s,
          c * 2 ^ a.card * 2 ^ b.card) =
          ∑ a ∈ smallSets (V := V) s, (c * 2 ^ a.card) * W := by
        apply sum_congr rfl
        intro a _
        dsimp only [W]
        rw [Finset.mul_sum]
      _ = (∑ a ∈ smallSets (V := V) s, c * 2 ^ a.card) * W := by
        rw [Finset.sum_mul]
      _ = (c * W) * W := by
        apply congrArg (fun n => n * W)
        dsimp only [W]
        rw [Finset.mul_sum]
      _ = c * W ^ 2 := by rw [pow_two, mul_assoc]
  simp_rw [hinner]
  simp only [Finset.sum_mul]
  rfl

/-- The weighted port pool has the sharp dirty-name factor `6^k`. -/
theorem weighted_pools_le (D : Finset V) (s : ℕ) {k : ℕ} (hk : D.card ≤ k)
    (C : Finset V) :
    (∑ p ∈ pools (fun _ => D) s C, 2 ^ (symmDiff p.1 p.2).card) ≤
      6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) := by
  let P := pools (fun _ => D) s C
  calc
    (∑ p ∈ P, 2 ^ (symmDiff p.1 p.2).card) ≤
        ∑ p ∈ P, edgePortCodeWeight (TourDecomposition.portCode D p) := by
      apply sum_le_sum
      intro p _
      exact port_weight_le_edge_code D p
    _ = ∑ z ∈ P.image (TourDecomposition.portCode D), edgePortCodeWeight z := by
      rw [sum_image (fun _ _ _ _ h => TourDecomposition.portCode_injective D h)]
    _ ≤ ∑ z ∈ edgePortCodes D s, edgePortCodeWeight z := by
      apply sum_le_sum_of_subset
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact portCode_mem_edgePortCodes D s hp
    _ = 6 ^ D.card * (∑ a ∈ smallSets (V := V) s, 2 ^ a.card) ^ 2 := by
      rw [sum_edgePortCodeWeight,dirtyPairWeight_eq]
    _ ≤ 6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) := by
      have hdirty : 6 ^ D.card ≤ 6 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hsmall := weighted_smallSets_le (V := V) s
      calc
        6 ^ D.card * (∑ a ∈ smallSets (V := V) s, 2 ^ a.card) ^ 2 ≤
            6 ^ k * ((2 * (Fintype.card V + 1)) ^ s) ^ 2 :=
          Nat.mul_le_mul hdirty (Nat.pow_le_pow_left hsmall 2)
        _ = 6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) := by
          rw [← pow_mul,Nat.mul_comm s 2]

/-- One rank reduction has the weighted dirty-edge state bound. -/
theorem weighted_rankRetain_card (D : Finset V → Finset V) (s k : ℕ)
    (hk : ∀ P, (D P).card ≤ k) (q : V → V → ℚ) (r : V)
    (C : Finset V) (R : Finset Graph) :
    (TourDecomposition.rankRetain q r (pass D s) C R).card ≤
      6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) := by
  let S := TourDecomposition.rankCandidates r (pass D s) C R
  let P := S.image (TourDecomposition.ports C)
  have hpool : P ⊆ pools (fun _ => D C) s C := by
    intro p hp
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hp
    have htest := (mem_filter.mp hG).2
    simp only [Bool.and_eq_true,and_assoc] at htest
    exact (pass_eq_true D s C _).mp htest.2.1
  unfold TourDecomposition.rankRetain
  dsimp only
  change (P.biUnion (TourDecomposition.rankGroup q r C S)).card ≤ _
  calc
    (P.biUnion (TourDecomposition.rankGroup q r C S)).card ≤
        ∑ p ∈ P, (TourDecomposition.rankGroup q r C S p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, 2 ^ (symmDiff p.1 p.2).card := by
      apply sum_le_sum
      intro p _
      exact (TourDecomposition.rankGroup_card_le_coordinates q r C S p).trans
        (TourDecomposition.boundaryCoordinateCount_le_symmDiff r p)
    _ ≤ ∑ p ∈ pools (fun _ => D C) s C, 2 ^ (symmDiff p.1 p.2).card :=
      sum_le_sum_of_subset hpool
    _ ≤ 6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) :=
      weighted_pools_le (D C) s (hk C) C

/-- Each table has the weighted dirty-edge state bound. -/
theorem weighted_rankRunTable_card (D : Finset V → Finset V) (s k : ℕ)
    (hk : ∀ P, (D P).card ≤ k) (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass D s) t).card ≤
      6 ^ k * (2 * (Fintype.card V + 1)) ^ (2 * s) := by
  cases t <;> rw [TourDecomposition.rankRunTable] <;>
    apply weighted_rankRetain_card D s k hk

end TourDecomposition.EdgePorts
