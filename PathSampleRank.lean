import OpenPaths
import BundleRepair

/-!
# Six rows from one path decomposition

Use the two paths as connected rows. Select an arbitrary subset
of all edges. Its four possible changes by the paths give the
other four rows. Their total rank is at most half the paid size.
-/

namespace CutParityLaw.PathPair

open Finset RailBridge
noncomputable section

variable {I B : Type} [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

theorem mixed_rank (A : PathPair u e) (F P : Finset B) :
    2 * ∑ x, repairRank (lower e) (A.sample F x) P ≤ P.card := by
  let W (L : Finset B) (b : Bool) := L.filter fun j => decide (j ∈ F) ≠ b
  have hw (L : Finset B) : W L true ∪ W L false = L := by
    ext i
    by_cases h : i ∈ F <;> simp [W,h]
  have h₁ (s t : Bool) :
      A.sample F (if s = t then 1 else 2,t) = W A.edges s ∪ W A.edgesᶜ t := by
    ext b
    cases s <;> cases t <;> by_cases h : b ∈ A.edges <;> simp [W,sample,combineBit,h]
  let g := lower e
  have ha := connected_mono A.connected (subset_univ _)
  have hz (s : Bool) : repairRank g (A.sample F (0,s)) P = 0 := by
    apply (repairRank_eq_zero_iff ha _ _).mpr
    apply connected_mono _ subset_union_left
    cases s
    · simpa [sample,combineBit] using A.connected
    simpa [sample,combineBit,compl_eq_univ_sdiff,sdiff_eq_filter] using A.other
  have hmix := Bundle.four_choices P
    (A := W A.edges) (B := W A.edgesᶜ)
    (by rw [hw]; exact A.connected) (by rw [hw]; exact A.other)
  have he : ∑ x, repairRank g (A.sample F x) P =
      ∑ i : Bool × Bool, repairRank g (W A.edges i.1 ∪ W A.edgesᶜ i.2) P := by
    simp_rw [← h₁]
    simp [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,hz]
    omega
  change 2 * ∑ x, repairRank g (A.sample F x) P ≤ _
  rw [he]
  have hL := repair_rank_le ha (s := ∅) (F := A.edges) (by simpa using A.connected) P
  have hR := repair_rank_le ha (s := ∅) (F := A.edgesᶜ) (by simpa using A.other) P
  have hcard : (A.edges ∩ P).card + (A.edgesᶜ ∩ P).card = P.card := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right,union_compl,univ_inter]
  dsimp [g] at *
  omega

/-- A second sample need not connect any two vertices. -/
theorem mixed_partition [Fintype I] [DecidableEq I] (A : PathPair u e) (F : Finset B) :
    PartitionBounds (fun _ => lower e) (A.sample F) (fun _ => 1 / 6) (fun _ => 1 / 12) := by
  intro P f hf
  have ha := connected_mono A.connected (subset_univ _)
  have h := (Nat.mul_le_mul_left 2 (sum_le_sum (s := univ)
    (fun i _ => labels_le_repair_rank ha (f i) (hf i)))).trans (A.mixed_rank F P)
  rw [← mul_sum,sum_const,nsmul_eq_mul]
  have hs : 2 * (∑ i, (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤ (P.card : ℝ) := by
    exact_mod_cast h
  linarith

#print axioms mixed_partition

end
end CutParityLaw.PathPair
