import JoinRank
import JointFee
import CutFee
import Mathlib.Data.Fintype.Prod

/-!
# A bound on the partition rank from pairs of vertices

Fix a connected set of pairs. Each pair has probability at most `t` of separate components.
A forest in the set of pairs suffices to connect all parts of each partition.
The expected rank after each state contracts its edges is at most `t` times the original rank.
-/

namespace RailBridge

open Finset

private theorem rank_le_separated_card {I : Type} [Fintype I] [DecidableEq I]
    {Z K : Finset (I × I)} (hconn : Connected id (Z ∪ K))
    (f : I → I) (hf : ∀ e ∈ Z, f e.1 = f e.2) :
    (univ.image f).card - 1 ≤ (K.filter fun e => f e.1 ≠ f e.2).card := by
  let Q : Finset (I × I) := univ.filter fun e => f e.1 ≠ f e.2
  have hrank : (univ.image f).card - 1 ≤ (K ∩ Q).card := by
    apply connected_rank_on (ends := id) (S := Z) (F := K) (P := Q) hconn f
    intro e he
    rcases he with he | he
    · exact hf e he
    · simp only [Q, mem_filter, mem_univ, true_and, ne_eq, not_not] at he
      exact he
  have hinter : K ∩ Q = K.filter fun e => f e.1 ≠ f e.2 := by
    ext e
    simp [Q]
  rwa [hinter] at hrank

/-- A bound on the separation probability of each pair gives a bound for every partition. -/
theorem partition_of_pairs {I B Ω : Type} [Fintype I] [Fintype B] [Fintype Ω]
    [DecidableEq I] [DecidableEq B] [Nonempty I] {g : B → I × I}
    (S : Ω → Finset B) (w : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (F : Finset (I × I)) (hc : Connected id F)
    {t : ℝ} (ht : 0 ≤ t)
    (hjoin : ∀ e ∈ F, ∀ f : Ω → I → I, (∀ s, ∀ b ∈ S s, f s (g b).1 = f s (g b).2) →
      (∑ s, if f s e.1 ≠ f s e.2 then w s else 0) ≤ t)
    {b : B → ℝ}
    (hb : ∀ P : Finset B, ∀ f : I → I, (∀ e ∉ P, f (g e).1 = f (g e).2) →
      (((univ.image f).card - 1 : ℕ) : ℝ) * t ≤ ∑ e ∈ P, b e) :
    PartitionBounds (fun _ : Ω => g) S w b := by
  intro P f hf
  let Z : Finset (I × I) := (univ \ P).image g
  have hZF : Connected id (Z ∪ F) := connected_mono hc subset_union_right
  obtain ⟨K, hKF', hKconn, h, hh, hKcard⟩ := cutFee_small_completion (ends := id) Z F hZF
  have hKF : K ⊆ F := hKF'.trans sdiff_subset
  have hZ (s : Ω) : ∀ e ∈ Z, f s e.1 = f s e.2 := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    exact hf s b (Or.inr (mem_sdiff.mp hb).2)
  have hterm (s : Ω) :
      w s * (((univ.image (f s)).card - 1 : ℕ) : ℝ) ≤
        ∑ e ∈ K, if f s e.1 ≠ f s e.2 then w s else 0 := by
    have hnat := rank_le_separated_card hKconn (f s) (hZ s)
    have hreal : (((univ.image (f s)).card - 1 : ℕ) : ℝ) ≤
        ((K.filter fun e => f s e.1 ≠ f s e.2).card : ℝ) := by
      exact_mod_cast hnat
    calc
      w s * (((univ.image (f s)).card - 1 : ℕ) : ℝ) ≤
          w s * ((K.filter fun e => f s e.1 ≠ f s e.2).card : ℝ) :=
        mul_le_mul_of_nonneg_left hreal (hw s)
      _ = w s * ∑ e ∈ K, (if f s e.1 ≠ f s e.2 then (1 : ℝ) else 0) := by
        rw [card_filter, Nat.cast_sum]
        congr 1
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      _ = ∑ e ∈ K, if f s e.1 ≠ f s e.2 then w s else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
  have hsum :
      (∑ s : Ω, w s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) ≤
        (K.card : ℝ) * t := by
    calc
      (∑ s : Ω, w s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) ≤
          ∑ s : Ω, ∑ e ∈ K, if f s e.1 ≠ f s e.2 then w s else 0 :=
        sum_le_sum fun s _ => hterm s
      _ = ∑ e ∈ K, ∑ s : Ω, if f s e.1 ≠ f s e.2 then w s else 0 := sum_comm
      _ ≤ ∑ _e ∈ K, t :=
        sum_le_sum fun e he => hjoin e (hKF he) f (fun s b hb => hf s b (Or.inl hb))
      _ = (K.card : ℝ) * t := by
        simp only [sum_const, nsmul_eq_mul]
  refine hsum.trans (le_trans (mul_le_mul_of_nonneg_right ?_ ht) (hb P h ?_))
  · exact_mod_cast (show K.card ≤ (univ.image h).card - 1 by omega)
  · exact fun e he => hh _ (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨mem_univ e, he⟩, rfl⟩)

#print axioms partition_of_pairs

end RailBridge
