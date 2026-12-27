import ShoreSums.Majorities
import FactorSwaps.Tours

/-!
# The price of a single projected shore

If a shore has no majority block, the sum of its minority sizes
is its order. Thus the internal cuts can cover the full price of
this shore. At order four use the cut of the shore itself.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}
    {A B : Finset V} {w r : ℕ}

/-- On a smaller side of a block, reserve one internal exit
for each link there. Charge the rest to the size of this side. -/
def LocalCuts (g : E → V × V) (l : V → I) (w r : ℕ) : Prop :=
  ∀ i (S : Finset V), S ⊆ block l i → 2 * S.card ≤ (block l i).card →
    w * min 5 S.card + S.card + 5*r * (border g (block l i) ∩ border g S).card ≤
      5*r * (across g (block l i) S).card

omit [Fintype I] in
private theorem min_sum (s : Finset I) (f : I → ℕ) :
    min 5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min 5 (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    omega

/-- The projected order is the number of vertices in the selected blocks. -/
def volume (l : V → I) (Q : Finset I) := ∑ i ∈ Q, (block l i).card

theorem minority_volume (l : V → I) (A : Finset V) :
    A.card ≤ (∑ i, (minoritySide l A i).card) + volume l (majorities l A) := by
  have he : A.card = ∑ i, (block l i ∩ A).card := by
    calc
      _ = ∑ i, (A.filter fun v => l v = i).card := by
        simpa using (sum_card_fiberwise_eq_card_filter A univ l).symm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        congr 1
        ext v
        simp [and_comm,mem_block]
  rw [he,volume,majorities,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold minoritySide
  by_cases hi : i ∈ majorities l A
  · rw [if_pos hi,if_pos (mem_majorities.mp hi)]
    exact le_add_left (card_le_card inter_subset_left)
  rw [if_neg hi,if_neg (mt mem_majorities.mpr hi),add_zero]

theorem LocalCuts.reserve (hs : LocalCuts g l w r) (A : Finset V) :
    let t := ∑ i, (minoritySide l A i).card
    w * min 5 t + t + 5*r * (border (Prod.map l l ∘ g) (majorities l A)).card ≤
      5*r * (border g A).card := by
  intro t
  have h := sum_le_sum (s := univ) (fun i _ => hs i (minoritySide l A i)
    (minority_size l A i).1 (minority_size l A i).2)
  simp only [sum_add_distrib,← mul_sum] at h
  have ht := Nat.mul_le_mul_left w (min_sum univ fun i => (minoritySide l A i).card)
  have hc := Nat.mul_le_mul_left (5*r) (majority_cut g l A)
  rw [mul_add,mul_add] at hc
  simp only [t,movedLinks] at *
  omega

theorem LocalCuts.project (hs : LocalCuts g l w r) (hw : w < 10*r)
    (hg : Quartic g) (hG : Girth g 5) (ha : 4 ≤ A.card) :
    (if (majorities l A).Nonempty then 0 else 5*w) + A.card +
        5*r * (border (Prod.map l l ∘ g) (majorities l A)).card ≤
      5*r * (border g A).card + volume l (majorities l A) := by
  have h := hs.reserve A
  dsimp only at h
  have ht := minority_volume l A
  split
  · omega
  next hn =>
    have he := not_nonempty_iff_eq_empty.mp hn
    have hz : volume l (majorities l A) = 0 := by rw [he,volume,sum_empty]
    by_cases h₅ : 5 ≤ A.card
    · rw [min_eq_left (by omega)] at h
      rw [mul_comm w 5] at h
      omega
    have ha4 := paid_counts hg (hG.loopless (by decide)) A
    have hg4 := hG A (card_pos.mp (by omega)) (by omega)
    have hx := Nat.mul_le_mul_left (5*r) (show 10 ≤ (border g A).card by omega)
    have hz' : (border (Prod.map l l ∘ g) (majorities l A)).card = 0 := by
      rw [he]
      simp [border]
    rw [hz',mul_zero]
    omega

#print axioms LocalCuts.project

end
end RailBridge.FactorSwap
