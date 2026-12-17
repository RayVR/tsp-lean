import EvenOfHalf
import NormalizedCuts
import PartitionSplits
import SplitDominance

/-!
# A partition description of the half-integral closure

The test uses pairwise compatible partitions with three or more
parts each. These inequalities imply all price inequalities
from partitions with two or more parts each.
-/

namespace HalfCuts
open Finset FractionalCuts Domino
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem Feasible.partitions (hx : Feasible x) (hn : 3 ≤ Fintype.card V)
    {J : Type} {K : J → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (s : Finset J) (P : (i : J) → V → K i) (H : V → ℕ)
    (hs : ∀ i ∈ s, Function.Surjective (P i))
    (hk : ∀ i ∈ s, 2 ≤ Fintype.card (K i)) (ho : Odd (∑ i ∈ s, Fintype.card (K i))) :
    (∑ i ∈ s, (Fintype.card (K i) : ℝ)) + 1 ≤
      objective (rounded (fun a b => ∑ i ∈ s, step (P i) a b) H) x := by
  obtain ⟨M,hm,hc,he⟩ := partition_splits s P hs hk
  have hh := even_of_half hx hn M H hm (by
    intro a b
    rw [he]
    exact even_two_mul _) (hc.symm ▸ ho)
  have hd : halfDist M = fun a b => ∑ i ∈ s, step (P i) a b := by
    funext a b
    simp [halfDist,he]
  rw [hd,hc,Nat.cast_sum] at hh
  exact hh

theorem Feasible.domino (hx : Feasible x) (hn : 3 ≤ Fintype.card V) : Domino.Feasible x := by
  refine ⟨hx.1,?_⟩
  intro J s P H hs ho
  have hh := hx.partitions hn (K := fun _ => Fin 3) s P H hs
    (fun _ _ => by norm_num) (by
      simp only [Fintype.card_fin,sum_const,smul_eq_mul]
      exact ho.mul (by decide))
  rw [show price s P H = rounded (fun a b => ∑ i ∈ s, step (P i) a b) H by
    funext a b
    simp [rounded,price,extra,count]]
  simpa [mul_comm] using hh

theorem partition_iff (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    Feasible x ↔ ∀ (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ),
      (∀ P ∈ s, 3 ≤ P.parts.card) → (∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q) →
      Odd (cells s) → (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x := by
  constructor
  · intro hh s H hs _ ho
    have hp := hh.partitions hn (K := fun P : Finpartition (univ : Finset V) => ↥P.parts)
      s label H (fun P _ => label_surjective P)
      (fun P hP => by simpa using (le_trans (by decide : 2 ≤ 3) (hs P hP)))
      (by simpa [cells] using ho)
    simpa only [cells,Nat.cast_sum,changes,Fintype.card_coe] using hp
  intro hp
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact of_even hx hn (split_dominance hx r hp)

#print axioms Feasible.partitions
#print axioms Feasible.domino
#print axioms partition_iff
end
end HalfCuts
