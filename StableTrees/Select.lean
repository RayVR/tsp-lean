import StableTrees.Distance
import StableTrees.Bound
import PartitionCharge

/-!
# Choose widely separated edges that connect a spanning subgraph

A cut that uses no edge of the initial subgraph must have
at least four times as many edges as a ball in the line graph.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

variable [Fintype V] [Nonempty V]

theorem width_rank (hall : Connected g univ)
    (hw : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 2 * K ≤ (border g U).card)
    (P : Finset E) : repairRank g A P * K ≤ P.card := by
  obtain ⟨f,hf,he⟩ := repair_rank_labels hall A P
  by_cases h : (univ.image f).card ≤ 1
  · rw [show repairRank g A P = 0 by omega,zero_mul]; exact Nat.zero_le _
  have hs := partition_edges g f (2*K) (fun _ => 0) (by
    intro i hi hm
    let U := univ.filter fun v => f v = i
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨y,hy⟩ := hm
    have hu : U.Nonempty := ⟨x,by simp [U,hx]⟩
    have hn : U ≠ univ := fun h => hy (mem_filter.mp (h.symm ▸ mem_univ y : y ∈ U)).2
    have hc := hw U hu hn (fun e he => by simp [U,hf e (.inl he)])
    have heq : (univ.filter fun e =>
        decide (f (g e).1 = i) ≠ decide (f (g e).2 = i)) = border g U := by
      ext e
      by_cases h₁ : f (g e).1 = i <;> by_cases h₂ : f (g e).2 = i <;>
        simp [U,h₁,h₂]
    rw [heq]
    exact hc.trans (Nat.le_add_right _ _)) (by omega)
  have hp : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P := by
    intro e he
    exact of_not_not fun h => (mem_filter.mp he).2 (hf e (.inr h))
  rw [mul_assoc,sum_const_zero] at hs
  rw [← he,mul_comm]
  have := card_le_card hp
  exact (Nat.mul_le_mul_left K (Nat.sub_le _ _)).trans (by omega)

theorem select (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 4 * 8^(r+1+r) ≤ (border g U).card) :
    ∃ S ⊆ Aᶜ, Connected g (A ∪ S) ∧ Apart g r S := by
  let R (a b : E) := a ≠ b ∧ b ∈ ball g (r+1+r) a
  have hs : Symmetric R := fun _ _ h => ⟨h.1.symm,reverse hl h.2⟩
  have hdeg (T : Finset E) (a) : (neighbors R T a).card ≤ 8^(r+1+r) :=
    (card_le_card (show neighbors R T a ⊆ ball g (r+1+r) a from
      fun _ he => (mem_neighbors.mp he).2.2)).trans (volume hg _ _)
  have hall := connected_of_four_cuts hg.cuts
  obtain ⟨S,hS,hc⟩ := connection (A := A) (k := 2 * 8^(r+1+r))
    hall hs (fun _ h => h.1 rfl) (by positivity) (by
      rintro T ⟨a,ha⟩
      refine ⟨a,ha,fun b _ _ => ?_⟩
      rw [two_mul]
      exact Nat.add_le_add (hdeg T a) (hdeg T b)) (fun P =>
        (width_rank hall (by rw [← mul_assoc]; exact hw) P).trans (Nat.le_add_right _ _))
  refine ⟨S \ A,fun _ he => mem_compl.mpr (mem_sdiff.mp he).2,?_,?_⟩
  · rwa [show A ∪ (S \ A) = A ∪ S by ext; simp]
  intro e he f hf hn
  exact disjoint_left.mpr fun _ hx hy =>
    hS e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1 ⟨hn,common hl hx hy⟩

#print axioms select

end
end RailBridge.StableTrees
