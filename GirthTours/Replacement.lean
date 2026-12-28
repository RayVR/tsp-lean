import GirthTours.Density
import UniformLift

/-!
# Girth under simultaneous vertex replacement

The internal graph of each piece is a graph with one vertex
removed. Restore that vertex to count all ports in a small set.
Each external edge consumes two ports.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap Join FractionalCuts
noncomputable section

variable {V E W D : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {g : E → V × V} {h : D → W × W} {k L d : ℕ} {a : Fin k → W}

open scoped Classical

omit [DecidableEq E] [DecidableEq D] in
theorem replacement_girth
    (hl : ∀ e, (g e).1 ≠ (g e).2) (t : E → Fin k × Fin k)
    (ht : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (hg : Girth h L)
    (hp : ∀ U : Finset W, U.card+1 < L →
      (inside h U).card + (univ.filter fun p => a p ∈ U).card ≤ U.card) :
    Girth (expansion g t (fun _ => W) (fun _ => D) (fun _ => h) (fun _ => a)) L := by
  intro A ha hs
  let S (v : V) := univ.filter (fun w : W => (⟨v,w⟩ : Σ _ : V, W) ∈ A)
  let B := univ.filter fun e => a (t e).1 ∈ S (g e).1 ∧ a (t e).2 ∈ S (g e).2
  have hc : ∑ v, (S v).card = A.card := by
    have he : (univ.filter (fun x => x ∈ A)).card = A.card := by simp
    rw [← he,card_filter,Fintype.sum_sigma]
    simp only [S,card_filter]
  have hi : (inside (expansion g t (fun _ => W) (fun _ => D) (fun _ => h) (fun _ => a)) A).card =
      B.card + ∑ v, (inside h (S v)).card := by
    simp only [inside,card_filter,Fintype.sum_sum_type,Fintype.sum_sigma,expansion,external,
      B,S,mem_filter,mem_univ,true_and]
  rw [hi]
  have hle (v) : (S v).card ≤ A.card :=
    (single_le_sum (f := fun i => (S i).card) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans_eq hc
  by_cases hz : B.card = 0
  · rw [hz,zero_add]
    refine lt_of_lt_of_eq (sum_lt_sum ?_ ?_) hc
    · intro v _
      by_cases hv : (S v).Nonempty
      · exact (hg _ hv ((hle v).trans_lt hs)).le
      simp [not_nonempty_iff_eq_empty.mp hv,inside]
    · obtain ⟨⟨v,w⟩,hw⟩ := ha
      exact ⟨v,mem_univ _,hg _ ⟨w,by simp [S,hw]⟩ ((hle v).trans_lt hs)⟩
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨he₁,he₂⟩ := (mem_filter.mp he).2
  have hsize (v : V) : (S v).card+1 < L := by
    obtain ⟨u,hu,hne⟩ : ∃ u, (S u).Nonempty ∧ v ≠ u := by
      by_cases hv : v = (g e).1
      · exact ⟨_,⟨_,he₂⟩,hv ▸ hl e⟩
      exact ⟨_,⟨_,he₁⟩,hv⟩
    have hsum := sum_le_sum_of_subset (f := fun i => (S i).card)
      (subset_univ ({v,u} : Finset V))
    rw [sum_pair hne,hc] at hsum
    have := card_pos.mpr hu
    omega
  let q (v : V) (p : Fin k) := if a p ∈ S v then 1 else 0
  have hq : (∑ x, (q (g x).1 (t x).1 + q (g x).2 (t x).2)) =
      ∑ v, (univ.filter fun p => a p ∈ S v).card := by
    calc
      _ = ∑ v, ∑ x, ((if (g x).1 = v then q v (t x).1 else 0) +
        (if (g x).2 = v then q v (t x).2 else 0)) := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun v _ => by rw [ht v (q v),card_filter]
  have hb : 2 * B.card ≤ ∑ v, (univ.filter fun p => a p ∈ S v).card := by
    rw [← hq]
    unfold B
    rw [card_filter,mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h₁ : a (t x).1 ∈ S (g x).1 <;>
      by_cases h₂ : a (t x).2 ∈ S (g x).2 <;> simp [q,h₁,h₂]
  have hsum := sum_le_sum (s := univ) (fun v _ => hp (S v) (hsize v))
  rw [sum_add_distrib,hc] at hsum
  omega

#print axioms replacement_girth

end
end RailBridge.GirthTours
