import CycleMidpoint.Blocks

/-!
# Project an edge partition to two walks

The sum of the two multiplicities equals the number of copies of each edge.
-/

namespace RailBridge.FactorBridges
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A K : Finset E}

def graph (g : E → V × V) (m : E → ℕ) (p : Σ e : E, Fin (m e)) : V × V := g p.1

variable {m : E → ℕ}

def useCount (S : Finset (Σ e : E, Fin (m e))) (e : E) : ℕ :=
  (univ.filter fun i : Fin (m e) => (⟨e,i⟩ : Σ e : E, Fin (m e)) ∈ S).card

theorem total_use (S : Finset (Σ e : E, Fin (m e))) (e : E) :
    useCount S e + useCount Sᶜ e = m e := by
  simp only [useCount,mem_compl]
  rw [filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]

omit [Fintype V] in
theorem project_walk {S : Finset (Σ e : E, Fin (m e))}
    (hc : Connected (graph g m) S) (he : EvenState (graph g m) S) :
    Connected g (univ.filter fun e => 0 < useCount S e) ∧
      ∀ v, Even (∑ e ∈ star g v, useCount S e) := by
  constructor
  · intro f hf
    exact hc f (by
      rintro ⟨e,i⟩ hi
      exact hf e (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩))
  intro v
  have h := degree_even he v
  suffices (S ∩ star (graph g m) v).card = ∑ e ∈ star g v, useCount S e by rwa [this] at h
  rw [show S ∩ star (graph g m) v = univ.filter (fun p => p ∈ S ∧ p.1 ∈ star g v) by
    ext; simp [Paired.star,graph], card_filter, Fintype.sum_sigma,
    ← univ_inter (star g v), ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ star g v <;> simp [h,useCount]

omit [Fintype V] [DecidableEq E] in
theorem graph_cut (g : E → V × V) (m : E → ℕ) (U : Finset V) :
    (border (graph g m) U).card = ∑ e ∈ border g U, m e := by
  unfold border
  rw [card_filter,Fintype.sum_sigma,sum_filter]
  exact sum_congr rfl fun e _ => by
    by_cases h : (g e).1 ∈ U ↔ (g e).2 ∈ U <;> simp [graph,h]

omit [Fintype V] in
theorem graph_stars (g : E → V × V) (m : E → ℕ) (u v : V) :
    (border (graph g m) {u} ∩ border (graph g m) {v}).card =
      ∑ e ∈ star g u ∩ star g v, m e := by
  have h : border (graph g m) {u} ∩ border (graph g m) {v} =
      univ.filter (fun p => p.1 ∈ star g u ∩ star g v) := by
    ext; simp [graph,Paired.star]
  rw [h,card_filter,Fintype.sum_sigma]
  conv_rhs => rw [← univ_inter (star g u ∩ star g v),← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl fun e _ => by
    by_cases h : e ∈ star g u ∩ star g v <;> simp only [h,if_true,if_false,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one,mul_zero]


end
end RailBridge.FactorBridges
