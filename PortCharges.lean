import PortCuts

/-!
# Two trees from the port inequalities

Use the two ends of a marked edge as distinct copies.
The two trees together can use each copy only one time.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P] [Fintype P] [Nonempty P]
    {v t : P → P} {M : J → Finset P} {r : P} {a : P → ℕ}

def graph (v t : P → P) : P ⊕ P → P × P :=
  Sum.elim (fun p => (p,v p)) (fun p => (p,t p))

def freeEdges (D : Finset P) : Finset (P ⊕ P) :=
  univ.filter (fun e => Sum.elim (fun _ => true) (fun p => decide (p ∉ D)) e = true)

def capacity (a : P → ℕ) (D : Finset P) : P ⊕ P → ℕ :=
  Sum.elim (fun _ => 0) (fun p => if p ∈ D then a p else 0)

omit [Nonempty P] in
theorem Frame.connected (hf : Frame univ v t M) :
    Connected (graph v t) univ := by
  intro f h p q
  have hv (u) : f u = f (v u) := h (.inl u) (mem_univ _)
  have ht (u) : f u = f (t u) := h (.inr u) (mem_univ _)
  by_contra hne
  have hvar : varies univ v f :=
    ⟨p,mem_univ _,q,mem_univ _, by rwa [← hv,← hv]⟩
  have he : out univ v t f = ∅ := by
    ext u
    simp [out, ← hv, ht u]
  have := hf.wide _ hvar
  rw [he, card_empty] at this
  omega

theorem Charge.repair_rank (hf : Frame univ v t M) (ha : Charge univ v t M r a)
    (j : J) (X : Finset (P ⊕ P)) :
    4 * repairRank (graph v t) (freeEdges (M j)) X ≤ ∑ e ∈ X, capacity a (M j) e := by
  obtain ⟨z, hz, hcard⟩ := repair_rank_labels hf.connected (freeEdges (M j)) X
  have hv (p) : z p = z (v p) := hz (.inl p) (Or.inl (by simp [freeEdges]))
  have he (p) (hp : p ∉ M j ∨ Sum.inr p ∉ X) : z (v p) = z (v (t p)) := by
    rw [← hv, ← hv]
    apply hz (.inr p)
    simpa [freeEdges] using hp
  have hr := ha.rank j z (fun p _ hp => he p (.inl hp))
  rw [← hcard, show z = (fun p => z (v p)) from funext hv]
  refine hr.trans ?_
  rw [← univ_inter X, ← filter_mem_eq_inter, sum_filter, Fintype.sum_sum_type]
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold cost
  refine sum_le_sum fun p _ => ?_
  by_cases h : z (v p) = z (v (t p))
  · simp [h]
  have ht := not_or.mp (mt (he p) h)
  simp [h, not_not.mp ht.1, not_not.mp ht.2, capacity]

#print axioms Frame.connected
#print axioms Charge.repair_rank

end RailBridge.Ports
