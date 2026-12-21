import CopyMatching
import MatchingEdges
import OddEndpointSet

/-!
# T-joins with specified mean multiplicities

The terminal set is `S`. The edge weights are `z/2`.
For a cut with an odd number of terminals, the sum of the weights must be one or more.
One finite distribution gives all edge weights at the same time.
A join can contain parallel edges. It has no loops.
-/

namespace FractionalCuts

open Finset OddMatching

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem projected_edges {m : V → ℕ}
    {A : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ} (ha : Atom A) :
    ∃ (E : Type) (_ : Fintype E) (d : E → V × V),
      (∀ e, (d e).1 ≠ (d e).2) ∧
      (∀ f : V → ZMod 2, (∑ e, (f (d e).1 + f (d e).2)) =
        ∑ p : Σ v, Fin (m v), f p.1) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∑ e, c (d e).1 (d e).2) = objective (fun p q => c p.1 q.1) A / 2 := by
  obtain ⟨E,_,d,hpar,hcost⟩ := atom_as_edges ha
  let K := univ.filter fun e => (d e).1.1 ≠ (d e).2.1
  refine ⟨↥K,inferInstance,fun e => ((d e.val).1.1,(d e.val).2.1),
    fun e => (mem_filter.mp e.property).2, ?_, ?_⟩
  · intro f
    refine Eq.trans (sum_coe_sort K (fun e => f (d e).1.1 + f (d e).2.1)) ?_
    rw [← hpar (fun p => f p.1)]
    apply sum_subset (subset_univ _)
    intro e he h
    have h' := not_not.mp fun hn => h (mem_filter.mpr ⟨he,hn⟩)
    rw [h']
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  · intro c cs cz
    refine Eq.trans (sum_coe_sort K (fun e => c (d e).1.1 (d e).2.1)) ?_
    rw [← hcost (fun p q => c p.1 q.1) (fun _ _ => cs _ _)]
    apply sum_subset (subset_univ _)
    intro e he h
    have h' := not_not.mp fun hn => h (mem_filter.mpr ⟨he,hn⟩)
    rw [h',cz]

/-- Exact mean on each edge for a finite mixture of T-joins. -/
theorem terminal_join (S : Finset V) (z : V → V → ℝ)
    (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0) (hp : ∀ i j, 0 ≤ z i j)
    (hcut : ∀ U : Finset V, Odd (U ∩ S).card → 2 ≤ cutWeight z U) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ)
      (E : I → Type) (_ : ∀ i, Fintype (E i)) (d : ∀ i, E i → V × V),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i e, (d i e).1 ≠ (d i e).2) ∧
      (∀ i, ∀ f : V → ZMod 2, (∑ e, (f (d i e).1 + f (d i e).2)) = ∑ v ∈ S, f v) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∑ i, p i * ∑ e, c (d i e).1 (d i e).2) = objective c z / 2 := by
  obtain ⟨m,hm,hrow,_,hpar,hodd⟩ := terminal_copies z S
  obtain ⟨Y,hY,hc⟩ := copy_matching z hs hd hp m hm hrow (fun U h => hcut U ((hodd U).mp h))
  obtain ⟨I,_,p,A,hp',h1,hA,hmix⟩ := hY.mixture
  choose E hE d hn ho hprice using fun i => projected_edges (hA i)
  letI := hE
  refine ⟨I,inferInstance,p,E,hE,d,hp',h1,hn,fun i f => (ho i f).trans (hpar f),?_⟩
  intro c cs cz
  simp_rw [fun i => hprice i c cs cz, ← mul_div_assoc, ← sum_div]
  rw [objective_of_mixture hmix, hc c cz]

#print axioms terminal_join

end FractionalCuts
