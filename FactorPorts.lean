import FactorRows
import UniformTripleTours
import CapSeparation

/-!
# Exact tour means when the second factor contracts to a tree

Select alternate edges on each cap. If the selected edges form a Hamiltonian
cycle, contract the cycles of the other factor. A tree after removal of loops
and parallel copies gives three tours at each common length from two onward.
-/

namespace RailBridge.Subdivision

open Finset LineCore FractionalCuts

variable {I W : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
  {A : Finset (I × Bool)}

private theorem alternate_degree
    (ha : ∀ e, e ∈ A ↔ R.symm e ∉ A) (q : I → ℕ) :
    (∑ e ∈ A, (q e.1 + q (R e).1)) = 2 * ∑ v, q v := by
  have h : (∑ e ∈ A, q (R e).1) = ∑ e ∈ Aᶜ, q e.1 := by
    have he : A.image R = Aᶜ := by
      ext e
      rw [mem_compl,mem_image]
      constructor
      · rintro ⟨b,hb,rfl⟩
        simpa [ha (R b)] using hb
      intro hn
      exact ⟨R.symm e,not_not.mp (mt (ha e).mpr hn),R.apply_symm_apply _⟩
    rw [← he,sum_image R.injective.injOn]
  rw [sum_add_distrib,h,sum_add_sum_compl,Fintype.sum_prod_type]
  simp [two_mul,sum_add_distrib]

variable (hR : ∀ e, e.1 ≠ (R e).1)
  (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
    4 ≤ (univ.filter fun e : I × Bool => f e.1 ≠ f (R e).1).card)

include hR h4 in
theorem tree_split [Fintype W] (ha : ∀ e, e ∈ A ↔ R.symm e ∉ A)
    (hc : Connected (fun e => (e.1,(R e).1)) A)
    {c : I → W} (hs : Function.Surjective c)
    (hb : ∀ e ∈ Aᶜ, c e.1 = c (R e).1)
    (hj : ∀ f : I → Bool, (∀ e ∈ Aᶜ, f e.1 = f (R e).1) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {d : W → ℕ} {r : W} (hr : p r = r)
    (hd : ∀ i, i ≠ r → d (p i) < d i)
    (ht : ∀ e ∈ A, c e.1 = c (R e).1 ∨
      p (c e.1) = c (R e).1 ∨ p (c (R e).1) = c e.1) :
    ∃ f : Fin 3 → I × Bool → ℕ, SimpleSplit (k := 1) R f ∧
      ∀ e, Even (∑ j, f j e) := by
  let g (e : I × Bool) := (e.1,(R e).1)
  have hB : EvenState g Aᶜ := by
    apply evenState_of_deg_two
    apply alternate_degree (R := R)
    intro e
    rw [mem_compl,mem_compl,not_not,← not_iff_not]
    simp only [not_not,ha e]
  obtain ⟨f,hf,he,hpos,ho⟩ :=
    FactorTree.tree_rows hc (alternate_degree ha) h4 hB hs hb hj hr hd ht
  have h (j) := (even_load_iff g hR (f j)).mp (hpos j)
  refine ⟨f,⟨fun j i => ?_,fun i => ?_,fun j => (h j).2,hf,fun e => (he e).1⟩,fun e => (he e).2⟩
  · rw [← rotation_degree hR]
    exact (h j).1 i
  simp_rw [side_sum_symm hR]
  exact (ho _ _ (ha (i,false))).ge

namespace Triangles

variable [Nonempty I]
include hR h4

/-- Three tours have exactly the prescribed edge mean for the rail triples.
The choice of root and the common length do not affect the factor test. -/
theorem three_of_tree [Fintype W] (ha : ∀ e, e ∈ A ↔ R.symm e ∉ A)
    (hc : Connected (fun e => (e.1,(R e).1)) A)
    {c : I → W} (hs : Function.Surjective c)
    (hb : ∀ e ∈ Aᶜ, c e.1 = c (R e).1)
    (hj : ∀ f : I → Bool, (∀ e ∈ Aᶜ, f e.1 = f (R e).1) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {d : W → ℕ} {r : W} (hr : p r = r)
    (hd : ∀ i, i ≠ r → d (p i) < d i)
    (ht : ∀ e ∈ A, c e.1 = c (R e).1 ∨
      p (c e.1) = c (R e).1 ∨ p (c (R e).1) = c e.1) (n : ℕ) :
    ∃ (U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ)
      (m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      (∀ cost, (∀ i j, cost i j = cost j i) →
        3 * objective cost (used U) = (∑ i, (2 * steps cost i + skips cost i)) +
          ∑ e, (cost (tip _ e) (tip _ (R e)) + cost (inner n e) (tip _ (R e)))) ∧
      ∀ a, Packed a 1 m := by
  obtain ⟨f,hf,he⟩ := tree_split hR h4 ha hc hs hb hj hr hd ht
  obtain ⟨U,m,hu,hm,hi,ho,hp⟩ := uniform_packing hR h4 (by decide : 0 < 1) hf n
  exact ⟨U,m,hu,hm,hi,ho,fun a => by simpa using (hp a).2.2 he⟩

/-- Arbitrarily many triangles are allowed. At minimum cut four there is
room for one unit of change capacity. At six on larger cuts there are two. -/
theorem hull_of_short_caps (h2 : ∀ e, R (R e) ≠ e)
    [Fintype W] [DecidableEq W] (c : I × Bool → W)
    (hs : ∀ i j, c i = c j ↔ R.SameCycle i j)
    (hl : (∑ w, (univ.filter fun e => c e = w).card / 4) ≤ 1 ∨
      (∑ w, (univ.filter fun e => c e = w).card / 4) ≤ 2 ∧
        Paired.SixCuts (fun e => (e.1,(R e).1))) (n : ℕ) : InHull R n := by
  obtain ⟨k,hk,_,hf⟩ := cover_of_cycle_lengths hR h4 h2 c hs hl
  obtain ⟨U,m,hu,_,hi,ho,hp⟩ := uniform_packing hR h4 hk hf n
  let a : City I (n+2) := (Classical.arbitrary I,0)
  exact ⟨a,U,m,hu,hi,ho,(hp a).1⟩

#print axioms three_of_tree
#print axioms hull_of_short_caps

end Triangles
end RailBridge.Subdivision
