import SpliceMetric
import SplicePrice

/-!
# Half-integral cuts for the splice

Delete one vertex on each side.
Connect the two stars with product weights of total mass two.
-/

namespace HalfCuts
open Finset FractionalCuts

theorem Feasible.splice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}
    (hx : Feasible x) (hy : Feasible y) (hn : 3 ≤ Fintype.card (Option A))
    (hn' : 3 ≤ Fintype.card (Option B)) :
    Feasible (HalfCuts.splice x y) := by
  apply of_even (splice_feasible hx.1 hy.1) _ (splice_price hx hy hn hn')
  rw [Fintype.card_sum]
  simp only [Fintype.card_option] at hn hn'
  omega

/-- Each rounded bound holds when vertices split into nonempty sets. -/
theorem pull_price {V W : Type} [DecidableEq V] [Fintype V]
    [Fintype W] [DecidableEq W] {x : W → W → ℝ}
    (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card W)
    {k : ℕ} (hk : 0 < k) (hr : Denominator k x)
    (M : Multiset (Finset V)) (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b)) (f : W → V) (hf : Function.Surjective f) :
    ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (fun a b => treePrice M k (f a) (f b)) x := by
  let pull (S : Finset V) := univ.filter (fun a : W => f a ∈ S)
  let N := M.map pull
  have hp : ∀ S ∈ N, S.Nonempty ∧ S ≠ univ := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨⟨b,hb⟩,ht⟩ := hm T hT
    obtain ⟨a,ha⟩ := hf b
    refine ⟨⟨a,by simp [pull,ha,hb]⟩,fun h => ht ?_⟩
    apply eq_univ_of_forall
    intro v
    obtain ⟨w,rfl⟩ := hf v
    have hw : w ∈ pull T := h.symm ▸ mem_univ w
    exact (mem_filter.mp hw).2
  have hl (a b : W) : lengthSum N a b = lengthSum M (f a) (f b) := by
    simp [N,lengthSum,Function.comp_def,pull,across]
  have h := tree_of_round hx hn hk hr N hp (fun a b => by rw [hl]; exact he _ _)
  rw [show N.card = M.card from Multiset.card_map _ _] at h
  simpa only [treePrice,halfDist,hl] using h

#print axioms Feasible.splice
#print axioms pull_price
end HalfCuts
