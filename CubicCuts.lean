import RailVertices
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
# A cut bound for the edges of a bridgeless cubic graph

At each vertex, use the majority value of its three edge ends.
Each minority end gives two changes in the cyclic order.
One such end would give a bridge.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

variable (R : Equiv.Perm (I × Bool)) (g : I → Bool)

def majority (p : I × Bool) : Bool :=
  if g p.1 = g (R p).1 then g p.1 else g (R (R p)).1

omit [Fintype I] [DecidableEq I] in
theorem majority_rotate (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    majority R g p = majority R g (R p) := by
  unfold majority
  rw [htri]
  cases g p.1 <;> cases g (R p).1 <;> cases g (R (R p)).1 <;> decide

omit [DecidableEq I] in
theorem minority_count (htri : ∀ p, R (R (R p)) = p) :
    (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card =
    2 * (univ.filter fun p : I × Bool => g p.1 ≠ majority R g p).card := by
  let f := fun p => if g p.1 ≠ majority R g p then 1 else 0
  have h (p : I × Bool) : (if g p.1 ≠ g (R p).1 then 1 else 0) = f p + f (R p) := by
    unfold f
    rw [← majority_rotate R g htri p]
    unfold majority
    cases g p.1 <;> cases g (R p).1 <;> cases g (R (R p)).1 <;> decide
  rw [card_filter, card_filter, two_mul]
  simp only [h, sum_add_distrib, Equiv.sum_comp]
  rfl

open SimpleGraph

private theorem constant_on_graph {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    (f : V → Bool) (hf : ∀ a b, G.Adj a b → f a = f b) (a b) : f a = f b := by
  obtain ⟨w⟩ := hc.preconnected a b
  induction w with
  | nil => rfl
  | cons e _ ih => exact (hf _ _ e).trans ih

theorem cubic_four {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Connected) (hb : ∀ e, ¬ G.IsBridge e)
    (d : (↥G.edgeSet × Bool) ≃ G.Dart) (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (htri : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (g : ↥G.edgeSet → Bool) (hne : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun p : ↥G.edgeSet × Bool => g p.1 ≠ g (R p).1).card := by
  classical
  rw [minority_count R g htri]
  obtain ⟨a, b, hab⟩ := hne
  let M := univ.filter fun p : ↥G.edgeSet × Bool => g p.1 ≠ majority R g p
  change 4 ≤ 2 * M.card
  by_contra! h
  have h1 : M.card ≤ 1 := by omega
  have hm : ∃ e : ↥G.edgeSet, ∀ p ∈ M, p.1 = e := by
    by_cases hh : M.Nonempty
    · obtain ⟨p, hp⟩ := hh
      exact ⟨p.1, fun q hq => congrArg Prod.fst (card_le_one.mp h1 q hq p hp)⟩
    · exact ⟨a, fun p hp => (hh ⟨p,hp⟩).elim⟩
  obtain ⟨e, hm⟩ := hm
  let f := fun x : V => decide (∃ p, (d p).fst = x ∧ majority R g p = true)
  have hf (p) : f (d p).fst = majority R g p := by
    rw [Bool.eq_iff_iff]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hu⟩
      have h' := (hsame q p).mpr hq
      rcases h' with h' | h' | h' <;> subst p
      · exact hu
      · rwa [← majority_rotate R g htri]
      · rwa [← majority_rotate R g htri, ← majority_rotate R g htri]
    · exact fun hu => ⟨p, rfl, hu⟩
  have hd : (G.deleteEdges {e.val}).Connected := by
    rw [← show (d (e, false)).edge = e.val from he _]
    exact hc.connected_delete_edge_of_not_isBridge (hb _)
  have hv (p : ↥G.edgeSet × Bool) (hp : p.1 ≠ e) : f (d p).fst = g p.1 := by
    rw [hf]
    exact not_ne_iff.mp fun he => hp (hm p (mem_filter.mpr ⟨mem_univ _, Ne.symm he⟩))
  have hstep (x y : V) (hxy : (G.deleteEdges {e.val}).Adj x y) : f x = f y := by
    rw [deleteEdges_adj] at hxy
    let q : G.Dart := ⟨(x,y), hxy.1⟩
    obtain ⟨p, hp⟩ := d.surjective q
    have hne : p.1 ≠ e := by
      intro heq
      apply hxy.2
      have hq := he p
      rw [hp, heq] at hq
      exact Set.mem_singleton_iff.mpr hq
    have hv' := hv (p.1, !p.2) hne
    rw [ht p] at hv'
    have hg := (hv p hne).trans hv'.symm
    rw [hp] at hg
    exact hg
  have hend (i : ↥G.edgeSet) : ∃ x, f x = g i := by
    have hh : (i, false) ∉ M ∨ (i, true) ∉ M := by
      by_cases hf : (i, false) ∈ M
      · right
        intro ht
        have heq := card_le_one.mp h1 _ hf _ ht
        cases heq
      exact Or.inl hf
    obtain ⟨z, hz⟩ : ∃ z, (i, z) ∉ M := hh.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    refine ⟨(d (i, z)).fst, ?_⟩
    rw [hf]
    exact Eq.symm (not_ne_iff.mp (fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩)))
  obtain ⟨x, hx⟩ := hend a
  obtain ⟨y, hy⟩ := hend b
  exact hab (hx.symm.trans ((constant_on_graph hd f hstep x y).trans hy))

#print axioms cubic_four

end
end RailBridge.Subdivision
