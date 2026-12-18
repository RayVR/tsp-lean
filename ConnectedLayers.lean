import TripleCovers
import TourPermutation

/-!
# Connected permutation covers

An edge count decomposition gives a list of tours if and only if each
permutation has a single orbit. The edge counts include the two orientations.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours TourDecomposition SelectedCutTours Equiv.Perm
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {r : V} {l : List V}

/-- `permEdge P i j` counts the two orientations of the undirected edge `{i,j}` in `P`. -/
def permEdge (P : Equiv.Perm V) (i j : V) : ℕ :=
  (if P i = j then 1 else 0) + (if P j = i then 1 else 0)

private theorem graph_count (p : Equiv.Perm V) (ht : IsTour r l)
    (hg : (arcs r l r).toFinset = univ.image (fun u => (u,p u))) (i j : V) :
    pathEdgeCount i j r l r =
      (if p i = j then 1 else 0) + (if p j = i then 1 else 0) := by
  apply Nat.cast_injective (R := ℝ)
  rw [pathEdgeCount_cast,← sum_arcs_eq_pathCost _ r l ht,hg,
    sum_image (fun _ _ _ _ he => congrArg Prod.fst he)]
  simp [edgeInd,ite_and,sum_add_distrib]

private theorem tour_of_cycle (p : Equiv.Perm V) (h : p.IsCycleOn Set.univ) (a : V) :
    ∃ t, IsTour a t ∧ (arcs a t a).toFinset = univ.image (fun u => (u,p u)) := by
  let G := univ.image fun u => (u,p u)
  have hmem (x : V) : (x,p x) ∈ G := mem_image_of_mem _ (mem_univ x)
  refine exists_isTour_of_arcFinset G ?_ ?_ ?_ ?_ ?_ a
  · rintro x hx y hy he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg (fun b => (b,p b)) (show u = v from he)
  · rintro x hx y hy he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg (fun b => (b,p b)) (p.injective he)
  · simp [G,image_image,Function.comp_def]
  · simpa only [G,image_image,Function.comp_def] using image_univ_of_surjective p.surjective
  intro s hs i j
  have hpow (n : ℕ) : s ((p ^ n) i) = s i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (hs _ (hmem _)).symm.trans ih
  have hc : p.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using h
  obtain ⟨n,_,hn⟩ := hc.exists_pow_eq (mem_univ i) (mem_univ j)
  exact hn ▸ (hpow n).symm

/-- The packing problem reduces to the connectivity of each permutation. -/
theorem packed_iff_cycles {q : ℕ} {m : V → V → V → ℕ} :
    Packed r q m ↔ ∃ p : Fin (3*q) → Equiv.Perm V, (∀ s, (p s).IsCycleOn Set.univ) ∧
      ∀ i j, (∑ s, permEdge (p s) i j) =
        ∑ l, m i j l := by
  constructor
  · rintro ⟨t,ht,hcount⟩
    choose p hp hc _ using fun s => exists_perm_of_isTour r (t s) (ht s)
    refine ⟨p,?_,?_⟩
    · intro s
      refine ⟨⟨Set.mapsTo_univ _ _,(p s).injective.injOn,?_⟩,?_⟩
      · intro x _
        obtain ⟨i,hi⟩ := (p s).surjective x
        exact ⟨i,Set.mem_univ _,hi⟩
      intro x _ y _
      classical
      have he := hc s (fun u => decide ((p s).SameCycle x u))
        (fun i => by simp only [sameCycle_apply_right]) x y
      simpa [SameCycle.rfl] using he
    intro i j
    rw [← hcount]
    apply sum_congr rfl
    intro s _
    refine (graph_count _ (ht s) ?_ i j).symm
    ext ⟨u,v⟩
    simp [hp s]
  rintro ⟨p,hp,hcount⟩
  choose t ht hgraph using fun s => tour_of_cycle (p s) (hp s) r
  refine ⟨t,ht,fun i j => ?_⟩
  rw [← hcount]
  exact sum_congr rfl fun s _ => graph_count (p s) (ht s) (hgraph s) i j

#print axioms packed_iff_cycles

end
end FractionalCuts
