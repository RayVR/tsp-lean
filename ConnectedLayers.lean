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

theorem sum_permEdge_row (P : Equiv.Perm V) (i : V) :
    (∑ j, permEdge P i j) = 2 := by
  rw [show (∑ j, permEdge P i j) =
      (∑ j, if P i = j then 1 else 0) + (∑ j, if P j = i then 1 else 0) by
        simp [permEdge, sum_add_distrib]]
  have hin : (∑ j, if P j = i then 1 else 0) = 1 := by
    calc
      (∑ j, if P j = i then 1 else 0) =
          ∑ j, if j = i then 1 else 0 :=
        Fintype.sum_equiv P _ _ (fun _ => rfl)
      _ = 1 := by simp
  rw [hin]
  simp

omit [Fintype V] in
theorem permEdge_comm (P : Equiv.Perm V) (i j : V) :
    permEdge P i j = permEdge P j i := by simp only [permEdge,Nat.add_comm]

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

/-- The arcs of the tour form one permutation cycle. -/
theorem tour_cycle_arcs (ht : IsTour r l) :
    ∃ p : Equiv.Perm V, p.IsCycleOn Set.univ ∧
      (arcs r l r).toFinset = univ.image (fun u => (u,p u)) := by
  obtain ⟨p,hp,hc,_⟩ := exists_perm_of_isTour r l ht
  refine ⟨p,?_,?_⟩
  · refine ⟨⟨Set.mapsTo_univ _ _,p.injective.injOn,?_⟩,?_⟩
    · intro x _
      obtain ⟨i,hi⟩ := p.surjective x
      exact ⟨i,Set.mem_univ _,hi⟩
    intro x _ y _
    classical
    have he := hc (fun u => decide (p.SameCycle x u))
      (fun i => by simp only [sameCycle_apply_right]) x y
    simpa [SameCycle.rfl] using he
  · ext ⟨u,v⟩
    simp [hp]

/-- One Hamiltonian permutation represents the edge counts of the specified tour. -/
theorem cycle_of_tour (ht : IsTour r l) :
    ∃ p : Equiv.Perm V, p.IsCycleOn Set.univ ∧
      ∀ i j, pathEdgeCount i j r l r = permEdge p i j := by
  obtain ⟨p,hp,hg⟩ := tour_cycle_arcs ht
  exact ⟨p,hp,graph_count p ht hg⟩

theorem point_iff_cycle (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ} :
    x ∈ TourHull.points r ↔ ∃ p : Equiv.Perm V, p.IsCycleOn Set.univ ∧
      ∀ i j, x i j = (permEdge p i j : ℝ) := by
  constructor
  · intro hx
    obtain ⟨t,ht,hcost⟩ := hx.2.2
    obtain ⟨p,hp,hcount⟩ := cycle_of_tour ht
    refine ⟨p,hp,fun i j => ?_⟩
    rw [← hcount, pathEdgeCount_cast,← hcost _ (edgeInd_symm _ _)]
    exact (CutObjectives.objective_edge_value hx.1.symm i j).symm
  rintro ⟨p,hp,h⟩
  obtain ⟨t,ht,hg⟩ := tour_of_cycle p hp r
  have he : x = tourEdge r t := by
    funext i j
    rw [h,tourEdge_eq_count,graph_count p ht hg]
    rfl
  rw [he]
  exact tourEdge_mem_points hn ht

#print axioms point_iff_cycle

/-- The packing problem reduces to the connectivity of each permutation. -/
theorem packed_iff_cycles {q : ℕ} {m : V → V → V → ℕ} :
    Packed r q m ↔ ∃ p : Fin (3*q) → Equiv.Perm V, (∀ s, (p s).IsCycleOn Set.univ) ∧
      ∀ i j, (∑ s, permEdge (p s) i j) =
        ∑ l, m i j l := by
  constructor
  · rintro ⟨t,ht,hcount⟩
    choose p hp hc using fun s => cycle_of_tour (ht s)
    refine ⟨p,hp,fun i j => ?_⟩
    rw [← hcount]
    exact sum_congr rfl fun s _ => (hc s i j).symm
  rintro ⟨p,hp,hcount⟩
  choose t ht hgraph using fun s => tour_of_cycle (p s) (hp s) r
  refine ⟨t,ht,fun i j => ?_⟩
  rw [← hcount]
  exact sum_congr rfl fun s _ => graph_count (p s) (ht s) (hgraph s) i j

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq V] [DecidableEq I] [Fintype I] in
theorem cycle_relabel {P : Equiv.Perm V} (hP : P.IsCycleOn Set.univ) (e : V ≃ I) :
    (e.permCongr P).IsCycleOn Set.univ := by
  let Q := e.permCongr P
  have he : Function.Semiconj e P Q := fun i => by simp [Q,Equiv.permCongr_apply]
  refine ⟨⟨Set.mapsTo_univ Q _,Q.injective.injOn,?_⟩,?_⟩
  · intro z _
    obtain ⟨x,hx⟩ := Q.surjective z
    exact ⟨x,Set.mem_univ x,hx⟩
  intro x _ y _
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  obtain ⟨n,hn⟩ := (hP.2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
  refine ⟨(n : ℤ),?_⟩
  rw [zpow_natCast,Equiv.Perm.coe_pow,← he.iterate_right n a,← Equiv.Perm.coe_pow,hn]

omit [Fintype V] [Fintype I] in
theorem permEdge_relabel (P : Equiv.Perm V) (e : V ≃ I) (a b : V) :
    permEdge (e.permCongr P) (e a) (e b) = permEdge P a b := by
  simp [permEdge,Equiv.permCongr_apply]

#print axioms packed_iff_cycles

end
end FractionalCuts
