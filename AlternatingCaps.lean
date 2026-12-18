import CyclicTour

/-!
# Cycles between two connected components

Keep each cap triangle on one shore. If a cut divides a cycle,
each edge of that cycle goes from one shore to the other.
The proof connects these cycles in an arbitrary order.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [Fintype I] in
/-- A change of shore repeats on four distinct edges. -/
theorem four_changes (C : Equiv.Perm I) (h2 : ∀ j, C (C j) ≠ j)
    (g : I → Bool) (halt : ∀ j, g j = g (C (C j)))
    (X : Finset I) (hstep : ∀ j, j ∈ X ↔ C j ∈ X)
    (u : I) (hx : u ∈ X) (hu' : g u ≠ g (C u)) : 4 ≤ X.card := by
  have hx₁ := (hstep u).mp hx
  have hx₂ := (hstep (C u)).mp hx₁
  have hx₃ := (hstep (C (C u))).mp hx₂
  have h₁ : u ≠ C u := fun h => hu' (congrArg g h)
  have h₂ : u ≠ C (C u) := Ne.symm (h2 u)
  have h₃ : u ≠ C (C (C u)) := fun h => hu' ((congrArg g h).trans (halt (C u)).symm)
  have h₄ : C u ≠ C (C u) := fun h => h₁ (C.injective h)
  have h₅ : C u ≠ C (C (C u)) := fun h => h₂ (C.injective h)
  have h₆ : C (C u) ≠ C (C (C u)) := fun h => h₄ (C.injective h)
  let F : Finset I := {u, C u, C (C u), C (C (C u))}
  have hf : F ⊆ X :=
    insert_subset hx (insert_subset hx₁ (insert_subset hx₂ (singleton_subset_iff.mpr hx₃)))
  have hn : F.card = 4 := by simp [F, h₁, h₂, h₃, h₄, h₅, h₆]
  exact hn.ge.trans (card_le_card hf)

theorem alternating_cover (C : Equiv.Perm (I × Bool))
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (h2 : ∀ j, C (C j) ≠ j)
    (halt : ∀ g : I → Bool, (∀ j ∈ trianglePorts C, g j.1 = g (C j).1) →
      ∀ j : I × Bool, g j.1 = g (C (C j)).1) :
    ∃ A, CoveredCaps C (trianglePorts C) A ∧
      Connected (fun j : I × Bool => (j.1, (C j).1)) A := by
  classical
  let T := trianglePorts C
  let sets := univ.filter (CoveredCaps C T)
  have hs : sets.Nonempty := ⟨T, mem_filter.mpr ⟨mem_univ _, .start⟩⟩
  obtain ⟨A, ha, hmax⟩ := exists_max_image sets Finset.card hs
  have hA := (mem_filter.mp ha).2
  refine ⟨A, hA, ?_⟩
  intro g hg i k
  by_contra hne
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (h4 g ⟨i, k, hne⟩))
  have hu' := (mem_filter.mp hu).2
  let X := univ.filter fun j : I × Bool =>
    ∀ f : I → Bool, (∀ e ∈ T, f e.1 = f (C e).1) →
      (f j.1 ≠ f (C j).1 ↔ f u.1 ≠ f (C u).1)
  have hx : u ∈ X := mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩
  have hstep (j : I × Bool) : j ∈ X ↔ C j ∈ X := by
    simp only [X, mem_filter, mem_univ, true_and]
    constructor
    · intro h f hf
      rw [← halt f hf j, ne_comm]
      exact h f hf
    · intro h f hf
      have h' := h f hf
      rw [← halt f hf j, ne_comm] at h'
      exact h'
  have hdiff (j) (hj : j ∈ X) : g j.1 ≠ g (C j).1 :=
    ((mem_filter.mp hj).2 g (fun e he => hg e (hA.subset he))).mpr hu'
  have hd : Disjoint A X := disjoint_left.mpr fun j h hj => hdiff j hj (hg j h)
  have hsize := four_changes C h2 (fun j => g j.1)
    (halt g (fun e he => hg e (hA.subset he))) X hstep u hx hu'
  have hnew : CoveredCaps C T (A ∪ X) := by
    refine .add hA X X hd hstep Subset.rfl hsize ?_
    intro f hf he j hj
    obtain ⟨e, he, hcross⟩ := he
    have ht := fun a (ha : a ∈ T) => hf a (hA.subset ha)
    exact ((mem_filter.mp hj).2 f ht).mpr (((mem_filter.mp he).2 f ht).mp hcross)
  have hn := hmax (A ∪ X) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
  rw [card_union_of_disjoint hd] at hn
  omega

/-- A cut that respects the triangles must divide all edges of each cap that it divides. -/
theorem alternating_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (h2 : ∀ j, C (C j) ≠ j)
    (halt : ∀ g : I → Bool, (∀ j ∈ trianglePorts C, g j.1 = g (C j).1) →
      ∀ j : I × Bool, g j.1 = g (C (C j)).1)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  obtain ⟨A, hA, hconn⟩ := alternating_cover C h4 h2 halt
  refine triangle_tour r L hcover hL C hC h4 A hA (fun _ => 0) (by simp) ?_ c hc h0 hn ht
  intro g hg he _
  obtain ⟨i, j, hij⟩ := hg
  exact (hij (hconn g he i j)).elim

#print axioms alternating_cover
#print axioms alternating_tour

end RailBridge
