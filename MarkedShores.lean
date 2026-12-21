import EvenPairing

/-!
# Cut submodularity on an edge subset

Replace each edge `e` that is not in `F` with a loop on `(g e).1`.
In the new graph, `border` of a vertex set `A` is equal to `F ∩ border g A`.
The theorem `border_submod` then gives the inequality for `F ∩ border g`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private def filterGraph (g : E → V × V) (F : Finset E) (e : E) : V × V :=
  if e ∈ F then g e else ((g e).1, (g e).1)

omit [Fintype V] in
private lemma border_filterGraph (g : E → V × V) (F : Finset E) (A : Finset V) :
    border (filterGraph g F) A = F ∩ border g A := by
  ext e
  by_cases he : e ∈ F <;> simp [filterGraph, mem_border, he]

omit [Fintype V] in
theorem core_submod (g : E → V × V) (F : Finset E) (S T : Finset V) :
    (F ∩ border g (S ∪ T)).card + (F ∩ border g (S ∩ T)).card ≤
      (F ∩ border g S).card + (F ∩ border g T).card := by
  simpa [border_filterGraph] using border_submod (filterGraph g F) S T

#print axioms core_submod

end RailBridge.Uniform

/-!
# Union and intersection of shores with zero mark sum

Each set in `A` has a mark sum equal to zero and four edges in `F ∩ border g`.
If `S ∩ T` is not empty, `S ∪ T` and `S ∩ T` have a mark sum equal to zero.
Thus, `S ∪ T` cannot be equal to `K`.
The theorem `core_submod` then shows that `S ∪ T` and `S ∩ T` each have four edges in `F ∩ border g`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma cut_ge_four {K : Finset V} {F : Finset E} {a : V → ℕ}
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    {U : Finset V} (hUne : U.Nonempty) (hUss : U ⊂ K) (hUa : ∑ v ∈ U, a v = 0) :
    4 ≤ (F ∩ border g U).card := by
  rcases hcut U hUne hUss with ⟨h4, _⟩ | h5 <;> omega

omit [Fintype V] in
theorem marked_shores (K : Finset V) (F : Finset E) (a : V → ℕ)
    (ha : 0 < ∑ v ∈ K, a v)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (A : Finset (Finset V))
    (hside : ∀ U : Finset V, U ∈ A ↔ U.Nonempty ∧ U ⊂ K ∧
      (F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) :
    ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty → S ∪ T ∈ A ∧ S ∩ T ∈ A := by
  intro S hS T hT hST
  obtain ⟨hSne, hSss, hSc, hSa⟩ := (hside S).mp hS
  obtain ⟨_, hTss, hTc, hTa⟩ := (hside T).mp hT
  have hsum : ∑ v ∈ S ∪ T, a v + ∑ v ∈ S ∩ T, a v = 0 := by
    rw [sum_union_inter, hSa, hTa]
  have hUa : ∑ v ∈ S ∪ T, a v = 0 := by omega
  have hIa : ∑ v ∈ S ∩ T, a v = 0 := by omega
  have hUne : (S ∪ T).Nonempty := hSne.mono subset_union_left
  have hUss : S ∪ T ⊂ K := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hSss.subset hTss.subset, ?_⟩
    intro hEq
    rw [hEq] at hUa
    omega
  have hIss : S ∩ T ⊂ K := Finset.ssubset_of_subset_of_ssubset inter_subset_left hSss
  have hUge : 4 ≤ (F ∩ border g (S ∪ T)).card := cut_ge_four hcut hUne hUss hUa
  have hIge : 4 ≤ (F ∩ border g (S ∩ T)).card := cut_ge_four hcut hST hIss hIa
  have hsub := core_submod g F S T
  exact ⟨(hside (S ∪ T)).mpr ⟨hUne, hUss, by omega, hUa⟩,
    (hside (S ∩ T)).mpr ⟨hST, hIss, by omega, hIa⟩⟩

#print axioms marked_shores

end RailBridge.Uniform
