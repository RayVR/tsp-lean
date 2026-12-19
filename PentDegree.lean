import PentBase

/-!
# Even degrees of the pentagon walk

Each initial city has an even degree in the pentagon walk.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V ⊕ Fin 4 → Bool} {M : I → Bool}
variable [Fintype I] [DecidableEq I] [Fintype T]
theorem walk_even (h : OnePentagon v t p x)
    (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a) (st : State (squares v) (expand p x) a D M)
    (z : Bool) (u : V) : Even (∑ w, walk L t D M z u w) := by
  have hm : Even (∑ y : V ⊕ Fin 4, L.mixedWalk (triangles t p) D M z (.inl u) y) :=
    L.mixed_degree_even hy (by rw [Fintype.card_sum, Fintype.card_fin]; omega) st z (.inl u)
  have htri_inr : ∀ i : Fin 4,
      triWalk (triangles t p) D (.inl u) (.inr i) =
        triWalk (Function.uncurry (branch p)) D (.inl u) (.inr i) := by
    intro i
    unfold triWalk
    rw [Fintype.sum_sum_type]
    simp [triangles, Function.uncurry, edgeUse]
  have hsplit : (∑ y : V ⊕ Fin 4, L.mixedWalk (triangles t p) D M z (.inl u) y) =
      (∑ w, (L.walk D M z (.inl u) (.inl w) + triWalk t (D ∘ Sum.inl) u w)) +
        ∑ y : V ⊕ Fin 4, triWalk (Function.uncurry (branch p)) D (.inl u) y := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Selection.mixedWalk, tri_split, walk_inr h hy L st z u, htri_inr, zero_add,
      sum_add_distrib, add_assoc]
  have hwalk : (∑ w, walk L t D M z u w) =
      (∑ w, (L.walk D M z (.inl u) (.inl w) + triWalk t (D ∘ Sum.inl) u w)) +
        ∑ w, path p D u w := by
    simp only [walk, sum_add_distrib]
  have hdiff : Even ((∑ w, path p D u w) +
      ∑ y : V ⊕ Fin 4, triWalk (Function.uncurry (branch p)) D (.inl u) y) := by
    by_cases hu : ∃ i : Fin 5, u = p i
    · rcases hu with ⟨i, rfl⟩
      have hts : TriState (Function.uncurry (branch p)) D := fun k => st.tri hy (.inr k)
      have hinj : Function.Injective (Function.uncurry (branch p)) := by
        rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hq
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hy.unique (show triangles t p (.inr k₁, j₁) =
          triangles t p (.inr k₂, j₂) from hq))
        exact Prod.ext (Sum.inr.inj h1) h2
      have hmem : ∃ k j : Fin 3, branch p k j = .inl (p i) := by
        fin_cases i
        · exact ⟨0, 0, rfl⟩
        · exact ⟨0, 1, rfl⟩
        · exact ⟨1, 1, rfl⟩
        · exact ⟨2, 1, rfl⟩
        · exact ⟨2, 2, rfl⟩
      rcases hmem with ⟨k, j, hkj⟩
      have hrow : (∑ y : V ⊕ Fin 4, triWalk (Function.uncurry (branch p)) D (.inl (p i)) y) =
          1 + bit (D (.inl (p i))) := by
        rw [← hkj]
        exact hts.row hinj k j
      rw [hrow]
      exact (local_of_state hy st).path_even h.inj i
    · push_neg at hu
      have hout : (.inl u : V ⊕ Fin 4) ∉ Set.range (Function.uncurry (branch p)) := by
        rintro ⟨⟨k, j⟩, hkj⟩
        obtain ⟨i, hi⟩ := branch_eq_inl hkj
        exact hu i hi
      have hpoff : ∀ w, path p D u w = 0 := fun w =>
        path_off (fun i => by simp [hu i, hu (i + 1)]) D
      simp [triWalk_outside D hout, hpoff]
  rw [hsplit, Nat.even_iff] at hm
  rw [Nat.even_iff] at hdiff
  rw [hwalk, Nat.even_iff]
  omega

#print axioms walk_even

end SquareAxes.Pent
