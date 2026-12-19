import PentBase

/-!
# Colors on the expanded graph

The two new unit edges get the colors at positions one and three.
Each link with different colors lies in one of the three new triangles.
Each such triangle is on the root side of each selected shore.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V ⊕ Fin 4 → Bool} {M : I → Bool}
variable [Fintype I] [DecidableEq I] [Fintype T]

variable (h : OnePentagon v t p x)
    (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a)
    (st : State (squares v) (expand p x) a D M) (z : Bool)
    (f : V → Bool) (hf : ∀ u w, 0 < walk L t D M z u w → f u = f w)

include h hy st hf in
theorem square_walk_colors (u w : V ⊕ Fin 4) (he : 0 < L.walk D M z u w) :
    extend p f u = extend p f w := by
  rcases u with u | i <;> rcases w with w | j
  · apply hf
    unfold walk
    omega
  · rw [walk_inr h hy L st] at he
    contradiction
  · rw [L.walk_symm hy.toFrame z st,walk_inr h hy L st] at he
    contradiction
  have hi : (Sum.inr i : V ⊕ Fin 4) ∉ Set.range (squares v) := by simp [squares,Set.mem_range]
  rw [L.walk_outside z D M _ hi] at he
  have hc : (i.val < 2 ↔ j.val < 2) := by
    have hcnt : 2 ≤ inner i j := by
      split at he
      · rename_i hu
        change 1 ≤ (inner i j : ℝ) / 2 at hu
        exact_mod_cast (show (2 : ℝ) ≤ inner i j by linarith)
      contradiction
    exact (show ∀ r s : Fin 4, 2 ≤ inner r s → (r.val < 2 ↔ s.val < 2) by decide) i j hcnt
  simp [extend,hc]

include hy in
omit [Fintype T] in
theorem branch_away (hr : L.root = .inl (p 2)) (l : I) (i j : Fin 3) :
    L.shore l (branch p i j) = false := by
  have he (b q r : Fin 3) : L.shore l (branch p b q) = L.shore l (branch p b r) := by
    by_cases hqr : q = r
    · rw [hqr]
    exact (L.rows l).1 _ _ (hy.triangle_link (.inr b) hqr)
  have h₁ : L.shore l (.inr 0) = L.shore l (.inr 1) := by
    apply (L.rows l).1
    left
    change (1 : ℝ) ≤ ((2 : ℕ) : ℝ) / 2
    norm_num
  have h₂ : L.shore l (.inr 2) = L.shore l (.inr 3) := by
    apply (L.rows l).1
    left
    change (1 : ℝ) ≤ ((2 : ℕ) : ℝ) / 2
    norm_num
  have h₀ : L.shore l (branch p 1 1) = false := by
    simpa [hr,branch] using L.away l
  fin_cases i
  · exact (he 0 j 2).trans (h₁.trans ((he 1 0 1).trans h₀))
  · exact (he 1 j 1).trans h₀
  · exact (he 2 j 0).trans (h₂.symm.trans ((he 1 2 1).trans h₀))

include h hy st hf in
theorem original_colors (i : T) (j k : Fin 3) : f (t (i,j)) = f (t (i,k)) := by
  apply (original_tri hy st).constant h.unique f _ i j k
  intro u w hw
  apply hf
  unfold walk
  omega

include h hy st hf in
theorem link_colors {u w : V ⊕ Fin 4} (he : Link (squares v) (expand p x) u w)
    (hne : extend p f u ≠ extend p f w) :
    expand p x u w < 1 ∧ ∃ i j k, u = branch p i j ∧ w = branch p i k := by
  have hu : expand p x u w < 1 := by
    by_contra! hh
    apply hne
    apply square_walk_colors h hy L st z f hf
    rw [L.walk_unit hy.toFrame z D M u w hh]
    omega
  refine ⟨hu,?_⟩
  obtain ⟨hp,ho⟩ := he.resolve_left (not_le_of_gt hu)
  rcases hy.support u w hp hu with ⟨i,j,hij⟩ | ⟨i,j,k,_,rfl,rfl⟩
  · exact (ho i j (hij.imp_right fun h => And.symm h)).elim
  cases i with
  | inl i => exact (hne (original_colors h hy L st z f hf i j k)).elim
  | inr i => exact ⟨i,j,k,rfl,rfl⟩

#print axioms square_walk_colors
#print axioms branch_away
#print axioms original_colors
#print axioms link_colors

end SquareAxes.Pent
