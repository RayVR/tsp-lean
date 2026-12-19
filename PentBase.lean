import PentSums
import PentTreeMixed

/-!
# The walk on the initial cities

The square walk retains its unit edges.
The initial triangles keep their paths.
The new path on four sides of the pentagon replaces the three auxiliary triangles.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V ⊕ Fin 4 → Bool} {M : I → Bool}
variable [Fintype I] [DecidableEq I] [Fintype T]

omit [Fintype I] [DecidableEq I] in
theorem original_tri (hy : Mixed (squares v) (triangles t p) (expand p x))
    (st : State (squares v) (expand p x) a D M) : TriState t (D ∘ Sum.inl) :=
  fun i => st.tri hy (.inl i)

omit [Fintype I] [DecidableEq I] [Fintype T] in
theorem spoke_lt (h : OnePentagon v t p x) (u : V) (i : Fin 4) :
    expand p x (.inl u) (.inr i) < 1 := by
  have ha : u = p 0 → u ≠ p 1 := fun h₁ h₂ => (by decide : (0 : Fin 5) ≠ 1)
    (h.inj (h₁.symm.trans h₂))
  have hb : u = p 3 → u ≠ p 4 := fun h₁ h₂ => (by decide : (3 : Fin 5) ≠ 4)
    (h.inj (h₁.symm.trans h₂))
  fin_cases i <;> simp [expand,spoke] <;> split_ifs <;> norm_num <;> tauto

omit [Fintype T] in
theorem walk_inr (h : OnePentagon v t p x) (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a) (st : State (squares v) (expand p x) a D M)
    (z : Bool) (u : V) (i : Fin 4) :
    L.walk D M z (.inl u) (.inr i) = 0 := by
  have hi : (Sum.inr i : V ⊕ Fin 4) ∉ Set.range (squares v) := by simp [squares,Set.mem_range]
  rw [L.walk_symm hy.toFrame z st,L.walk_outside z D M _ hi,hy.feasible.symm]
  exact if_neg (not_le_of_gt (spoke_lt h u i))

theorem walk_symm (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a) (st : State (squares v) (expand p x) a D M)
    (z : Bool) (u w : V) : walk L t D M z u w = walk L t D M z w u := by
  simp only [walk,L.walk_symm hy.toFrame z st (.inl u) (.inl w),
    triWalk_symm t _ u w,path_symm p D u w]

theorem walk_zero (h : OnePentagon v t p x) (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a) (D : V ⊕ Fin 4 → Bool) (M : I → Bool)
    (z : Bool) (u : V) : walk L t D M z u u = 0 := by
  rw [walk,L.walk_zero hy.toFrame,triWalk_diag t _ h.unique,path_zero h.inj]

theorem walk_unit (h : OnePentagon v t p x) (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a) (D : V ⊕ Fin 4 → Bool) (M : I → Bool)
    (z : Bool) (u w : V) (hu : 1 ≤ x u w) : 0 < walk L t D M z u w := by
  rw [walk,L.walk_unit hy.toFrame z D M _ _ ((h.unit_iff u w).mpr hu)]
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem tri_split (t : T × Fin 3 → V) (p : Fin 5 → V) (D : V ⊕ Fin 4 → Bool)
    (u w : V) :
    triWalk (triangles t p) D (.inl u) (.inl w) =
      triWalk t (D ∘ Sum.inl) u w +
        triWalk (Function.uncurry (branch p)) D (.inl u) (.inl w) := by
  unfold triWalk
  rw [Fintype.sum_sum_type]
  simp [triangles, Function.uncurry, edgeUse]

#print axioms walk_inr
#print axioms walk_symm
#print axioms walk_zero
#print axioms walk_unit
#print axioms tri_split

end SquareAxes.Pent
