import MixedTriangles
import MixedAxes
import SquareStates

/-!
# Triangle bits in mixed points

The intrinsic triangle condition equals the finite triangle state.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V → Bool} {M : I → Bool}

/- A half edge on no square belongs to one directed triangle edge. -/
omit [Fintype T] in
theorem Mixed.link (h : Mixed v t x) {u w : V} (hu : u ∉ Set.range v)
    (he : x u w = 1 / 2) :
    ∃ i p q, p ≠ q ∧ u = t (i,p) ∧ w = t (i,q) := by
  have hp : 0 < x u w := by rw [he]; norm_num
  have hl : x u w < 1 := by rw [he]; norm_num
  rcases h.support u w hp hl with hs | ht
  · rcases hs with ⟨i,p,⟨hui,-⟩ | ⟨hui,-⟩⟩
    · exact (hu ⟨_,hui.symm⟩).elim
    · exact (hu ⟨_,hui.symm⟩).elim
  exact ht

/-- The intrinsic state condition gives one selected vertex in each triangle. -/
theorem State.tri (st : State v x a D M) (h : Mixed v t x) : TriState t D := by
  intro i
  have hu : t (i,0) ∉ Set.range v := by
    rintro ⟨p,hp⟩
    exact h.apart p (i,0) hp
  have h12 : t (i,1) ≠ t (i,2) := h.unique.ne (by simp)
  have hs := st.triple (t (i,0)) (t (i,1)) (t (i,2)) hu
    (h.tri i 0 1 (by decide)) (h.tri i 0 2 (by decide)) h12
  simpa [TriState, Fin.sum_univ_three] using hs

/-- The two square conditions and the triangle state give an intrinsic state. -/
theorem Mixed.state (h : Mixed v t x)
    (hu : ∀ u w, 1 ≤ x u w → D u = D w)
    (hc : ∀ i s, bit (M i) + bit (D (tip v a i s false)) +
      bit (D (tip v a i s true)) = 1)
    (ht : TriState t D) : State v x a D M := by
  refine ⟨hu,hc,?_⟩
  intro u w z huv huw huz hwz
  obtain ⟨i,p,q,hpq,rfl,rfl⟩ := h.link huv huw
  obtain ⟨j,r,s,hrs,hur,huz⟩ := h.link huv huz
  have hijp : (i,p) = (j,r) := h.unique hur
  have hij : i = j := congrArg Prod.fst hijp
  have hpr : p = r := congrArg Prod.snd hijp
  subst j
  subst r
  have hqs : q ≠ s := by
    intro hqs
    subst s
    exact hwz huz.symm
  have hstate := ht i
  rw [Fin.sum_univ_three] at hstate
  fin_cases p <;> fin_cases q <;> fin_cases s <;> simp_all <;> omega

#print axioms Mixed.link
#print axioms State.tri
#print axioms Mixed.state

end
end SquareAxes
