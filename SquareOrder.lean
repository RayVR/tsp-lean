import TwoExits
import DirectedEuler
import RailPoint

/-!
# Order the arcs of the squares in one circuit

At each square the given permutation p lists the two incoming arcs.
Each arc starts at its own first coordinate. An Euler circuit in
reverse order pairs each outgoing arc with one incoming arc.
-/

namespace RailBridge

open Finset RailMixture DirectedGap

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (p : Equiv.Perm (V × Bool))

private theorem reverse_spanning (h2 : TwoExits (fun i => (p.symm i).1)) :
    Spanning (fun i => ((p.symm i).1, i.1)) (fun _ => 1) := by
  constructor
  · intro x
    simp only [flux, Nat.cast_one, one_mul, sum_sub_distrib]
    rw [Equiv.sum_comp p.symm (fun i => if x i.1 then (1 : ℤ) else 0)]
    exact sub_self _
  · intro g hg
    obtain ⟨u,v,hne⟩ := hg
    let T := univ.filter fun x => g x = g u
    have hpr : T ≠ univ := by
      intro he
      exact hne (mem_filter.mp (he.symm ▸ mem_univ v : v ∈ T)).2.symm
    have hh : T.Nonempty := ⟨u, by simp [T]⟩
    obtain ⟨i,hi,hi',_⟩ := h2 T hh hpr (u,false)
    obtain ⟨j,hj,hj',hne'⟩ := h2 T hh hpr i
    have diff (i : V × Bool) (h : i.1 ∈ T) (h' : (p.symm i).1 ∉ T) :
        g (p.symm i).1 ≠ g i.1 :=
      fun he => h' (mem_filter.mpr ⟨mem_univ _, he.trans (mem_filter.mp h).2⟩)
    unfold variation
    refine le_trans ?_ (sum_le_sum_of_subset
      (subset_univ ({j,i} : Finset (V × Bool))))
    simp [hne',diff i hi hi',diff j hj hj']

theorem square_order [Nonempty V] (h2 : TwoExits (fun i => (p.symm i).1)) :
    ∃ a : Equiv.Perm (V × Bool), (∀ i, (a.symm i).1 = (p.symm i).1) ∧
      ∀ g : V × Bool → Bool, PathSubtour.Nonconstant g →
        ∃ i, g i = true ∧ g (a i) = false := by
  obtain ⟨a,ha,hc⟩ := directed_euler _ (reverse_spanning p h2)
  refine ⟨a,fun i => ?_,?_⟩
  · exact (show (a.symm i).1 = (p.symm (a (a.symm i))).1 from (ha (a.symm i)).symm).trans
      (by rw [a.apply_symm_apply])
  intro g hg
  by_contra! h
  let w := fun i => if g i then (1 : ℕ) else 0
  have heq : (∑ i, w i) = ∑ i, w (a i) := (Equiv.sum_comp a w).symm
  have hl (i) (_ : i ∈ univ) : w i ≤ w (a i) := by
    by_cases hi : g i
    · simp [w, hi, h i hi]
    · simp [w, hi]
  obtain ⟨u,v,hne⟩ := hg
  apply hne
  apply hc
  intro i
  have hw := (sum_eq_sum_iff_of_le hl).mp heq i (mem_univ _)
  by_contra hne
  cases hi : g i <;> cases hj : g (a i) <;> simp [hi,hj,w] at hw hne

#print axioms square_order

end
end RailBridge
