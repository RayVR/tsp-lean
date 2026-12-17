import LayerCycle
import DirectedSystems
import DirectedProjection
import FiberCycle
import DirectedEuler

/-!
The vertices are copies of the arcs of an Eulerian multigraph.
The source of each arc gives the initial city.
An active layer moves each copy to the destination city.
All other layers keep each copy in the same city.
-/

namespace DirectedGap
open Finset

variable {E V : Type} [Fintype E] [Fintype V] {L D : ℕ}

theorem rotations [Nonempty E] (g : E → V × V) (hs : Spanning g (fun _ => 1)) :
    ∃ σ π : Equiv.Perm E,
      (∀ e, (g (σ e)).1 = (g e).1) ∧
      (∀ e, (g (π e)).1 = (g e).2) ∧
      (∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, (g e).1 = (g f).1 → x e = x f) ∧
      (∀ x : E → Bool, (∀ e, x (σ (π e)) = x e) → ∀ e f, x e = x f) := by
  obtain ⟨σ,hσ,hfib⟩ := exists_fiber_cycle fun e => (g e).1
  obtain ⟨τ,hτ,hconn⟩ := directed_euler g hs
  refine ⟨σ,σ⁻¹ * τ,hσ,?_,hfib,?_⟩
  · intro e
    exact (hσ ((σ⁻¹ * τ) e)).symm.trans (by simpa using hτ e)
  · intro x h
    exact hconn x (by simpa using h)

private theorem invariant_of_lt [DecidableEq E] (R : E → E)
    (hR : Function.Bijective R) (x : E → Bool) (h : outMass x (hit R) < 1) :
    ∀ e, x (R e) = x e := by
  rw [outMass_hit] at h
  let w : E → ℝ := fun e => if x e then 1 else 0
  have hle (e : E) : w e ≤ w (R e) := by
    have ht := single_le_sum (s := univ) (f := fun u =>
      if x u = true ∧ x (R u) = false then (1:ℝ) else 0)
      (fun _ _ => by dsimp; split <;> norm_num) (mem_univ e)
    have he := ht.trans_lt h
    cases hx : x e <;> cases hy : x (R e) <;> simp [hx,hy,w] at he ⊢
  have hsum : ∑ e, w e = ∑ e, w (R e) :=
    (Fintype.sum_bijective R hR _ _ fun _ => rfl).symm
  intro e
  have he := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => hle i)).mp hsum
    e (mem_univ e)
  cases hx : x e <;> cases hy : x (R e) <;> simp [hx,hy,w] at he ⊢

variable [NeZero L] [DecidableEq E]

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem layer_city (g : E → V × V) (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (S : Finset (Fin L)) (e : E) (j : Fin L) :
    (g (layered σ π S (e,j)).1).1 = if j ∈ S then (g e).2 else (g e).1 := by
  by_cases hj : j ∈ S <;> by_cases h : j+1 = 0 <;> simp [layered,hσ,hπ,hj,h]

omit [Fintype V] in
theorem layer_cost (g : E → V × V) (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hL : 2 ≤ L) (c : V → V → ℝ) (h0 : ∀ v, c v v = 0) (M : ℝ)
    (S : Finset (Fin L)) :
    ∑ u, DirectedProjection.cost (fun z : E × Fin L => (g z.1).1) c M u (layered σ π S u) =
      (S.card : ℝ) * (M * ∑ e, c (g e).1 (g e).2) + Fintype.card (E × Fin L) := by
  have hne (u : E × Fin L) : u ≠ layered σ π S u :=
    (layered_ne_self hL σ π S u).symm
  simp only [DirectedProjection.cost, hne, ↓reduceIte, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type_right]
  congr 1
  calc
    _ = ∑ j : Fin L, if j ∈ S then M * ∑ e, c (g e).1 (g e).2 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S <;> simp [layer_city g σ π hσ hπ,hj,h0,mul_sum]
    _ = _ := by simp [← sum_filter]

omit [Fintype V] in
/-- Each cut gives a unit bound on all selected permutations or a cut of the base graph. -/
theorem layer_cuts (g : E → V × V)
    (hs : Function.Surjective fun e => (g e).1)
    (hc : ∀ x : V → Bool, (∃ u v, x u ≠ x v) →
      (D:ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0)
    (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1) (hπ : ∀ e, (g (π e)).1 = (g e).2)
    (hfib : ∀ x : E → Bool, (∀ e, x (σ e) = x e) → ∀ e f, (g e).1 = (g f).1 → x e = x f)
    (hconn : ∀ x : E → Bool, (∀ e, x (σ (π e)) = x e) → ∀ e f, x e = x f)
    (x : E × Fin L → Bool) (hx : ∃ u v, x u ≠ x v) :
    (∀ S : Finset (Fin L), S = ∅ ∨ π ^ S.card = π →
       1 ≤ outMass x (hit (layered σ π S))) ∨
    ∀ S : Finset (Fin L), (D:ℝ) * S.card ≤ outMass x (hit (layered σ π S)) := by
  by_cases h : 1 ≤ outMass x (hit (layered σ π ∅))
  · left
    rintro S (rfl|he)
    · exact h
    · by_contra! hsmall
      obtain ⟨h0,h1⟩ := layered_invariant σ π S x
        (invariant_of_lt _ (layered_bijective σ π S) x hsmall)
      rw [he] at h0
      obtain ⟨u,v,huv⟩ := hx
      exact huv (h1 (hconn (fun e => x (e,0)) h0) u v)
  right
  have hi := invariant_of_lt _ (layered_bijective σ π ∅) x (not_le.mp h)
  have h0 := (layered_invariant σ π ∅ x hi).1
  simp only [card_empty,pow_zero,Equiv.Perm.one_apply] at h0
  choose rep hrep using hs
  let y := fun v => x (rep v,0)
  have hy (e : E) (j : Fin L) : x (e,j) = y (g e).1 := by
    rw [layered_invariant_empty σ π x hi]
    exact hfib (fun a => x (a,0)) h0 e _ (hrep _).symm
  have hv : ∃ a b, y a ≠ y b := by
    obtain ⟨⟨e,i⟩,⟨f,j⟩,hef⟩ := hx
    exact ⟨(g e).1,(g f).1,by rwa [← hy e i,← hy f j]⟩
  intro S
  rw [outMass_hit, Fintype.sum_prod_type_right]
  calc
    _ = ∑ j : Fin L, if j ∈ S then (D:ℝ) else 0 := by simp [← sum_filter,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [if_pos hj]
        refine (hc y hv).trans (le_of_eq ?_)
        refine sum_congr rfl fun e _ => ?_
        have hz (z : E × Fin L) : x z = y (g z.1).1 := hy z.1 z.2
        rw [hy e j,hz (layered σ π S (e,j)),layer_city g σ π hσ hπ,if_pos hj]
      · rw [if_neg hj]
        exact sum_nonneg fun _ _ => by split <;> norm_num

#print axioms rotations
#print axioms layer_cost
#print axioms layer_cuts

end DirectedGap
