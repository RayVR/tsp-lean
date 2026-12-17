import MatchingSupport
import EvenOrbit

/-!
# Extreme points without a tight nontrivial odd cut

The support contains a permutation. At an extreme point the permutation
and its transpose sum to the full matrix. Each cycle has even length.
An odd cycle would have a cut of weight zero. A choice of edges in each
cycle gives a perfect matching with the same support constraint.
-/

namespace OddMatching
open Finset FractionalCuts
noncomputable section

theorem strict_atom {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (he : x ∈ Set.extremePoints ℝ {z | Point z})
    (hc : ∀ S : Finset V, Odd S.card → cutWeight x S = 2 → S.card = 1 ∨ Sᶜ.card = 1) :
    Atom x := by
  have hx : Point x := he.1
  obtain ⟨σ,hσ⟩ := hx.support_perm
  let y := fun i j => (if σ i = j then (1:ℝ) else 0) + if σ j = i then 1 else 0
  have hz (a b : V) (h : x a b = 0) : σ a ≠ b ∧ σ b ≠ a := by
    constructor
    · rintro rfl
      exact (hσ a).ne' h
    · rintro rfl
      exact (hσ b).ne' ((hx.symm _ _).trans h)
  have hy : y = x := by
    apply rigid_support he hc y (fun _ _ => add_comm _ _)
    · intro i
      simp only [y,sum_add_distrib]
      have h (j : V) : σ j = i ↔ j = σ.symm i := σ.apply_eq_iff_eq_symm_apply
      norm_num [h]
    · intro i j h
      simp [y,(hz i j h).1,(hz i j h).2]
  have hperm (S : Finset V) (hs : ∀ a, a ∈ S ↔ σ a ∈ S) : Even S.card := by
    by_contra hodd
    have hn := hx.odd S (Nat.not_even_iff_odd.mp hodd)
    have hcut : cutWeight y S = 0 := by
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      have h1 : σ a ≠ b := fun e => mem_compl.mp hb (e ▸ (hs a).mp ha)
      have h2 : σ b ≠ a := fun e => mem_compl.mp hb ((hs b).mpr (e.symm ▸ ha))
      simp [y,h1,h2]
    rw [hy] at hcut
    linarith
  obtain ⟨f,hf,_,hadj⟩ := even_orbit_mate σ hperm
  let m := fun a b => if f a = b then (2 : ℝ) else 0
  have hm : m = x := by
    apply rigid_support he hc m
    · intro a b
      have h : f a = b ↔ f b = a :=
        ⟨by rintro rfl; exact hf _,by rintro rfl; exact hf _⟩
      simp [m,h]
    · intro a
      simp [m]
    · intro a b h
      apply if_neg
      rintro rfl
      exact (hadj a).elim (fun h' => (hz _ _ h).1 h'.symm) (hz _ _ h).2
  refine ⟨hx.symm,hx.diag,hx.row,?_⟩
  intro a b
  rw [← hm]
  unfold m
  split <;> simp

#print axioms strict_atom
end
end OddMatching
