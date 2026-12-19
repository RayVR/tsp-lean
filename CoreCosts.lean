import CoreExact

/-!
# Total edge load for a fixed number of walks

Three copies of the full core increase the total load on each edge by three.
This gives an upper bound at odd multiplicities and a lower bound at even ones.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] (R : Equiv.Perm (I × Bool))

/-- Feasible upper bounds on the total load of each edge for a list of n walks. -/
def edgeLoads (n : ℕ) : Set ℕ :=
  {c | ∃ f : Fin n → I × Bool → ℕ,
    (∀ j i, Even (∑ p ∈ LineCore.incident R i, f j p)) ∧
    (∀ j, Connected (fun p : I × Bool ↦ (p.1,(R p).1))
      (univ.filter fun p ↦ 0 < f j p)) ∧
    ∀ p, (∑ j, f j p) ≤ c}

theorem edgeLoads_mono {n b c : ℕ}
    (h : b ∈ edgeLoads R n) (hle : b ≤ c) : c ∈ edgeLoads R n := by
  obtain ⟨f,he,hc,hb⟩ := h
  exact ⟨f,he,hc,fun p => (hb p).trans hle⟩

theorem edgeLoads_add {n m b c : ℕ}
    (h : b ∈ edgeLoads R n) (h' : c ∈ edgeLoads R m) :
    b + c ∈ edgeLoads R (n + m) := by
  obtain ⟨f,he,hc,hb⟩ := h
  obtain ⟨f',he',hc',hb'⟩ := h'
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let a := fun j => Sum.elim f f' (e.symm j)
  have hl (j) : a (e (.inl j)) = f j := by simp [a]
  have hr (j) : a (e (.inr j)) = f' j := by simp [a]
  refine ⟨a,?_,?_,?_⟩
  · intro j i
    obtain ⟨j | j,rfl⟩ := e.surjective j
    · rw [hl]
      exact he j i
    rw [hr]
    exact he' j i
  · intro j
    obtain ⟨j | j,rfl⟩ := e.surjective j
    · simp only [hl]
      exact hc j
    simp only [hr]
    exact hc' j
  intro p
  rw [← e.sum_comp (fun j => a j p), Fintype.sum_sum_type]
  simp only [hl,hr]
  exact Nat.add_le_add (hb p) (hb' p)

theorem edgeLoads_full (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (n : ℕ) : n ∈ edgeLoads R n := by
  refine ⟨fun _ _ => 1,?_,?_,?_⟩
  · intro _ i
    simp [(LineCore.split hR i).2.2.2.2]; decide
  · intro _ g hg u v
    apply Classical.byContradiction
    intro h
    have hgt := h4 g ⟨u,v,h⟩
    obtain ⟨p,hp⟩ := card_pos.mp (show
        0 < (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card by omega)
    exact (mem_filter.mp hp).2 (hg p (by simp))
  intro p
  simp

/-- A missing odd count also forces a lower bound at the preceding even count.
One graph can thus give exact minima for a whole interval. -/
theorem sharp_edge_loads (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    {d : ℕ} (hd : Even d)
    (hs : ∀ k, CoreCover R k ↔ Even k ∨ d ≤ k)
    {k : ℕ} (hk : k < d) :
    IsLeast (edgeLoads R (3 * k)) (2 * k + k % 2) := by
  have step {t b : ℕ} (h : b ∈ edgeLoads R (3 * t)) :
      b + 3 ∈ edgeLoads R (3 * (t + 1)) := by
    rw [Nat.mul_succ]
    exact edgeLoads_add R h (edgeLoads_full R hR h4 3)
  have hd' := Nat.even_iff.mp hd
  by_cases he : Even k
  · have hk' := Nat.even_iff.mp he
    rw [hk', add_zero]
    refine ⟨(hs k).mpr (.inl he), ?_⟩
    intro b hb
    by_contra! hlt
    have hw : CoreCover R (k + 1) :=
      edgeLoads_mono R (step hb) (by omega : b + 3 ≤ 2 * (k + 1))
    have ho := (hs (k+1)).mp hw
    rw [Nat.even_iff] at ho
    omega
  rw [Nat.even_iff] at he
  have hs' : 2 * (k - 1) ∈ edgeLoads R (3 * (k - 1)) :=
    (hs _).mpr (.inl (Nat.even_iff.mpr (by omega)))
  constructor
  · have hw := step hs'
    rw [show k - 1 + 1 = k by omega,show 2 * (k - 1) + 3 = 2 * k + k % 2 by omega] at hw
    exact hw
  intro b hb
  by_contra! hlt
  have hw : CoreCover R k := edgeLoads_mono R hb (by omega : b ≤ 2 * k)
  exact he (Nat.even_iff.mp (((hs k).mp hw).resolve_right (not_le.mpr hk)))

#print axioms sharp_edge_loads

end RailBridge.Subdivision
