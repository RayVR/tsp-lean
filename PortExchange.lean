import PortOrder
import Mathlib.Algebra.BigOperators.Fin

/-!
# Changes to the two visits at one vertex

Minimize the number of stars with a link across a fixed shore.
The pairs must preserve the components of the incidence graph.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}
variable [DecidableEq I] {p q : I → Fin 4 → V}

def changeRow (q : I → Fin 4 → V) (i : I) (σ : Equiv.Perm (Fin 4)) : I → Fin 4 → V :=
  Function.update q i (q i ∘ σ)

@[simp]
theorem change_here (i : I) (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    changeRow q i σ i j = q i (σ j) := by
  simp [changeRow]

@[simp]
theorem change_other (i : I) (σ : Equiv.Perm (Fin 4)) {k : I} (h : k ≠ i) :
    changeRow q i σ k = q k := by
  simp [changeRow, h]

theorem change_order (q : I → Fin 4 → V) (i : I) (σ : Equiv.Perm (Fin 4)) :
    Reorders q (changeRow q i σ) := by
  intro k
  by_cases h : k = i
  · subst k
    exact ⟨σ, change_here i σ⟩
  · exact ⟨Equiv.refl _, fun j => by simp [h]⟩

omit [DecidableEq I] in
theorem Reorders.whole {J : Type} {h : V → J} (hr : Reorders p q) (hp : Whole p h) :
    Whole q h := by
  intro i j k
  obtain ⟨σ, hσ⟩ := hr i
  rw [hσ, hσ]
  exact hp i _ _

theorem preserve_change (hq : Preserves q) (i : I) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ f : V → Bool, Follows (changeRow q i σ) f f →
      f (q i 0) = f (q i 1) ∧ f (q i 2) = f (q i 3)) :
    Preserves (changeRow q i σ) := by
  intro f hf
  refine (change_order q i σ).whole (hq f fun k => ?_)
  by_cases h : k = i
  · subst k
    exact hc f hf
  · simpa [h] using hf k

def flipVisits : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

theorem flip_preserves (hq : Preserves q) (i : I) :
    Preserves (changeRow q i flipVisits) := by
  apply preserve_change hq
  intro f hf
  simpa [flipVisits, Equiv.swap_apply_def, and_comm] using hf i

variable [Fintype I]
def crossings (q : I → Fin 4 → V) (s : V → ℤ) : Finset I :=
  univ.filter fun i => s (q i 0) ≠ s (q i 1) ∨ s (q i 2) ≠ s (q i 3)

theorem flip_crossings (q : I → Fin 4 → V) (s : V → ℤ) (i : I) :
    crossings (changeRow q i flipVisits) s = crossings q s := by
  ext j
  by_cases h : j = i
  · subst j
    simp [crossings, flipVisits, Equiv.swap_apply_def, or_comm]
  · simp [crossings, h]

theorem fewer_crossings {s : V → ℤ} {i : I} (he : s (q i 0) ≠ s (q i 1))
    (σ : Equiv.Perm (Fin 4))
    (h₁ : s (q i (σ 0)) = s (q i (σ 1)))
    (h₂ : s (q i (σ 2)) = s (q i (σ 3))) :
    (crossings (changeRow q i σ) s).card < (crossings q s).card := by
  apply card_lt_card
  constructor
  · intro k hk
    by_cases h : k = i
    · subst k
      simp [crossings, h₁, h₂] at hk
    · simpa [crossings, h] using hk
  · intro h
    have hi : i ∈ crossings q s := by simp [crossings, he]
    have := h hi
    simp [crossings, h₁, h₂] at this

/-- One of the minimizing arrangements has a red link across the shore. -/
theorem minimum_crossing [Fintype V] (p : I → Fin 4 → V)
    (h : ∃ q, Reorders p q ∧ Preserves q)
    (s : V → ℤ) (hs : ¬ Whole p s) :
    ∃ q i, Reorders p q ∧ Preserves q ∧ s (q i 0) ≠ s (q i 1) ∧
      ∀ t, Reorders q t → Preserves t → (crossings q s).card ≤ (crossings t s).card := by
  classical
  let C := univ.filter fun q => Reorders p q ∧ Preserves q
  have hC : C.Nonempty := by simpa [C, Finset.Nonempty] using h
  obtain ⟨q, hq, hmin⟩ := exists_min_image C (fun q => (crossings q s).card) hC
  obtain ⟨hr, hp⟩ := (mem_filter.mp hq).2
  have hbad : ¬ Follows q s s := by
    intro hh
    apply hs
    apply hr.symm.whole
    intro i j k
    let f := fun v => decide (s v = s (q i k))
    have hff : Follows q f f := by
      intro x
      simp [f, (hh x).1, (hh x).2]
    have he := hp f hff i j k
    simpa [f] using he
  simp only [Follows, not_forall, not_and] at hbad
  obtain ⟨i, hi⟩ := hbad
  by_cases he : s (q i 0) = s (q i 1)
  · have hf := hr.trans (change_order q i flipVisits)
    refine ⟨_, i, hf, flip_preserves hp i, ?_, ?_⟩
    · simpa [flipVisits, Equiv.swap_apply_def] using hi he
    · intro t ht ht'
      rw [flip_crossings]
      exact hmin _ (mem_filter.mpr ⟨mem_univ _, hf.trans ht, ht'⟩)
  · exact ⟨q, i, hr, hp, he, fun t ht ht' =>
      hmin _ (mem_filter.mpr ⟨mem_univ _, hr.trans ht, ht'⟩)⟩

#print axioms minimum_crossing

end RailBridge.Uniform.FourPorts

/-!
# Paired labels on four endpoints

At each star `k ≠ i`, the two ends of each link have equal `(d, h)` labels.
The sum of the endpoint values of each `ZMod 2` function on `V` is zero.
At `i`, let the first link have different `d` values at its ends.
The second link has the same two `(d, h)` labels as the first.
-/

namespace RailBridge.Uniform
open Finset
variable {V I D : Type} [Fintype I]

private lemma tip_label_match (p : I → Fin 4 → V)
    (he : ∀ f : V → ZMod 2, ∑ k, ∑ j, f (p k j) = 0)
    (i : I) (d : V → D) (h : V → Bool)
    (hd : ∀ k, k ≠ i → d (p k 0) = d (p k 1) ∧ d (p k 2) = d (p k 3))
    (hh : ∀ k, k ≠ i → h (p k 0) = h (p k 1) ∧ h (p k 2) = h (p k 3))
    {c : D × Bool}
    (h01 : (d (p i 0), h (p i 0)) = c ∧ (d (p i 1), h (p i 1)) ≠ c ∨
           (d (p i 0), h (p i 0)) ≠ c ∧ (d (p i 1), h (p i 1)) = c) :
    (d (p i 2), h (p i 2)) = c ∨ (d (p i 3), h (p i 3)) = c := by
  classical
  let f : V → ZMod 2 := fun v => if (d v, h v) = c then 1 else 0
  have hsum := he f
  rw [Finset.sum_eq_single i] at hsum
  · rw [Fin.sum_univ_four] at hsum
    by_contra hnone
    push_neg at hnone
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [f, h0, h1, hnone.1, hnone.2] at hsum
  · intro k _ hki
    rw [Fin.sum_univ_four]
    have h01' : f (p k 0) = f (p k 1) := by
      simp [f, (hd k hki).1, (hh k hki).1]
    have h23' : f (p k 2) = f (p k 3) := by
      simp [f, (hd k hki).2, (hh k hki).2]
    rw [h01', h23', add_assoc, zmod_two_double, zero_add, zmod_two_double]
  · intro hi
    exact (hi (mem_univ i)).elim

/-- The last star has the same two labels on each link. -/
theorem pair_balance (p : I → Fin 4 → V)
    (he : ∀ f : V → ZMod 2, ∑ i, ∑ j, f (p i j) = 0)
    (i : I) (d : V → D) (h : V → Bool)
    (hd : ∀ k, k ≠ i → d (p k 0) = d (p k 1) ∧ d (p k 2) = d (p k 3))
    (hh : ∀ k, k ≠ i → h (p k 0) = h (p k 1) ∧ h (p k 2) = h (p k 3))
    (hne : d (p i 0) ≠ d (p i 1)) :
    (d (p i 0) = d (p i 2) ∧ h (p i 0) = h (p i 2) ∧
     d (p i 1) = d (p i 3) ∧ h (p i 1) = h (p i 3)) ∨
    (d (p i 0) = d (p i 3) ∧ h (p i 0) = h (p i 3) ∧
     d (p i 1) = d (p i 2) ∧ h (p i 1) = h (p i 2)) := by
  have hlne : (d (p i 0), h (p i 0)) ≠ (d (p i 1), h (p i 1)) := fun heq =>
    hne (congrArg Prod.fst heq)
  have hm0 := tip_label_match p he i d h hd hh (Or.inl ⟨rfl, hlne.symm⟩)
  have hm1 := tip_label_match p he i d h hd hh (Or.inr ⟨hlne, rfl⟩)
  rcases hm0 with h20 | h30 <;> rcases hm1 with h21 | h31
  · exact (hlne (h20.symm.trans h21)).elim
  · rw [Prod.mk.injEq] at h20 h31
    exact Or.inl ⟨h20.1.symm, h20.2.symm, h31.1.symm, h31.2.symm⟩
  · rw [Prod.mk.injEq] at h30 h21
    exact Or.inr ⟨h30.1.symm, h30.2.symm, h21.1.symm, h21.2.symm⟩
  · exact (hlne (h30.symm.trans h31)).elim

#print axioms pair_balance

end RailBridge.Uniform
