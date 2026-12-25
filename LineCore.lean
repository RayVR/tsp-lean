import RailWalkCover

/-!
# A split at each vertex of a cubic line graph

The labels are the edges of a cubic graph. The permutation cycles through
the three marks at each vertex. A core edge joins consecutive labels.
The two marks of a label partition its four incidences into pairs.
-/

namespace RailBridge.Subdivision.LineCore

open Finset

noncomputable section

variable {I : Type} [DecidableEq I] {R : Equiv.Perm (I × Bool)}

def side (R : Equiv.Perm (I × Bool)) (p : I × Bool) : Finset (I × Bool) :=
  {p, R.symm p}

variable (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)

theorem mem_side (p e : I × Bool) : e ∈ side R p ↔ e = p ∨ R e = p := by
  simp only [side, mem_insert, mem_singleton, Equiv.eq_symm_apply]

omit [DecidableEq I] in
include hR in
private theorem first_ne_prev (p : I × Bool) : p ≠ R.symm p := by
  rw [Ne, Equiv.eq_symm_apply]
  exact fun he => hR p (congrArg Prod.fst he.symm)

include hR in
theorem side_sum_symm (f : I × Bool → ℕ) (p : I × Bool) :
    (∑ e ∈ side R p, f e) = f p + f (R.symm p) := by
  simp [side, first_ne_prev hR]

include hR htri in
theorem side_sum (f : I × Bool → ℕ) (p : I × Bool) :
    (∑ e ∈ side R p, f e) = f p + f (R (R p)) := by
  have he : R.symm p = R (R p) := by
    apply R.injective
    rw [R.apply_symm_apply, htri]
  rw [side_sum_symm hR, he]

variable [Fintype I]

def incident (R : Equiv.Perm (I × Bool)) (i : I) : Finset (I × Bool) :=
  univ.filter fun e => e.1 = i ∨ (R e).1 = i

include hR in
theorem split (i : I) :
    (side R (i, false)).card = 2 ∧ (side R (i, true)).card = 2 ∧
    Disjoint (side R (i, false)) (side R (i, true)) ∧
    side R (i, false) ∪ side R (i, true) = incident R i ∧
    (incident R i).card = 4 := by
  have hs (b : Bool) : (side R (i, b)).card = 2 := by
    simp [side, first_ne_prev hR]
  have hd : Disjoint (side R (i, false)) (side R (i, true)) := by
    apply disjoint_left.mpr
    intro e he hf
    rcases (mem_side _ _).mp he with he | he <;>
      rcases (mem_side _ _).mp hf with hf | hf
    · cases he.symm.trans hf
    · exact hR e ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)
    · exact hR e ((congrArg Prod.fst hf).trans (congrArg Prod.fst he).symm)
    · cases he.symm.trans hf
  have hu : side R (i, false) ∪ side R (i, true) = incident R i := by
    ext e
    have ht (p : I × Bool) : p = (i, false) ∨ p = (i, true) ↔ p.1 = i := by
      obtain ⟨j, b⟩ := p
      cases b <;> simp
    simp only [mem_union, mem_side, incident, mem_filter, mem_univ, true_and]
    rw [or_or_or_comm, ht, ht]
  refine ⟨hs _, hs _, hd, hu, ?_⟩
  rw [← hu, card_union_of_disjoint hd, hs, hs]

variable {k : ℕ}

/-- Two thirds or more of the members have odd incidence on the first pair.
Even degree gives the same condition on the other pair. -/
def OddQuota (R : Equiv.Perm (I × Bool)) (f : Fin (3 * k) → I × Bool → ℕ) : Prop :=
  ∀ i, 2 * k ≤ (univ.filter fun j => Odd (∑ e ∈ side R (i, false), f j e)).card

private theorem complement_count {J : Type} [Fintype J] (g : J → ℕ) :
    (univ.filter fun j => Even (g j)).card + (univ.filter fun j => Odd (g j)).card =
      Fintype.card J := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _j : J, (1 : ℕ) := by
      apply sum_congr rfl
      intro j _
      by_cases he : Even (g j) <;> simp [← Nat.not_even_iff_odd, he]
    _ = _ := by simp

include hR htri in
/-- Even degrees and the odd incidence quotas suffice. No edge budget or
connectivity assumption enters this implication. -/
theorem cover_of_parities (f : Fin (3 * k) → I × Bool → ℕ)
    (he : ∀ j i, Even (∑ e ∈ incident R i, f j e)) (ho : OddQuota R f) : Cover R k := by
  let D := fun j => univ.filter fun i => Even (∑ e ∈ side R (i, false), f j e)
  apply cover_of_hits D
  · intro i
    simp only [D, mem_filter, mem_univ, true_and]
    have hc := complement_count (fun j => ∑ e ∈ side R (i, false), f j e)
    rw [Fintype.card_fin] at hc
    have := ho i
    omega
  intro j p
  have hm (q : I × Bool) : q.1 ∈ D j ↔ Even (∑ e ∈ side R q, f j e) := by
    obtain ⟨i, b⟩ := q
    simp only [D, mem_filter, mem_univ, true_and]
    cases b
    · rfl
    have h := he j i
    obtain ⟨_, _, hd, hu, _⟩ := split hR i
    rw [← hu, sum_union hd, Nat.even_iff] at h
    rw [Nat.even_iff, Nat.even_iff]
    omega
  simp only [Hits, hm, side_sum hR htri, htri, Nat.even_iff]
  split_ifs <;> omega

#print axioms cover_of_parities

/-- The split condition with edge multiplicity bound M in each row.
M = 1 gives subsets. M = 2 permits repeated edges. -/
def SplitRows (R : Equiv.Perm (I × Bool)) (M : ℕ) (f : Fin (3*k) → I × Bool → ℕ) : Prop :=
  (∀ j i, Even (∑ e ∈ incident R i, f j e)) ∧ OddQuota R f ∧
  (∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f j p)) ∧
  (∀ j p, f j p ≤ M) ∧ (∀ p, (∑ j, f j p) ≤ 2*k)

/-- The total budget for each edge is two for each triple.
Each member spans and has even degree. -/
def SplitCover (R : Equiv.Perm (I × Bool)) (k : ℕ) : Prop :=
  ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R 2 f

include hR htri in
/-- The two selected edges give a path through the matched label.
This construction attains the budget on every edge. -/
theorem split_cover_iff
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) :
    SplitCover R k ↔ Cover R k := by
  constructor
  · rintro ⟨f, he, ho, _⟩
    exact cover_of_parities hR htri f he ho
  rintro ⟨D, hD, hcount⟩
  let f := fun j (p : I × Bool) => if (R (R p)).1 ∈ D j then 0 else 1
  have hd (j p) : (∑ e ∈ side R p, f j e) = if p.1 ∈ D j then 2 else 1 := by
    have hh := hD j p
    rw [side_sum hR htri]
    simp only [f, htri]
    unfold Hits at hh
    split_ifs at hh ⊢ <;> omega
  have hbudget (i) :
      (∑ j, if i ∈ D j then 0 else 1) = (2 * k : ℕ) := by
    have h : (∑ j, if i ∈ D j then 1 else 0) +
        (∑ j, if i ∈ D j then 0 else 1) = (3 * k : ℕ) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j : Fin (3 * k), (1 : ℕ) := sum_congr rfl (by intro j _; split <;> simp)
        _ = _ := by simp
    rw [← card_filter, hcount] at h
    omega
  refine ⟨f, ?_, ?_, ?_, ?_, fun p => (hbudget (R (R p)).1).le⟩
  · intro j i
    obtain ⟨_, _, hdis, hu, _⟩ := split hR i
    rw [← hu, sum_union hdis, hd, hd]
    exact ⟨_, rfl⟩
  · intro i
    rw [card_filter]
    refine le_of_eq ((hbudget i).symm.trans ?_)
    apply sum_congr rfl
    intro j _
    rw [hd]
    by_cases h : i ∈ D j <;> simp [h, Nat.odd_iff]
  · intro j
    have hu : (univ.filter fun p => 0 < f j p) = triangleChoice R (D j) ∅ := by
      ext p
      have hs : R.symm p = R (R p) := by apply R.injective; simpa using (htri p).symm
      by_cases h : (R (R p)).1 ∈ D j <;>
        simp [triangleChoice, trianglePorts, f, htri, hs, h]
    rw [hu]
    exact triangle_choice_connected R h4 htri (D j) (hD j)
  · intro j p
    unfold f
    split <;> decide

#print axioms split_cover_iff

end
end RailBridge.Subdivision.LineCore
