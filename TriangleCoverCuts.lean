import TriangleHamiltonian
import MatchedCutFour

/-!
# Cuts of Hamiltonian matching covers

A connected matching complement crosses each nontrivial cut a positive even
number of times. A uniform cover forces three-edge connectivity.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- If the complement is connected, its crossing count is positive and even.
At a cut of size three, the count equals two. -/
theorem Matching.complement_crossings {D : Finset I} (hD : Matching R D)
    (hconn : ∀ f : I × Bool → Bool, (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D → f (i,false) = f (i,true)) → ∀ p q, f p = f q)
    (g : I × Bool → Bool) (hg : PathSubtour.Nonconstant g) (hcap : ∀ p, g p = g (R p)) :
    let S := univ.filter fun i => g (i,false) ≠ g (i,true)
    let T := S.filter fun i => i ∉ D
    2 ≤ T.card ∧ Even T.card ∧ (S.card = 3 → T.card = 2) := by
  let S := univ.filter fun i => g (i,false) ≠ g (i,true)
  let T := S.filter fun i => i ∉ D
  have hpos : 0 < T.card := by
    apply card_pos.mpr
    obtain ⟨p,q,hne⟩ := hg
    by_contra hempty
    apply hne
    apply hconn g hcap _ p q
    intro i hi
    exact not_ne_iff.mp fun he =>
      hempty ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hi⟩⟩
  have heven : Even T.card := by
    have hpart := filter_card_add_filter_neg_card_eq_card (s := S) (p := fun i => i ∈ D)
    have hc := congrArg (fun m : ℕ => (m : ZMod 2)) hpart
    push_cast at hc
    have hp := matching_cut_parity hD hcap
    change (S.card : ZMod 2) = ((S.filter fun i => i ∈ D).card : ZMod 2) at hp
    rw [hp] at hc
    apply even_iff_two_dvd.mpr
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
    change (T.card : ZMod 2) = 0
    simpa [T] using hc
  have hle : T.card ≤ S.card := card_le_card (filter_subset _ _)
  change 2 ≤ T.card ∧ Even T.card ∧ (S.card = 3 → T.card = 2)
  refine ⟨?_,heven,?_⟩ <;> obtain ⟨a,ha⟩ := heven <;> omega

/-- A uniform cover with Hamiltonian complements excludes each cut of size two. -/
theorem HamiltonianCover.three_crossing_rails
    {k : ℕ} (hk : 0 < k) (hcover : HamiltonianCover R k)
    (g : I × Bool → Bool) (hg : PathSubtour.Nonconstant g)
    (hcap : ∀ p, g p = g (R p)) :
    3 ≤ (univ.filter fun i => g (i,false) ≠ g (i,true)).card := by
  obtain ⟨D,hD,hcount,hconn⟩ := hcover
  let S := univ.filter fun i => g (i,false) ≠ g (i,true)
  have htwo (j) : 2 ≤ (S.filter fun i => i ∉ D j).card :=
    ((hD j).complement_crossings (hconn j) g hg hcap).1
  have hpos : 0 < S.card :=
    lt_of_lt_of_le (by decide : 0 < 2)
      ((htwo ⟨0,by omega⟩).trans (card_le_card (filter_subset _ _)))
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  obtain ⟨j,hj⟩ := card_pos.mp ((hcount i).symm ▸ hk :
    0 < (univ.filter fun j => i ∈ D j).card)
  have hlt : (S.filter fun u => u ∉ D j).card < S.card :=
    card_lt_card ⟨filter_subset _ _,fun h => (mem_filter.mp (h hi)).2 (mem_filter.mp hj).2⟩
  exact (htwo j).trans_lt hlt

#print axioms Matching.complement_crossings
#print axioms HamiltonianCover.three_crossing_rails

end RailBridge.Subdivision
