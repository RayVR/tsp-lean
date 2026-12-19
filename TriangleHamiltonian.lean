import TriangleIncidence
import TriangleFullConnector

/-!
# Hamiltonian complements at the lower ratio

A sharp walk packing gives a uniform cover by perfect matchings.
Each complementary two-factor connects the cubic graph.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- Each edge occurs in a third of the matchings. The complement of each
matching connects the graph after contraction of the triangles. -/
def HamiltonianCover (R : Equiv.Perm (I × Bool)) (k : ℕ) : Prop :=
  ∃ D : Fin (3 * k) → Finset I,
    (∀ j, Matching R (D j)) ∧
    (∀ i, (univ.filter fun j => i ∈ D j).card = k) ∧
    ∀ j, ∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) →
      (∀ i, i ∉ D j → g (i,false) = g (i,true)) → ∀ p q, g p = g q

theorem cover_of_sharp_packing (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hlim : 3 * C * (n + 2) ≤ m * (4 * n + 6)) (hp : WalkPacking x m C) :
    3 * C * (n + 2) = m * (4 * n + 6) ∧
      ∃ k : ℕ, m = 3 * k ∧ n + 2 ∣ k ∧ HamiltonianCover R k := by
  obtain ⟨F,hF,hcut,hload,hsupp,hl⟩ := walkPacking_localRailBounds hn hsize hR hsep hv hx hp
  obtain ⟨hm,hc,hprice,⟨a,rfl⟩,he⟩ :=
    triangle_equality hn hsize hR hsep htri hv hx hC hlim F hload hl
  refine ⟨he,?_⟩
  obtain ⟨k,rfl⟩ : 3 ∣ m := ⟨_,(hc r.1).symm⟩
  refine ⟨k,rfl,triangle_count_dvd he,fun j => evenRails R (F j),hm,?_,?_⟩
  · intro i
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hc i)
  intro j g hg hout p q
  by_contra hne
  have hodd (i : I) (hi : Odd (railCapCount R (F j) (i,false))) :
      g (i,false) = g (i,true) := by
    apply hout
    exact fun e => Nat.not_even_iff_odd.mpr hi ((mem_filter.mp e).2)
  obtain ⟨i, hi, ha, hb, ht⟩ :=
    full_connector hn hsize hR hsep htri hv hx (F j) (hF j) (hsupp j) (hcut j)
      (hl j) (hm j) g ⟨p,q,hne⟩ hg hodd
  have htwo := (railPrice_lower (hl j) i).2 hi ha hb ht
  rw [hprice j i] at htwo
  omega

#print axioms cover_of_sharp_packing

/-- Without a Hamiltonian complement, each walk has one more even
rail or a connector with no zero entry. -/
theorem no_cycle_railPrice (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {d : ℕ} (hd : Fintype.card I = 3 * d)
    (hdis : ∀ D, Matching R D → ∃ g : I × Bool → Bool,
      PathSubtour.Nonconstant g ∧ (∀ p, g p = g (R p)) ∧
      ∀ i, i ∉ D → g (i,false) = g (i,true))
    (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ z, PathSubtour.Nonconstant z →
      2 ≤ railCut f z ∧ Even (railCut f z)) :
    d * (4 * n + 6) + min n 2 ≤ ∑ i, railPrice R f i := by
  have hl := localRailBound_of_walk hn hsize hR hsep hv hx f hf hsupp hcut
  obtain ⟨hlo,he⟩ := matching_criterion (evenRails_hit hR htri hl)
  obtain ⟨hs,hc⟩ := total_railPrice hl
  rw [hd] at hlo hs hc
  have hb : d * (4 * n + 6) = 3 * d * (n + 2) + d * n := by ring
  rw [hb]
  by_cases h : (evenRails R f).card = d
  · have hm := he (by rw [hd,h])
    obtain ⟨g,hg,hcap,hout⟩ := hdis _ hm
    have hodd (i : I) (hi : Odd (railCapCount R f (i,false))) :
        g (i,false) = g (i,true) :=
      hout i fun e => Nat.not_even_iff_odd.mpr hi ((mem_filter.mp e).2)
    have htwo := hc (full_connector hn hsize hR hsep htri hv hx f hf hsupp hcut
      hl hm g hg hcap hodd)
    rw [h] at htwo
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans htwo
  have hmany := Nat.mul_le_mul_right n (show d + 1 ≤ (evenRails R f).card by omega)
  rw [Nat.add_mul,one_mul] at hmany
  omega

#print axioms no_cycle_railPrice

end

end RailBridge.Subdivision
