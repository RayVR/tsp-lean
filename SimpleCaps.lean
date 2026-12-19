import SquarePorts
import SquareObjective
import RailQuotient

/-!
# A simple quotient for squares over a simple base graph

The direct edges stay at their base vertex. The cross edges change vertices.
The two opposed cross edges on a square use distinct labels at each end.
-/

namespace RailBridge

variable {I W : Type}

theorem squareCaps_injective (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (hR : ∀ p, R (R p) ≠ p)
    (d : I × Bool → W) (hd : ∀ p, d (R p) = d p) (hn : ∀ p, d p ≠ d (twin p))
    (hs : ∀ p q, d p = d q → d (twin p) = d (twin q) → p = q) :
    Function.Injective fun j => s(j.1, (squareCaps R t j).1) := by
  have hp (p : I × Bool) (b : Bool) : d (sidePort R t p b).1 = d p := by
    unfold sidePort
    split <;> simp only [hd]
  have hdiff (p : I × Bool) : (sidePort R t p true).1 ≠ (sidePort R t p false).1 := by
    have h : R (R p) ≠ R p := fun e => hR p (e.trans (R.injective e))
    cases he : t p <;> simp [sidePort, he, h, Ne.symm h]
  have row (p : I × Bool) :
      s((sidePort R t p false).1, (sidePort R t p true).1) = s(R p, R (R p)) := by
    cases he : t p <;> simp [sidePort, he, Sym2.eq_iff]
  have sep (p q : I × Bool) :
      s((sidePort R t p false).1, (sidePort R t p true).1) ≠
        s((sidePort R t q true).1, (sidePort R t (twin q) false).1) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · apply hn q
      rw [← hp q true, ← h₁, hp, ← hp (twin q) false, ← h₂, hp]
    · apply hn q
      rw [← hp q true, ← h₂, hp, ← hp (twin q) false, ← h₁, hp]
  intro i j h
  obtain ⟨p, b, rfl⟩ := sidePort_cases R t i
  obtain ⟨q, c, rfl⟩ := sidePort_cases R t j
  cases b <;> cases c <;> simp only [squareCaps_left, squareCaps_right] at h
  · rw [row, row] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · rw [R.injective h₁]
    exact (hR q (h₁.symm.trans (R.injective h₂))).elim
  · exact (sep p q h).elim
  · exact (sep q p h.symm).elim
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he := hs p q (by simpa only [hp] using congrArg d h₁)
      (by simpa only [hp] using congrArg d h₂)
    rw [he]
  · have he := hs p (twin q) (by simpa only [hp] using congrArg d h₁)
      (by simpa only [hp, twin_twin] using congrArg d h₂)
    rw [he] at h₁
    exact (hdiff _ h₁).elim

open Finset FractionalCuts RailMixture

/-- This test permits an independent twist at each mark. -/
theorem not_cycleCuts_squareCaps [Fintype I] [DecidableEq I] [Nonempty I]
    {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {L : I × Bool → List V} {r : V} {R : Equiv.Perm (I × Bool)} {t : I × Bool → Bool}
    (hx : SubtourFeasible x)
    (hdisj : ∀ p q, p ≠ q → (L p).Disjoint (L q)) (hL : ∀ p, 2 ≤ (L p).length)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L (squareCaps R t) c / 2)
    (hR : ∀ p, R (R p) ≠ p) (ha : ∀ p, p.1 ≠ (R p).1)
    (d : I × Bool → W) (hd : ∀ p, d (R p) = d p) (hn : ∀ p, d p ≠ d (twin p))
    (hs : ∀ p q, d p = d q → d (twin p) = d (twin q) → p = q) :
    ¬ HasStrictCycleCuts x := by
  refine not_cycleCuts_of_simple_caps hx hdisj hL hv ?_ (squareCaps_ne R t ha)
    (squareCaps_injective R t hR d hd hn hs)
  obtain ⟨p⟩ := (inferInstance : Nonempty (I × Bool))
  have hp (u) : u ≠ R u := fun e => ha u (congrArg Prod.fst e)
  have h := card_le_univ ({p, R p, R (R p)} : Finset (I × Bool))
  simpa [hp, Ne.symm (hR p)] using h

/-- Without a pair of opposite arcs, no two rail labels share two edges. -/
theorem not_cycleCuts_directed [Fintype I] [DecidableEq I] [Nontrivial I]
    {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {L : I × Bool → List V} {r : V} {p : Equiv.Perm (I × Bool)}
    (hx : SubtourFeasible x)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j)) (hL : ∀ i, 2 ≤ (L i).length)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = directedSquareValue p r L c)
    (hn : ∀ i j, (p.symm i).1 = j.1 → (p.symm j).1 ≠ i.1) :
    ¬ HasStrictCycleCuts x := by
  let flip : Equiv.Perm ((I × Bool) × Bool) :=
    ⟨fun e => ((e.1.1, e.2), e.1.2), fun e => ((e.1.1, e.2), e.1.2),
      fun _ => rfl, fun _ => rfl⟩
  let b (e : (I × Bool) × Bool) := p (flip e).1
  have hb (e : (I × Bool) × Bool) : (p.symm (b e)).1 = e.1.1 := by
    rw [show b e = p (flip e).1 from rfl, Equiv.symm_apply_apply]
    rfl
  have hi : 3 ≤ Fintype.card (I × Bool) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have h : 1 < Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  refine not_cycleCuts_of_simple_quotient hx _ (component_surjective r hd hL) hi
    Prod.fst b ?_ ?_ ?_ ?_
  · intro e he
    exact hn (b e) (b e) ((hb e).trans (congrArg Prod.fst he)) ((hb e).trans (congrArg Prod.fst he))
  · intro e q he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ (congrArg (fun z : I × Bool => z.2) (p.injective h₂))
    · exact (hn (b e) (b q) ((hb e).trans (congrArg Prod.fst h₁))
        ((hb q).trans (congrArg Prod.fst h₂).symm)).elim
  · intro g
    rw [sum_add_distrib]
    have hs (z : I × Bool → ℝ) :
        (∑ e : (I × Bool) × Bool, z e.1) = 2 * ∑ i, z i := by
      simp [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, two_mul]
    have h₁ := Equiv.sum_comp flip (fun e => g (p e.1))
    change (∑ e : (I × Bool) × Bool, g e.1) + (∑ e, g (p (flip e).1)) = _
    rw [h₁, hs, hs (fun i => g (p i)), Equiv.sum_comp p]
    ring
  intro c hc hz
  have hline (i) : line (fun u v => c (component L u) (component L v)) (L i) = 0 :=
    line_of_constant c hz _ i _ (fun _ hu => component_eq hd hu)
  have hh (i) : component L (H r L i) = i := component_eq hd (H_mem r L hL i)
  have hl (i) : component L (D r L i) = i := component_eq hd (D_mem r L hL i)
  rw [hv _ (fun u v => hc _ _), directedSquareValue, Fintype.sum_prod_type (f := fun e => c e.1 (b e))]
  simp only [hline, hh, hl, sum_const_zero, zero_add]
  change 2 * (_ / 2) = (∑ i : I × Bool, ∑ j : Bool, c i (p (i.1, j)))
  ring

end RailBridge
