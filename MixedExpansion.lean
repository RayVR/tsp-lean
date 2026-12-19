import CycleExpansion
import MixedMetric

/-!
# One tour list for half cycles of different lengths

No condition on a common cycle length or an odd-degree minimum cut is necessary.
The hypotheses apply directly to the graph of the cycles.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)
    (C : Equiv.Perm (E × Bool))
    (hc : ∀ i j, site i = site j ↔ C.SameCycle i j)
    (hdeg : ∀ v, 4 ≤ (nearSite site v).card)
    (hi : ∀ p q, site p = site q → nearPort site p = nearPort site q → p = q)
    (hn : ∀ v, v ∉ nearSite site v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ nearSite site v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (nearSite site v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)

include hc hdeg hn

omit [Fintype V] [DecidableEq E] in
/-- The cycle at each site has distinct rails at consecutive ports. -/
theorem different_rail (j : E × Bool) : j.1 ≠ (C j).1 := by
  intro he
  have hs (i) : site (C i) = site i := (hc _ _).mpr Equiv.Perm.SameCycle.rfl.apply_left
  have hfix : C j = j := by
    by_contra h
    have ht : (C j).2 = !j.2 := by
      by_contra hne
      have heq : (C j).2 = j.2 :=
        (show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ hne
      exact h (Prod.ext he.symm heq)
    apply hn (site j)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      (congrArg site (show (j.1,!j.2) = C j from Prod.ext he ht.symm)).trans (hs j)⟩
  have hsub : nearSite site (site j) ⊆ {nearPort site j} := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hji := ((hc j i).mp (mem_filter.mp hi).2.symm).eq_of_left hfix
    simp [hji]
  have hle := card_le_card hsub
  rw [card_singleton] at hle
  have := hdeg (site j)
  omega

include hi hg hsep

open RailBridge.Subdivision RailMixture FractionalCuts TourCertificate TSPRealTours

/-- One list of tours works for all metrics. The walk counts give the initial edge weights. -/
theorem mixed_expansion {W : Type} [Fintype W] [DecidableEq W]
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,S,_,hs⟩ := mixed_selection site C hc hdeg hi hn hg hsep (fun _ => 0)
    (fun _ => le_rfl)
  exact expansion_of_bound C (different_rail site C hc hdeg hn) (four_of_complements C D S hs)
    r L hall hdisj hcover hL hcard (mixed_metric site C hc hdeg hi hn hg hsep r L hcover hL)

#print axioms mixed_expansion

end CyclePorts
