import MixedCapCut
import MixedNoBridge
import ReserveFactors
import CycleRepair

/-!
# Metric bound for half cycles of different lengths

Each site keeps two or more single paths.
This keeps each color active on a cut that respects the chosen sides.
Six mixed sites then supply twelve sides for the repair.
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

include hc hdeg hi hn hg hsep

theorem mixed_selection (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ (D : Finset E) (S : Finset (E × Bool)),
      (∑ e ∈ D, w e) ≤ (∑ e, w e) / 3 ∧
      ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
        (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) ∧
        ∀ g : E → Bool, (∃ i j, g i ≠ g j) → (∀ j ∈ P, g j.1 = g (C j).1) →
          12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  have h3 (v : V) : 3 ≤ reserveDegree site v :=
    (le_trans (by decide) (hdeg v)).trans card_image_le
  have hl (e : E) : site (e,false) ≠ site (e,true) := by
    intro he
    exact hn (site (e,true)) (mem_image.mpr
      ⟨(e,false),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
  obtain ⟨D,S,hcost,hd,hS⟩ := reserve_factors site C hc h3 hl
    (mixed_no_bridge site hdeg hn hsep) w hw
  refine ⟨D,S,hcost,?_⟩
  intro P hp
  obtain ⟨hpair,hpar⟩ := hS P hp
  exact ⟨hpar,mixed_boundary site C hc hdeg hi hn hg hsep D hd P hpair hpar⟩

open RailMixture TSPRealTours

theorem mixed_metric {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2) := by
  letI : Nonempty E := ⟨(hcover r).choose⟩
  have hd (u v : W) : 0 ≤ c u v := by linarith [ct u v u,cz u,cs u v]
  obtain ⟨D,S,hcost,hS⟩ := mixed_selection site C hc hdeg hi hn hg hsep
    (fun e => line c (L e)) (fun e => line_nonneg c hd _)
  obtain ⟨l,hl,h⟩ := repair_cycles r L hcover hL C D S
    (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2) c cs cz ct
  have hP : 0 ≤ portSum r L C c := sum_nonneg fun _ _ => hd _ _
  have h0 : 0 ≤ 2 / (Fintype.card E : ℝ) := by positivity
  exact ⟨l,hl,h.trans (by linarith only [hcost,mul_nonneg h0 hP])⟩

#print axioms mixed_selection
#print axioms mixed_metric

end CyclePorts
