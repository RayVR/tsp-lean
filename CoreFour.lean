import ShoreClasses
import ShoreRanks
import MarkedShores
import TipPairing
import CoreShore

/-!
# Two connected even edge sets with four edges on a core cut

The vertices off the core are independent and have degree four.
Each extension of a cut with four core edges and no mark must have five or more edges.
Select the visits at the other vertices before the rank argument.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem marked_positive (K : Finset V) (F : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v) :
    ∀ U : Finset V, U.Nonempty → U ⊂ K → 0 < (F ∩ border g U).card := by
  intro U hn hu
  obtain ⟨x, hx, hx'⟩ := exists_of_ssubset hu
  obtain ⟨y, hy⟩ := hn
  have hsub : K \ U ⊂ K := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hu.subset hy))).2 hy⟩
  have hcompl : F ∩ border g (K \ U) = F ∩ border g U := by
    ext e
    by_cases he : e ∈ F
    · obtain ⟨h0, h1⟩ := hs e he
      simp [he, mem_border, h0, h1, not_iff_not]
    · simp [he]
  have heq := sum_sdiff hu.subset (f := a)
  have h := hcut U ⟨y, hy⟩ hu
  have h' := hcut (K \ U) ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩ hsub
  rw [hcompl] at h'
  omega

/-- Select visits at all stars and extend the two colors with a common parity correction. -/
theorem core_four_marked (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g univ) (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (a : V → ℕ) (ha : 0 < ∑ v ∈ K, a v) (hb : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((inside g K ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (inside g K ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (hfull : ∀ U : Finset V, U.Nonempty → U ⊂ K → (∑ v ∈ U, a v) = 0 →
      ∀ W : Finset V, W ∩ K = U → 5 ≤ (border g W).card) :
    ∃ X : Finset E, Connected g X ∧ EvenState g X ∧ Connected g Xᶜ ∧ EvenState g Xᶜ := by
  classical
  let F := inside g K
  have hF : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ h => mem_inside.mp h
  let A := K.powerset.filter fun U =>
    U.Nonempty ∧ U ⊂ K ∧ (F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0
  have hA : ∀ U, U ∈ A ↔ U.Nonempty ∧ U ⊂ K ∧
      (F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0 := by
    intro U
    unfold A
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨mem_powerset.mpr h.2.1.subset, h⟩⟩
  let s : ∀ i : {v : V // v ∉ K}, Fin 4 ≃ ↥(border g {i.val}) :=
    fun i => (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (h4 i.val i.prop))).symm
  let p := fun (i : {v : V // v ∉ K}) (j : Fin 4) => tip g i.val (s i j).val
  have hp : ∀ i j, p i j ∈ K := by
    intro i j
    have hh := hi (s i j).val
    rcases (tip_edge (s i j).prop).2 with h | h <;>
      simpa [h, i.prop, p] using hh
  have hpar : ∀ S ∈ A, (∑ i, ∑ j, if p i j ∈ S then (1 : ZMod 2) else 0) = 0 := by
    intro S hS
    obtain ⟨-, hu, hc, -⟩ := (hA S).mp hS
    exact tip_incidence s hi he S hu.subset hc
  have hx : ∀ S ∈ A, FourPorts.Splits p S := by
    intro S hS
    obtain ⟨hn, hu, hc, hm⟩ := (hA S).mp hS
    exact split_shore s hi S hu.subset (hfull S hn hu hm) hc
  obtain ⟨q, ho, htest⟩ := FourPorts.shore_classes K hne p hp A
    (marked_shores K F a ha hcut A hA) hpar hx
  choose σ hσ using ho
  obtain ⟨R, B, hRF, hBF, hRB, hE, hr, hb', hlink⟩ :=
    tip_pairing (fun i => (σ i).trans (s i)) hi
  have hf := core_constant K F hF (marked_positive K F hF a hb hcut)
  have hpr := port_parity K R hr
  have hc (f : Fin 3 → V → V)
      (h₀ : ∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2)
      (h₁ : ∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2) :
      (∑ i, ((K.image (f i)).card - 1)) ≤
        (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card := by
    apply shore_ranks K hne F hF f a hb hcut A hA
    · exact fun U _ _ => saturated_even K F R B hF hRF hBF hRB hE he hpr f h₀ h₁ U
    · refine htest f fun i => ?_
      simp only [hσ]
      exact hlink (f 0) (f 1) h₀ h₁ i
  obtain ⟨r, hroot⟩ := hne
  obtain ⟨X, -, -, hX⟩ := rank_extension K F R B r hroot hF
    (port_attachment K F R hi hr hf) (port_attachment K F B hi hb' hf)
    hRF hBF hRB he hpr hf hc
  exact ⟨X, hX⟩

#print axioms core_four_marked

/-- Four core edges suffice on each cut if each full cut that separates the core has six or more edges. -/
theorem core_four (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g univ) (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → 4 ≤ (inside g K ∩ border g U).card)
    (h6 : ∀ W : Finset V, (K ∩ W).Nonempty → ¬ K ⊆ W → 6 ≤ (border g W).card) :
    ∃ X : Finset E, Connected g X ∧ EvenState g X ∧ Connected g Xᶜ ∧ EvenState g Xᶜ := by
  obtain ⟨r, hr⟩ := hne
  refine core_four_marked K ⟨r, hr⟩ he hi h4 (fun v => if v = r then 1 else 0)
    (by simp [hr]) (by simp [hr]) ?_ ?_
  · intro U hn hu
    have := hcut U hn hu
    omega
  · intro U hn hu _ W hw
    have hw' : (K ∩ W).Nonempty := by rwa [inter_comm, hw]
    have hn' : ¬ K ⊆ W := fun h => hu.ne (hw.symm.trans (inter_eq_right.mpr h))
    exact le_trans (by decide : 5 ≤ 6) (h6 W hw' hn')

#print axioms core_four

end RailBridge.Uniform
