import GraphRepresentation
import BalancedRegular
import DirectedEuler

/-!
# One cycle for points with all positive entries equal to one half

The balanced support orientation has an Euler successor permutation. Its arc
cycle gives one rotation through all two-slot ports.
-/

namespace RailBridge

open Finset FractionalCuts CutObjectives EvenComplements DirectedGap

noncomputable section

/-- The support has one Euler circuit. Each vertex occurs two times. -/
theorem half_support_single_rotation {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hhalf : ∀ i j, x i j = 0 ∨ x i j = 1 / 2) :
    ∃ R : Equiv.Perm (V × Bool),
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ g : V × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, c p.1 (R p).1) / 2 := by
  classical
  have hscale (i j : V) : ∃ m : ℕ, (4 : ℝ) * x i j = 2 * (m : ℝ) := by
    rcases hhalf i j with h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
  obtain ⟨E, hE, g, hg, hdegree, hcut, hpoint⟩ :=
    graph_representation hx 4 (by omega) hscale
  letI : Fintype E := hE
  obtain ⟨d, hd, hdg⟩ := RailBridge.Join.regular_orientation
    (g := g) (h := 2) (by omega) hg hdegree hcut
  have hdloop (e : E) : (d e).1 ≠ (d e).2 := by
    rcases hd e with h | h
    · simpa [h] using hg e
    · simpa [h] using (hg e).symm
  have hflux (z : V → Bool) : flux d (fun _ ↦ 1) z = 0 := by
    let q := fun v : V ↦ if z v then 1 else 0
    have hs := (hdg q).1
    have ht := (hdg q).2
    unfold flux
    simp only [Nat.cast_one, one_mul]
    rw [sum_sub_distrib]
    have heq : (∑ e, q (d e).1) = ∑ e, q (d e).2 := hs.trans ht.symm
    have heq' : (∑ e, (q (d e).1 : ℤ)) = ∑ e, (q (d e).2 : ℤ) := by
      exact_mod_cast heq
    simpa [q] using sub_eq_zero.mpr heq'
  have hvariation (z : V → Bool) :
      variation d (fun _ ↦ 1) z = boundary g z := by
    unfold variation boundary jump
    apply sum_congr rfl
    intro e _
    rcases hd e with h | h
    · simp [h]
    · cases h₁ : z (g e).1 <;> cases h₂ : z (g e).2 <;> simp_all [h]
  have hspan : Spanning d (fun _ ↦ 1) := by
    refine ⟨hflux, fun z hz ↦ ?_⟩
    rw [hvariation]
    exact (show 2 ≤ 4 by omega).trans (hcut z ⟨hz.choose, hz.choose_spec.choose,
      hz.choose_spec.choose_spec⟩)
  haveI : Nonempty E := by
    let q := fun _ : V ↦ 1
    have he := hdegree q
    have hcard : 0 < Fintype.card E := by
      simp [q] at he
      have hv : 0 < Fintype.card V := Fintype.card_pos
      omega
    exact Fintype.card_pos_iff.mp hcard
  obtain ⟨τ, hτ, hcycle⟩ := directed_euler d hspan
  have houtCard (v : V) : Fintype.card {e : E // (d e).1 = v} = 2 := by
    let q : V → ℕ := fun u ↦ if u = v then 1 else 0
    have h := (hdg q).1
    have hsum : ∑ u, q u = 1 := by simp [q]
    rw [hsum, mul_one] at h
    rw [Fintype.card_subtype, card_filter]
    simpa [q] using h
  let outFiber (v : V) := {e : E // (d e).1 = v}
  let outSlot (v : V) : outFiber v ≃ Bool :=
    Fintype.equivOfCardEq (by simp [outFiber, houtCard v])
  let outSigma : E ≃ Σ v, outFiber v :=
    (Equiv.sigmaFiberEquiv fun e : E ↦ (d e).1).symm
  let out : E ≃ V × Bool := outSigma.trans
    ((Equiv.sigmaCongrRight fun v ↦ outSlot v).trans (Equiv.sigmaEquivProd V Bool))
  have hout (e : E) : (out e).1 = (d e).1 := by rfl
  let R : Equiv.Perm (V × Bool) := (out.symm.trans τ).trans out
  have hR (e : E) : R (out e) = out (τ e) := by simp [R]
  have hmove (p : V × Bool) : p.1 ≠ (R p).1 := by
    let e := out.symm p
    have hp : p = out e := by simp [e]
    rw [hp, hR, hout, hout, hτ]
    exact hdloop e
  have hsingle (z : V × Bool → Bool) (hz : ∀ p, z p = z (R p)) :
      ∀ p q, z p = z q := by
    intro p q
    obtain ⟨e, rfl⟩ := out.surjective p
    obtain ⟨f, rfl⟩ := out.surjective q
    apply hcycle (fun e ↦ z (out e))
    intro e
    simpa [hR] using (hz (out e)).symm
  refine ⟨R, hmove, hsingle, ?_⟩
  intro c hc
  have hcost : (∑ p, c p.1 (R p).1) = ∑ e, c (d e).1 (d e).2 := by
    calc
      _ = ∑ e, c (out e).1 (R (out e)).1 :=
        (Equiv.sum_comp out (fun p ↦ c p.1 (R p).1)).symm
      _ = ∑ e, c (d e).1 (d e).2 := by
        apply sum_congr rfl
        intro e _
        rw [hR, hout, hout, hτ]
  have hdgcost : (∑ e, c (d e).1 (d e).2) = ∑ e, c (g e).1 (g e).2 := by
    apply sum_congr rfl
    intro e _
    rcases hd e with h | h
    · rw [h]
    · rw [h]
      simpa using hc (g e).2 (g e).1
  rw [hpoint, graphPoint_cost 4 g c hc, hcost, hdgcost]
  ring

#print axioms half_support_single_rotation

end
end RailBridge
