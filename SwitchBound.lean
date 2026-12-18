import CapWalk
import SwitchOptions
import DirectedPrice

/-!
# A four-thirds bound after switches at the rail ends

Contract the rails. The other edges give two Hamiltonian cycles
on the labels. At a switch, each cycle uses one edge at each end of
the rail. The six choices give a strict saving on the cycle edges.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]

/-- The edges of the two cycles before contraction. -/
def ports (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q u v : I → Bool) (e : Bool × I) : V × V :=
  if e.1 then (tip r L u e.2, tip r L v (B e.2))
  else (tip r L p e.2, tip r L q (A e.2))

private theorem six_charges (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hk : 3 ≤ Fintype.card I)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hcase : W.Nonempty ∨ Even (Fintype.card I))
    (w : Bool × I → ℝ) (hw : ∀ e, 0 ≤ w e) (R : I → ℝ) (m : ℝ)
    (h : ∀ U P Q, Fits A B p q u v U P Q →
      m ≤ (∑ i, R i) + (∑ i ∈ Uᶜ, R i) + charge A B w P Q) :
    let n := (((Fintype.card I + 1) / 2 : ℕ) : ℝ)
    m ≤ 4 / 3 * (∑ i, R i) + (2 / 3 - 1 / (6 * n)) * ∑ e, w e := by
  intro n
  obtain ⟨U, V, P, Q, hP, hQ, hpart, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    switch_options A B p q u v W hsw hstraight hcase hcycleA hcycleB
  have hn : 1 ≤ (Fintype.card I + 1) / 2 := by omega
  have hn' : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  obtain ⟨F, hFC, hsum⟩ :=
    four_charges A B hcycleA hcycleB w hw P Q _ hn hP hQ
  have hsum' := full_charges A B hcycleA hcycleB w hw
  have hall : 6 * m ≤ 8 * (∑ i, R i) + 3 * (∑ e, w e) + 2 * F := by
    linarith only [hpart R, hsum, hsum', h U P Q h₁, h V P Qᶜ h₂, h V Pᶜ Q h₃,
      h U Pᶜ Qᶜ h₄, h W univ ∅ h₅, h W ∅ univ h₆]
  change 2 * n * F ≤ (n - 1) * ∑ e, w e at hFC
  field_simp
  apply (le_div_iff₀ (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_left hall hn0.le, hFC]

omit [Fintype I] [DecidableEq I] in
theorem ports_mem (r : V) (L : I → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (p q u v : I → Bool) :
    let e := ports r L A B p q u v
    ∀ j : Bool × I, (e j).1 ∈ L (capEnds A B j).1 ∧
      (e j).2 ∈ L (capEnds A B j).2 := by
  intro e j
  rcases j with ⟨_|_, i⟩
  · exact ⟨tip_mem r L hL p i, tip_mem r L hL q (A i)⟩
  · exact ⟨tip_mem r L hL u i, tip_mem r L hL v (B i)⟩

omit [Fintype I] in
theorem fits_ports (r : V) (L : I → List V) {A B : Equiv.Perm I}
    {p q u v : I → Bool} {U P Q : Finset I} (hfit : Fits A B p q u v U P Q) :
    let e := ports r L A B p q u v
    ∀ f : V → ZMod 2,
      (∑ j ∈ capSet false P ∪ capSet true Q, (f (e j).1 + f (e j).2)) =
        ∑ i ∈ U, (f (H r L i) + f (D r L i)) := by
  intro e
  intro f
  have htip (t : I → Bool) (i : I) : f (tip r L t i) =
      terminal (fun i => f (H r L i)) (fun i => f (D r L i)) (t i) i := by
    simp only [tip, terminal, apply_ite f]
  rw [sum_union (capSet_false_true_disjoint P Q), sum_capSet, sum_capSet]
  simp only [e, ports, Bool.false_eq_true, if_false, if_true, htip]
  exact hfit (fun i => f (H r L i)) (fun i => f (D r L i))

/-- Each of the two cycles can enter a rail at one end and leave at the other. -/
theorem switch_tour [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hk : 3 ≤ Fintype.card I)
    (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hcase : W.Nonempty ∨ Even (Fintype.card I))
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    let n := (((Fintype.card I + 1) / 2 : ℕ) : ℝ)
    let e := ports r L A B p q u v
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤ 4 / 3 * (∑ i, line c (L i)) +
      (2 / 3 - 1 / (6 * n)) * ∑ j, c (e j).1 (e j).2 := by
  intro n e
  let w := fun j => c (e j).1 (e j).2
  obtain ⟨a, l, hl, hmin⟩ := DirectedGap.tour_minimum c
  refine ⟨a, l, hl, six_charges A B hcycleA hcycleB hk p q u v W hsw hstraight
    hcase w (fun _ => hn _ _) (fun i => line c (L i)) _ ?_⟩
  intro U P Q hfit
  unfold charge
  rw [← add_assoc]
  apply walk_bound c hc h0 ht r L hcover hL (capEnds A B) e
    (ports_mem r L hL A B p q u v) (cap_connected A B hcycleA) _ hmin
  exact fits_ports r L hfit

#print axioms switch_tour

end
end RailBridge
