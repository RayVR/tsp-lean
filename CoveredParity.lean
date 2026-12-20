import FreeComponents

/-!
# Complement symmetry for binary cycles

If all degrees are even, the constant one is a flow.
Addition of this flow exchanges each edge set with its complement.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma flow_one (he : EvenState g univ) :
    Binary.Flow g (fun _ : E => (1 : ZMod 2)) := by
  intro f
  simpa [Binary.diff, CharTwo.sub_eq_add] using he f

omit [Fintype V] [DecidableEq V] in
private lemma selected_one_add (x : E → ZMod 2) :
    selected (fun e => 1 + x e) = univ \ selected x := by
  ext e
  simp only [selected, mem_filter, mem_sdiff, mem_univ, true_and, not_not]
  have h : ∀ a : ZMod 2, 1 + a ≠ 0 ↔ a = 0 := by decide
  exact h (x e)

omit [Fintype V] [DecidableEq V] in
theorem opposite_mass (he : EvenState g univ) (F : Finset E → ℝ) :
    ∑ X : Finset E, cycleWeight g X * F (univ \ X) =
      ∑ X : Finset E, cycleWeight g X * F X := by
  rw [sum_cycleWeight_mul g (fun X => F (univ \ X)), sum_cycleWeight_mul g F]
  congr 1
  have hmem : ∀ x ∈ allCycles g, (fun e => 1 + x e) ∈ allCycles g := by
    intro x hx
    simp only [allCycles, mem_filter, mem_univ, true_and] at hx ⊢
    exact Binary.Flow.add (flow_one he) hx
  refine Finset.sum_bij (fun x _ => fun e => 1 + x e) hmem ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    funext e
    exact add_left_cancel (congrFun h e)
  · intro y hy
    refine ⟨fun e => 1 + y e, hmem y hy, ?_⟩
    funext e
    dsimp only
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · intro x _
    rw [selected_one_add]

theorem edge_mean (he : EvenState g univ) (hw : VoidLaw g (cycleWeight g)) (P : Finset E) :
    ∑ X : Finset E, cycleWeight g X * ((X ∩ P).card : ℝ) = (P.card : ℝ) / 2 := by
  have hopp := opposite_mass he (fun X => ((X ∩ P).card : ℝ))
  have hcard : ∀ X : Finset E,
      (((univ \ X) ∩ P).card : ℝ) + ((X ∩ P).card : ℝ) = (P.card : ℝ) := by
    intro X
    have hdiff : (univ \ X) ∩ P = P \ X := by
      ext e
      simp [and_comm]
    rw [hdiff, inter_comm X P]
    exact_mod_cast Finset.card_sdiff_add_card_inter P X
  have hsum :
      (∑ X : Finset E, cycleWeight g X * (((univ \ X) ∩ P).card : ℝ)) +
        (∑ X : Finset E, cycleWeight g X * ((X ∩ P).card : ℝ)) = (P.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ X : Finset E,
          (cycleWeight g X * (((univ \ X) ∩ P).card : ℝ) +
            cycleWeight g X * ((X ∩ P).card : ℝ))
        = ∑ X : Finset E, cycleWeight g X * (P.card : ℝ) := by
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [← mul_add, hcard X]
      _ = (∑ X : Finset E, cycleWeight g X) * (P.card : ℝ) := (Finset.sum_mul ..).symm
      _ = (P.card : ℝ) := by rw [hw.2.1, one_mul]
  linarith

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.opposite_mass
#print axioms RailBridge.Uniform.edge_mean

/-!
# The joint partition test for a set of free edges

Complement symmetry gives the same mean number of components for each color.
Each state can use a different label map in the partition test.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

variable [Nonempty V] {P : Finset E}

/-- With `m` free components, the mean total defect is at most `(m − 1)/3`. -/
theorem covered_colors (hj : Joins g univ univ) (he : EvenState g univ)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ u, v ≠ u ∧ (paths g D univ).r v u) :
    ∑ X : Finset E, cycleWeight g X *
      ((((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) +
       (((clusters g ((univ \ X) ∪ D) univ).parts.card : ℝ) - 1)) ≤
      (((clusters g D univ).parts.card : ℝ) - 1) / 3 := by
  let F := fun X : Finset E => ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1
  simp_rw [mul_add, sum_add_distrib]
  rw [opposite_mass he F]
  have h := free_rank (cycle_law hj) hc hx
  linarith

/-- If the free edges cover each vertex, the parity test costs at most `11|P|/18`. -/
theorem covered_parity (hj : Joins g univ univ) (he : EvenState g univ)
    (hc : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hx : ∀ v, ∃ e, e ∉ P ∧ ((g e).1 = v ∨ (g e).2 = v) ∧ (g e).1 ≠ (g e).2)
    (f : Finset E → V → V)
    (hf : ∀ X e, e ∈ X ∨ e ∉ P → f X (g e).1 = f X (g e).2) :
    ∑ X : Finset E, cycleWeight g X * (((X ∩ P).card : ℝ) +
      2 * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤ ∑ _e ∈ P, (11 : ℝ) / 18 := by
  have hw := cycle_law hj
  have h := free_labels hw hc hx f hf
  simp_rw [mul_add, sum_add_distrib, mul_left_comm (cycleWeight g _) (2:ℝ)]
  rw [edge_mean he hw, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith


end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.covered_colors
#print axioms RailBridge.Uniform.covered_parity
