import RailPatchCost
import JoinTours

/-!
# Two fixed tours for each exterior state

Each tour receives half of the state mass.
The same tours work for all symmetric metrics.
-/

namespace RailBridge.Join.TwoRails

open Finset TSPRealTours

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)] {X I : Type} [Fintype I]
    {F : I → Type} [∀ i, Fintype (F i)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)
    (hg : ∀ r, Connected (g r) univ)
    (he : ∀ r (f : W r → ZMod 2),
      (∑ e, (f (g r e).1 + f (g r e).2)) = f (a r false) + f (a r true))
    {t : I → Fin 7} {p : I → ℝ} {q : Fin 7 → ℝ}
    (d : ∀ i, F i → X × X) (b : ∀ i, Fin (arity (t i)) → X)
    (hd : ∀ i, Attached (d i) (b i))
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3)

variable [∀ r, Fintype (W r)] [∀ r, DecidableEq (W r)] [Fintype X] [DecidableEq X]

open Classical in
include hg he hd hp hw ht h₀ h₂ h₆ in
theorem patch_tours
    (hz : q 0 + (∑ i, if t i = 6 ∧ Obstructs (d i) (b i) (split (t i)) then p i else 0) ≤ 1/3)
    (v : (Σ r, W r) ⊕ X) :
    ∃ l : I → Bool → List ((Σ r, W r) ⊕ X), (∀ i u, IsTour v (l i u)) ∧
      ∀ c : ((Σ r, W r) ⊕ X) → ((Σ r, W r) ⊕ X) → ℝ, (∀ x y, c x y = c y x) →
        (∀ x, c x x = 0) → (∀ x y, 0 ≤ c x y) →
        (∀ x y z, c x z ≤ c x y + c y z) →
      (∑ i, ∑ u, p i / 2 * pathCost c v (l i u) v) ≤
        4/3 * (∑ r, ∑ x, c (.inl ⟨r,(g r x).1⟩) (.inl ⟨r,(g r x).2⟩)) +
        2/3 * (∑ s, c (.inl (tip a (false,s))) (.inl (tip a (true,s)))) +
        ∑ i, p i * ((∑ x, c (.inr (d i x).1) (.inr (d i x).2)) +
          ∑ j, c (.inl (contacts a (t i) j)) (.inr (b i j))) := by
  let bad := fun i => decide (Obstructs (d i) (b i) (split (t i)))
  have hbad (i) : bad i = true ↔ Obstructs (d i) (b i) (split (t i)) := decide_eq_true_iff
  simp_rw [← hbad] at hz
  have build (i : I) (u : Bool) :=
    joint_tour (arity_pos (t i))
      (I := Unit) (J := Unit)
      (e := fun _ => patch g a (t i) (bad i) u) (d := fun _ => d i)
      (fun _ => patch_attached g a hg he (t i) (bad i) u) (fun _ => hd i)
      v () () (patch_connected g a hg he (hd i) _ u (hbad i).mpr)
  choose l hl hcost using build
  refine ⟨l,hl,?_⟩
  intro c hs hdiag hn htri
  have hlc := patch_cost g a hp hw ht h₀ h₂ h₆ bad (β := 2/3) (by linarith only [hz])
    (fun x y => c (.inl x) (.inl y)) (fun _ _ => hn _ _)
  refine le_trans ?_ (add_le_add_right hlc _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hsum (x : ℝ) : p i * x = ∑ _ : Bool, p i / 2 * x := by
    rw [Fintype.sum_bool]
    ring
  rw [hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hcost i u c hs hdiag htri) (div_nonneg (hw i) (by norm_num))

#print axioms patch_tours

end
end RailBridge.Join.TwoRails
