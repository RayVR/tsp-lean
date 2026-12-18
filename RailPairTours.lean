import RailPairBudget
import RailContactMass
import JoinTours

/-!
# Tours at the sharp rung budgets

The input specifies the mass of every contact pattern.
The tours work for all symmetric metrics.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

open TSPRealTours

variable {W D : Bool → Type} [∀ r, Fintype (D r)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)
    {X A : Bool → Type} [∀ r, Fintype (A r)]
    (d : ∀ r, A r → X r × X r) (b : ∀ r, Bool → X r)
    {q : Fin 7 → ℝ}
    {β γ : ℝ}
    (hg : ∀ r, Connected (g r) univ)
    (he : ∀ r (f : W r → ZMod 2),
      (∑ e, (f (g r e).1 + f (g r e).2)) = f (a r false) + f (a r true))
    (hd : ∀ r, Connected (d r) univ)
    (hf : ∀ r (f : X r → ZMod 2),
      (∑ e, (f (d r e).1 + f (d r e).2)) = f (b r false) + f (b r true))
    [∀ r, Fintype (W r)] [∀ r, DecidableEq (W r)]
    [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]

theorem common_budget :
    (1/3 + q 0 ≤ β ∧ 1/3 + q 0 ≤ β ∧ 1 + 2 * q 0 ≤ β + β) ↔
      1/2 + q 0 ≤ β := by
  constructor
  · rintro ⟨_,_,h⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩

include hg he hd hf in
theorem joint_pattern_tours (hn : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₄ : q 4 = q 5) (h₆ : q 6 = 1/3)
    (h : 1/3 + q 0 ≤ β ∧ 1/3 + q 0 ≤ γ ∧ 1 + 2 * q 0 ≤ β + γ)
    (v : (Σ r, W r) ⊕ (Σ r, X r)) :
    ∃ (I : Type) (_ : Fintype I) (t : I → Fin 7) (p : I → ℝ)
        (l : I → List ((Σ r, W r) ⊕ (Σ r, X r))),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, (∑ i, if t i = j then p i else 0) = q j) ∧
      (∀ i, 0 < p i → IsTour v (l i)) ∧
      ∀ c : ((Σ r, W r) ⊕ (Σ r, X r)) → ((Σ r, W r) ⊕ (Σ r, X r)) → ℝ,
        (∀ x y, c x y = c y x) → (∀ x, c x x = 0) → (∀ x y, 0 ≤ c x y) →
        (∀ x y z, c x z ≤ c x y + c y z) →
      (∑ i, p i * pathCost c v (l i) v) ≤
        (4/3 * (∑ r, ∑ x, c (.inl ⟨r,(g r x).1⟩) (.inl ⟨r,(g r x).2⟩)) +
          β * ∑ s, c (.inl (tip a (false,s))) (.inl (tip a (true,s)))) +
        (4/3 * (∑ r, ∑ x, c (.inr ⟨r,(d r x).1⟩) (.inr ⟨r,(d r x).2⟩)) +
          γ * ∑ s, c (.inr (tip b (false,s))) (.inr (tip b (true,s)))) +
        2/3 * ∑ z, c (.inl (tip a z)) (.inr (tip b z)) := by
  obtain ⟨I,hI,t,p,E,F,hE,hF,e,f,hw,ht,hp,hL,hR,ha⟩ :=
    (joint_budget_iff g a d b hg he hd hf hn hs h₀ h₂ h₆).mpr h
  choose! l hl hcost using fun i (hi : 0 < p i) =>
    joint_tour (arity_pos (t i)) (I := Unit) (J := Unit)
      (e := fun _ => e i) (d := fun _ => f i)
      (fun _ => (ha i hi).1) (fun _ => (ha i hi).2.1) v () () (ha i hi).2.2
  refine ⟨I,hI,t,p,l,hw,ht,hp,hl,?_⟩
  intro c hc hdiag hn htri
  have hsum := (contacts_iff hp ht).mpr ⟨h₀,h₂,h₄,h₆⟩
    (fun z => c (.inl (tip a z)) (.inr (tip b z)))
  rw [← hsum]
  refine le_trans ?_ (add_le_add_right (add_le_add
    (hL (fun x y => c (.inl x) (.inl y)) (fun _ _ => hn _ _))
    (hR (fun x y => c (.inr x) (.inr y)) (fun _ _ => hn _ _))) _)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  rw [← mul_add, ← mul_add, add_assoc]
  exact mul_le_mul_of_nonneg_left (hcost i h c hc hdiag htri) h.le

#print axioms common_budget
#print axioms joint_pattern_tours


end
end RailBridge.Join.TwoRails
