import RailPairPrice
import RailPairMass
import RailPatchCost

/-!
# Sharp rung budgets for two pairs of rails with the same partition

A state with all four contacts has a repair on exactly one shore.
Each shore uses its two alternatives with equal mass.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)
    {X A : Bool → Type} [∀ r, Fintype (A r)]
    (d : ∀ r, A r → X r × X r) (b : ∀ r, Bool → X r)
    {I : Type} [Fintype I] {t : I → Fin 7} {p : I → ℝ} {q : Fin 7 → ℝ}
    {β γ : ℝ}

theorem local_alternatives
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3)
    (z : I → Bool) (hz : 1/3 + q 0 + (∑ i, if t i = 6 ∧ z i then p i else 0) ≤ β) :
    localBudget g a (fun i : I × Bool => patch g a (t i.1) (z i.1) i.2)
      (fun i => p i.1 / 2) β := by
  intro c hn
  rw [Fintype.sum_prod_type]
  exact patch_cost g a hp hw ht h₀ h₂ h₆ z hz c hn

variable
    (hg : ∀ r, Connected (g r) univ)
    (he : ∀ r (f : W r → ZMod 2),
      (∑ e, (f (g r e).1 + f (g r e).2)) = f (a r false) + f (a r true))
    (hd : ∀ r, Connected (d r) univ)
    (hf : ∀ r (f : X r → ZMod 2),
      (∑ e, (f (d r e).1 + f (d r e).2)) = f (b r false) + f (b r true))

include hg he hd hf in
theorem joint_budget_iff (hn : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3) :
    (∃ (I : Type) (_ : Fintype I) (t : I → Fin 7) (p : I → ℝ)
        (E F : I → Type) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, Fintype (F i))
        (e : ∀ i, E i → (Σ r, W r) × (Σ r, W r))
        (f : ∀ i, F i → (Σ r, X r) × (Σ r, X r)),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ j, (∑ i, if t i = j then p i else 0) = q j) ∧
        localBudget g a e p β ∧ localBudget d b f p γ ∧
        ∀ i, 0 < p i →
          Attached (e i) (contacts a (t i)) ∧ Attached (f i) (contacts b (t i)) ∧
          Connected (edges (e i) (contacts a (t i)) (f i) (contacts b (t i))) univ) ↔
    1/3 + q 0 ≤ β ∧ 1/3 + q 0 ≤ γ ∧ 1 + 2 * q 0 ≤ β + γ := by
  constructor
  · rintro ⟨I,hI,t,p,E,F,hE,hF,e,f,hw,ht,hp,hl,hr,ha⟩
    exact joint_lower g a d b e f hw ht hp h₀ h₆ hl hr ha
  · intro h
    obtain ⟨p,hw,ht,hp,hl,hr⟩ := repair_share hn hs h₆ h
    let J := (Fin 7 × Bool) × Bool
    let s : J → Fin 7 := fun j => j.1.1
    let w : J → ℝ := fun j => p j.1 / 2
    let left : Fin 7 × Bool → Bool := Prod.snd
    let right : Fin 7 × Bool → Bool := fun i => !i.2
    have hL := local_alternatives g a (t := Prod.fst) hp hw ht h₀ h₂ h₆ left hl
    have hR := local_alternatives d b (t := Prod.fst) hp hw ht h₀ h₂ h₆ right hr
    refine ⟨J, inferInstance, s, w, _, _, _, _, _, _,
      fun j => div_nonneg (hw j.1) (by norm_num), ?_, ?_, hL, hR, ?_⟩
    · rw [Fintype.sum_prod_type]
      simpa only [w, Fintype.sum_bool, add_halves] using ht
    · intro k
      rw [Fintype.sum_prod_type]
      refine (sum_congr rfl ?_).trans (hp k)
      intro i _
      simp only [w, s, Fintype.sum_bool]
      split <;> simp
    · rintro ⟨⟨j,z⟩,u⟩ _
      have ha := patch_attached g a hg he j z u
      have hb := patch_attached d b hd hf j (!z) u
      refine ⟨ha, hb, patch_connected g a hg he hb z u ?_⟩
      intro ho
      by_contra hz
      exact no_obstruction_of_rung d b hd j (!z) u (Or.inr (by simp [hz])) _ ho

#print axioms joint_budget_iff


end
end RailBridge.Join.TwoRails
