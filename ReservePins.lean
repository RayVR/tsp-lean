import ReserveParity

/-!
# The three rows at a child

Record the first row on the four pins of each child. The second
row gives an even request there. The last row must carry the
symmetric difference. Each edge has total use two.
-/

namespace CutParityLaw.Six

open Finset RailBridge Bundle PathPair
noncomputable section
local notation "𝔽" => ZMod 2

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

theorem row_pins (hu : Function.Bijective (pinList u e)) {p : Pattern}
    {W : B → ℕ} (h : Fills (lower e) (Prod.fst ∘ u) p W) :
    ∃ v : I → Fin 4 → Bool, (∀ i, (∑ j, bit (v i j)) = 0) ∧
      (∀ j, v (u j).1 (u j).2 = parity p j) ∧
      ∀ b, (v (e b).1.1 (e b).1.2).toNat = W b % 2 ∧
        (v (e b).2.1 (e b).2.2).toNat = W b % 2 := by
  let S := univ.filter fun b => W b % 2 = 1
  obtain ⟨v,hv,hb⟩ := assign hu (parity p) S
  refine ⟨v,fun i => ?_,hv,fun b => ?_⟩
  · rw [pin_sum hu _ _ _ hv hb]
    let z (j : I) := decide (j = i)
    have hx : (crossing (lower e) W z : 𝔽) = hit (lower e) S i := by
      rw [crossing,Nat.cast_sum,hit,Paired.star,sum_filter]
      apply sum_congr rfl
      intro b _
      have he : (W b : 𝔽) = if b ∈ S then 1 else 0 := by
        have hcast : ((W b % 2 : ℕ) : 𝔽) = (W b : 𝔽) := by simp
        rw [← hcast]
        by_cases h₁ : W b % 2 = 1
        · simp [S,h₁]
        simp [S,show W b % 2 = 0 by omega]
      simp only [z,Nat.cast_ite,Nat.cast_zero,he]
    have hy : (pins p (z ∘ (Prod.fst ∘ u)) : 𝔽) = outside u (parity p) i := by
      rw [pins,Nat.cast_sum,outside]
      refine sum_congr rfl fun j _ => ?_
      by_cases ht : (u j).1 = i <;> cases hh : parity p j <;> simp [z,ht,hh,bit]
    have he := ZMod.eq_zero_iff_even.mpr (h.even z)
    rwa [Nat.cast_add,hx,hy,add_comm] at he
  rw [(hb b).1,(hb b).2]
  by_cases h₁ : W b % 2 = 1
  · simp [S,h₁]
  simp [S,show W b % 2 = 0 by omega]

variable {M : B → ℕ} {p : Pattern}

/-- The second set of pin labels can depend on the requested parity.
The first set is fixed. -/
theorem Prescribes.pins (h : Prescribes (lower e) (Prod.fst ∘ u) p M)
    (hu : Function.Bijective (pinList u e)) (q : I → Pattern)
    (hp : ∀ j, parity (q (u j).1) (u j).2 = parity p j)
    (hq : ∀ b, (parity (q (e b).1.1) (e b).1.2).toNat = M b ∧
      (parity (q (e b).2.1) (e b).2.2).toNat = M b)
    (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) :
    ∃ (r : Fin 3 → Pattern) (W : Fin 3 → B → ℕ) (v : I → Fin 4 → Bool),
      (∀ x j, parity (r x) j = layout p f false x j) ∧ W 0 = M ∧
      (∀ b, (∑ x, W x b) = 2) ∧
      (∀ x, Connected (lower e) (univ.filter fun b => 0 < W x b)) ∧
      (∀ i, (∑ j, bit (v i j)) = 0) ∧
      (∀ x j, layout (q (u j).1) (v (u j).1) false x (u j).2 = parity (r x) j) ∧
      ∀ x b, (layout (q (e b).1.1) (v (e b).1.1) false x (e b).1.2).toNat =
          W x b % 2 ∧
        (layout (q (e b).2.1) (v (e b).2.1) false x (e b).2.2).toNat =
          W x b % 2 := by
  obtain ⟨r,W,hr,h₀,hW,hw⟩ := h f hf
  obtain ⟨v,he,hv,hb⟩ := row_pins hu (hw 1)
  refine ⟨r,W,v,hr,h₀,hW,fun x => (hw x).connected,he,?_,?_⟩
  · intro x j
    have hh : v (u j).1 (u j).2 = f j := by
      rw [hv,hr]
      exact (show ∀ a b : Bool, mask a b (triple false 1) = b by decide) _ _
    rw [hr,layout,layout,hp,hh]
  intro x b
  have hs := hW b
  have heq (s t : Bool) (h₁ : s.toNat = M b) (h₂ : t.toNat = W 1 b % 2) :
      (mask s t (triple false x)).toNat = W x b % 2 := by
    rw [Fin.sum_univ_three] at hs
    have hm : ∀ x : Fin 3, ∀ s t : Bool, mask s t (triple false x) =
        if x = 0 then s else if x = 1 then t else s ^^ t := by decide
    rw [hm]
    split_ifs with hx hy
    · rw [hx,h₀,← h₁]
      cases s <;> rfl
    · rw [hy,h₂]
    rw [show x = 2 by omega]
    rw [h₀] at hs
    cases s <;> cases t <;> simp at h₁ h₂ ⊢ <;> omega
  exact ⟨heq _ _ (hq b).1 (hb b).1,heq _ _ (hq b).2 (hb b).2⟩

#print axioms Prescribes.pins

end
end CutParityLaw.Six
