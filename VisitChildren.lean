import ReservePins

/-!
# A child can change the order of the three rows

At a second visit the first row uses all four pins.
Each remaining row has an odd edge at this child.
Its boundary is a pair. The child can start with that pair.
-/

namespace CutParityLaw.Six
open Finset RailBridge PathPair
noncomputable section

theorem Starts.swapped {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}
    {t : Pattern} (h : Starts g a t) (p : Pattern) :
    FillsThree g a (layout p (parity t) false) := by
  have hp : (∑ j, bit (parity p j)) = 0 :=
    (show ∀ r : Pattern, (∑ j, bit (parity r j)) = 0 by
      simp only [Fin.sum_univ_four]; decide) p
  obtain ⟨r,W,hr,hw,hc⟩ := h _ hp
  let σ := Equiv.swap (0 : Fin 3) 1
  refine ⟨r ∘ σ,W ∘ σ,?_,fun e => (Equiv.sum_comp σ (fun i => W i e)).trans (hw e),
    fun i => hc _⟩
  intro i j
  rw [Function.comp_apply,hr]
  exact (show ∀ (a b : Bool) i, mask b a (triple false (Equiv.swap (0 : Fin 3) 1 i)) =
    mask a b (triple false i) by decide) _ _ _

variable {I B : Type} [Fintype B] [DecidableEq I] [Nontrivial I]
    {e : B → (I × Fin 4) × (I × Fin 4)}

private theorem incident_at {W : B → ℕ}
    (h : Connected (lower e) (univ.filter fun b => 0 < W b)) (i : I) :
    ∃ b, ((e b).1.1 = i ∨ (e b).2.1 = i) ∧ 0 < W b := by
  by_contra! hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hh := h (fun v => decide (v = i)) (fun b hb => by
    have hp := (mem_filter.mp hb).2
    have hl : (e b).1.1 ≠ i := fun hh => not_le.mpr hp (hn b (Or.inl hh))
    have hr : (e b).2.1 ≠ i := fun hh => not_le.mpr hp (hn b (Or.inr hh))
    simp [lower,hl,hr]) j i
  simp [hj] at hh

/-- The first or the second boundary is a pair at every child. -/
theorem child_pair {M : B → ℕ} {W : Fin 3 → B → ℕ} {q : I → Pattern}
    {v : I → Fin 4 → Bool}
    (hq : ∀ b, (parity (q (e b).1.1) (e b).1.2).toNat = M b ∧
      (parity (q (e b).2.1) (e b).2.2).toNat = M b)
    (h₀ : W 0 = M) (hw : ∀ b, (∑ x, W x b) = 2)
    (hc : ∀ x, Connected (lower e) (univ.filter fun b => 0 < W x b))
    (he : ∀ i, (∑ j, bit (v i j)) = 0)
    (hb : ∀ x b, (layout (q (e b).1.1) (v (e b).1.1) false x (e b).1.2).toNat =
      W x b % 2 ∧ (layout (q (e b).2.1) (v (e b).2.1) false x (e b).2.2).toNat =
      W x b % 2) (i : I) :
    (q i).1 < 3 ∨ ∃ t : Pattern, t.1 < 3 ∧ v i = parity t := by
  have hat (x : Fin 3) : ∃ b j, 0 < W x b ∧ (parity (q i) j).toNat = M b ∧
      (layout (q i) (v i) false x j).toNat = W x b % 2 := by
    obtain ⟨b,h|h,hp⟩ := incident_at (hc x) i
    · subst i; exact ⟨b,_,hp,(hq b).1,(hb x b).1⟩
    · subst i; exact ⟨b,_,hp,(hq b).2,(hb x b).2⟩
  by_cases h : (q i).1 < 3
  · exact Or.inl h
  have hall : ∀ j, parity (q i) j = true := by
    apply (show ∀ r : Pattern, ¬r.1 < 3 → (∃ j, 0 < (parity r j).toNat) →
      ∀ j, parity r j = true by decide) _ h
    obtain ⟨b,j,hp,hm,_⟩ := hat 0
    exact ⟨j,by rwa [hm,← h₀]⟩
  have hodd (x : Fin 3) (hx : x ≠ 0) :
      ∃ j, (layout (q i) (v i) false x j).toNat = 1 := by
    obtain ⟨b,j,hp,hm,hxj⟩ := hat x
    have ht := hw b
    rw [hall] at hm
    rw [Fin.sum_univ_three,h₀,← hm] at ht
    refine ⟨j, hxj.trans ?_⟩
    rw [Bool.toNat_true] at ht
    rcases (show x = 1 ∨ x = 2 by omega) with rfl|rfl <;> omega
  obtain ⟨t,ht⟩ := even_pattern _ (he i)
  refine Or.inr ⟨t,?_,ht.symm⟩
  have h₁ := hodd 1 (by decide)
  have h₂ := hodd 2 (by decide)
  rw [← ht] at h₁ h₂
  exact (show ∀ p t : Pattern, (∀ j, parity p j = true) →
    (∃ j, (layout p (parity t) false 1 j).toNat = 1) →
    (∃ j, (layout p (parity t) false 2 j).toNat = 1) → t.1 < 3 by decide)
    _ _ hall h₁ h₂

#print axioms child_pair

end
end CutParityLaw.Six
