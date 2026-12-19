import PinCuts

/-!
# Four-edge connectivity after substitution

Give a child color one if one or more of its vertices have color one.
The internal cut size bounds the number of ports that change color.
-/
namespace CutParityLaw

open Finset

noncomputable section


variable {I B : Type} [Fintype I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

private theorem child_pays {W D : Type} [Fintype D] {d : D → W × W} {l : Fin 4 → W}
    (h : RegularShore d l) (f : W → Bool) (b : Bool) (hb : b = true ↔ ∃ v, f v = true) :
    (∑ j, (b ^^ f (l j)).toNat) ≤ crossing d (fun _ => 1) f := by
  cases b
  · have h0 (v : W) : f v = false :=
      Bool.eq_false_of_not_eq_true fun hv => by simpa using hb.mpr ⟨v,hv⟩
    simp [h0]
  have hc := h.cut f (hb.mp rfl)
  rw [outlet] at hc
  have ht : (∑ j, (true ^^ f (l j)).toNat) + (∑ j, (f (l j)).toNat) = 4 := by
    rw [← sum_add_distrib]
    have hbit (v : Bool) : (true ^^ v).toNat + v.toNat = 1 := by cases v <;> rfl
    simp only [hbit]
    simp
  omega

theorem RegularShore.substitute (h : RegularShore (lower e) (Prod.fst ∘ u))
    (hu : Function.Bijective (pinList u e)) (hs : ∀ i, RegularShore (g i) (a i)) :
    RegularShore (join g a e) (locate a ∘ u) := by
  classical
  constructor
  · rintro (⟨i,d⟩|b) he
    · exact (hs i).loopless d (by simpa [join] using he)
    · exact h.loopless b (congrArg Sigma.fst he)
  · rintro ⟨i,v⟩ f hf
    have hiso (b) : (f ∘ locate a) (e b).1 = true → (f ∘ locate a) (e b).2 = false := by
      intro h1
      apply Bool.eq_false_of_not_eq_true
      intro h2
      exact h.loopless b (congrArg Sigma.fst (((hf _).mp h1).trans ((hf _).mp h2).symm))
    rw [outlet_join,outlet_isolated hu _ hiso,← sum_add_distrib,sum_eq_single i]
    · apply (hs i).single v (fun w => f ⟨i,w⟩)
      intro w
      simp [hf]
    · intro j _ hji
      have hj (w : V j) : f ⟨j,w⟩ = false :=
        Bool.eq_false_of_not_eq_true fun he => hji (congrArg Sigma.fst ((hf _).mp he))
      simp [crossing,locate,hj]
    · simp
  · intro f hf
    let y (i : I) := decide (∃ v, f ⟨i,v⟩ = true)
    obtain ⟨⟨i,v⟩,hv⟩ := hf
    have hi : y i = true := decide_eq_true ⟨v,hv⟩
    rw [outlet_join]
    refine (h.cut y ⟨i,hi⟩).trans ((outlet_raise hu (f ∘ locate a) y).trans
      (add_le_add ?_ le_rfl))
    apply sum_le_sum
    intro j _
    exact child_pays (hs j) (fun w => f ⟨j,w⟩) (y j) (by simp [y])

#print axioms RegularShore.substitute

end
end CutParityLaw
