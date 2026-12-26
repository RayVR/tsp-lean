import ShoreRoot

/-!
# Shores and terminals with new graph labels

A change of edge labels can interchange the ends of an edge.
The vertex map can send two vertices to the same vertex.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V W E D : Type} [Fintype E] [Fintype D]
    {g : E → V × V} {a : Fin 4 → V} {h : D → W × W} {b : Fin 4 → W}

theorem connected_transfer {m : E → ℕ}
    (hc : Connected g (univ.filter fun e => 0 < m e))
    (v : V → W) (hv : Function.Surjective v) (d : E ≃ D)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Connected h (univ.filter fun e => 0 < (m ∘ d.symm) e) := by
  intro z hz w₁ w₂
  obtain ⟨i, rfl⟩ := hv w₁
  obtain ⟨j, rfl⟩ := hv w₂
  apply hc (z ∘ v) _ i j
  intro e he
  have hz' := hz (d e) (by simpa using he)
  rcases hg e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hz'
  · exact hz'
  · exact hz'.symm

theorem crossing_transfer (m : E → ℕ) (v : V → W) (d : E ≃ D)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) (z : W → Bool) :
    crossing h (m ∘ d.symm) z = crossing g m (z ∘ v) := by
  unfold crossing
  rw [← Equiv.sum_comp d]
  apply sum_congr rfl
  intro e _
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases hg e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  by_cases ht : z (v (g e).1) = z (v (g e).2)
  · simp [ht]
  · simp [ht, Ne.symm ht]

/-- Move a `Fills` condition to new graph labels. -/
theorem Fills.transfer {p : Pattern} {m : E → ℕ} (hm : Fills g a p m)
    (v : V → W) (hv : Function.Surjective v)
    (d : E ≃ D) (hp : ∀ j, v (a j) = b j)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Fills h b p (m ∘ d.symm) := by
  refine ⟨connected_transfer hm.connected v hv d hg, ?_⟩
  intro z
  rw [crossing_transfer m v d hg, show z ∘ b = (z ∘ v) ∘ a from funext (fun j => congrArg z (hp j).symm)]
  exact hm.even _

private theorem price_comp_symm (c : D → ℝ) (m : E → ℕ) (d : E ≃ D) :
    price c (m ∘ d.symm) = price (c ∘ d) m := by
  unfold price
  rw [← Equiv.sum_comp d]
  simp

/-- Move a `Shore` condition to new graph labels. -/
theorem Shore.transfer (hs : Shore g a) (v : V → W) (hv : Function.Surjective v)
    (d : E ≃ D) (hp : ∀ j, v (a j) = b j)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Shore h b := by
  intro c hc
  obtain ⟨m, hm, hc'⟩ := hs (c ∘ d) (fun e => hc _)
  refine ⟨fun p => m p ∘ d.symm, fun p => (hm p).transfer v hv d hp hg, fun k => ?_⟩
  simp_rw [price_comp_symm]
  simpa [Function.comp_def, Equiv.sum_comp] using hc' k

/-- Move a `Terminal` condition to new graph labels. -/
theorem Terminal.transfer (ht : Terminal g a) (v : V → W) (hv : Function.Surjective v)
    (d : E ≃ D) (hp : ∀ j, v (a j) = b j)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Terminal h b := by
  intro c hc
  obtain ⟨m, hm, hc'⟩ := ht (c ∘ d) (fun e => hc _)
  refine ⟨fun p => m p ∘ d.symm, fun p hp0 => (hm p hp0).transfer v hv d hp hg, ?_⟩
  simp_rw [price_comp_symm]
  simpa [Function.comp_def, Equiv.sum_comp] using hc'

#print axioms Fills.transfer
#print axioms Shore.transfer
#print axioms Terminal.transfer

end
end CutParityLaw
