import OpenShore

/-!
# Shores with new graph labels

A change of edge labels can exchange the ends of an edge.
The vertex map can identify vertices.
-/
namespace CutParityLaw

open Finset

noncomputable section


variable {V W E D : Type} [Fintype E] [Fintype D]
    {g : E → V × V} {a : Fin 4 → V} {h : D → W × W} {b : Fin 4 → W}

theorem Shore.transfer (hs : Shore g a) (v : V → W) (hv : Function.Surjective v)
    (d : E ≃ D) (hp : ∀ j, v (a j) = b j)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Shore h b := by
  intro c hc
  obtain ⟨m,hm,hc'⟩ := hs (c ∘ d) (fun e => hc _)
  refine ⟨fun p => m p ∘ d.symm,fun p => ⟨?_,?_⟩,?_⟩
  · intro z hz w₁ w₂
    obtain ⟨i,rfl⟩ := hv w₁
    obtain ⟨j,rfl⟩ := hv w₂
    apply (hm p).connected (z ∘ v) _ i j
    intro e he
    have hz' := hz (d e) (by simpa using he)
    rcases hg e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hz'
    · exact hz'
    · exact hz'.symm
  · intro z
    have he : crossing h (m p ∘ d.symm) z = crossing g (m p) (z ∘ v) := by
      unfold crossing
      rw [← Equiv.sum_comp d]
      apply sum_congr rfl
      intro e _
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      rcases hg e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
      by_cases ht : z (v (g e).1) = z (v (g e).2)
      · simp [ht]
      · simp [ht,Ne.symm ht]
    rw [he,show z ∘ b = (z ∘ v) ∘ a from funext (fun j => congrArg z (hp j).symm)]
    exact (hm p).even _
  · intro k
    have he (p) : price c (m p ∘ d.symm) = price (c ∘ d) (m p) := by
      unfold price
      rw [← Equiv.sum_comp d]
      simp
    simp_rw [he]
    simpa [Function.comp_def,Equiv.sum_comp] using hc' k

#print axioms Shore.transfer

end
end CutParityLaw
