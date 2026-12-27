import BlockCovers.Transport

/-!
# Carry local choices through an isomorphism

The parity test and the connected rows use unordered ends.
A bijection of edges preserves the distinct repairs.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F V E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    {d : F → W × W} {g : E → V × V} {φ : W ≃ V} {ψ : F ≃ E}

private theorem carries {x : F → Bool} {e : F} {b : Bool}
    (he : ∀ e, Prod.map φ φ (d e) = g (ψ e) ∨ Prod.map φ φ (d e) = (g (ψ e)).swap)
    (hc : Connected d (insert e (color x b))) :
    Connected g (insert (ψ e) (color (x ∘ ψ.symm) b)) := by
  intro f hf i j
  obtain ⟨i,rfl⟩ := φ.surjective i
  obtain ⟨j,rfl⟩ := φ.surjective j
  apply hc (f ∘ φ) _ i j
  intro a ha
  have hh := hf (ψ a) (by simpa [color] using ha)
  change f (Prod.map φ φ (d a)).1 = f (Prod.map φ φ (d a)).2
  rcases he a with h|h
  · rw [h]
    exact hh
  rw [h]
  exact hh.symm

theorem carry_choices {t : Hub → W} {u : Hub → V}
    {k m : ℕ} {T : Fin m → Fin 3 → F}
    (he : ∀ e, Prod.map φ φ (d e) = g (ψ e) ∨ Prod.map φ φ (d e) = (g (ψ e)).swap)
    (ht : ∀ w, u w = φ (t w))
    (hc : Choices d t k T) : Choices g u k (fun i => ψ ∘ T i) := by
  intro x hx
  obtain ⟨y,e,hi,hm,hh⟩ := hc x hx
  refine ⟨fun j => y j ∘ ψ.symm,ψ ∘ e,ψ.injective.comp hi,?_,fun j b =>
    ⟨?_,carries he (hh j b).2⟩⟩
  · intro j i
    simpa [Function.comp_def] using hm j i
  intro f
  have hs : (∑ a ∈ color (y j ∘ ψ.symm) b, (f (g a).1 + f (g a).2)) =
      ∑ a ∈ color (y j) b, (f (φ (d a).1) + f (φ (d a).2)) := by
    rw [color,color,sum_filter,sum_filter,← Equiv.sum_comp ψ
      (fun a => if (y j ∘ ψ.symm) a = b then f (g a).1 + f (g a).2 else 0)]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    apply sum_congr rfl
    intro a _
    have h' : f (φ (d a).1) + f (φ (d a).2) = f (g (ψ a)).1 + f (g (ψ a)).2 := by
      change f (Prod.map φ φ (d a)).1 + f (Prod.map φ φ (d a)).2 = _
      rcases he a with h|h
      · rw [h]
      rw [h]
      exact add_comm _ _
    rw [h']
  rw [hs]
  simpa only [ht,Function.comp_apply] using (hh j b).1 (f ∘ φ)

#print axioms carry_choices

omit [DecidableEq F] [DecidableEq E] in
theorem match_ports [DecidableEq W] [DecidableEq V] {t : Hub → W} {u : Hub → V}
    (he : ∀ e, Prod.map φ φ (d e) = g (ψ e) ∨ Prod.map φ φ (d e) = (g (ψ e)).swap)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4)
    (hs : ∀ v, incidences g u (fun _ => true) (fun _ => true) true v = 4) :
    ∃ π : Equiv.Perm Hub, ∀ w, u (π w) = φ (t w) := by
  have hu {α : Type} [Fintype α] : color (fun _ : α => true) true = univ := by simp [color]
  have h (v : V) : Fintype.card {w // (φ ∘ t) w = v} =
      Fintype.card {w // u w = v} := by
    obtain ⟨v,rfl⟩ := φ.surjective v
    have hp := mapped_sum he (fun i j => (if i = φ v then 1 else 0) +
      if j = φ v then 1 else 0 : V → V → ℕ) (fun _ _ => add_comm _ _)
    simp only [Equiv.apply_eq_iff_eq] at hp
    have h₁ := hr v
    have h₂ := hs (φ v)
    simp only [incidences,hu] at h₁ h₂
    simp only [Fintype.card_subtype,card_filter,Function.comp_apply,Equiv.apply_eq_iff_eq]
    rw [hp] at h₁
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  let p v := Fintype.equivOfCardEq (h v)
  exact ⟨Equiv.ofFiberEquiv p,Equiv.ofFiberEquiv_map p⟩

#print axioms match_ports

end
end RailBridge.SixBlock.Cover
