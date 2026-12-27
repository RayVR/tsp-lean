import BalancedTurns.Delete

/-!
# At most three paid edges after deletion

Five deleted edges can isolate a vertex. They cannot separate two
vertices from the rest. Every edge at the isolated vertex suffices
to restore the connection.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

private theorem small_star (hw : Ten.CutBound g) (hp : D.card ≤ 5)
    (hd : ¬ Connected g Dᶜ) : ∃ v, star g v ⊆ D := by
  unfold Connected at hd
  push_neg at hd
  obtain ⟨f,hf,u,v,h⟩ := hd
  let S := univ.filter fun w => f w
  have hs : (border g S) ⊆ D := by
    intro e he
    by_contra hn
    have := hf e (mem_compl.mpr hn)
    simp [S,mem_border,this] at he
  have h₁ : 1 ≤ S.card ∧ 1 ≤ (univ \ S).card := by
    constructor
    · apply card_pos.mpr
      cases h₀ : f u
      · exact ⟨v,by simp [S,show f v = true by revert h; rw [h₀]; cases f v <;> simp]⟩
      exact ⟨u,by simp [S,h₀]⟩
    · apply card_pos.mpr
      cases h₀ : f u
      · exact ⟨u,by simp [S,h₀]⟩
      exact ⟨v,by simp [S,show f v = false by revert h; rw [h₀]; cases f v <;> simp]⟩
  have hh : S.card = 1 ∨ (univ \ S).card = 1 := by
    refine Classical.byContradiction fun hn => ?_
    rw [not_or] at hn
    have hh := shore_bound hw (by decide : 1 ≤ 2)
      (show 2 ≤ S.card by omega) (by omega)
    have := card_le_card hs
    omega
  have hu (A : Finset V) (ha : A.card = 1) (ht : border g A ⊆ D) : ∃ v, star g v ⊆ D := by
    obtain ⟨w,rfl⟩ := card_eq_one.mp ha
    exact ⟨w,(show star g w = border g {w} by ext; simp [Paired.star,mem_border]) ▸ ht⟩
  rcases hh with h|h
  · exact hu S h hs
  exact hu _ h (by rwa [compl_border])

theorem five_removed (hn : 4 ≤ Fintype.card V) (hw : Ten.CutBound g) (hp : D.card ≤ 5)
    (hd : ¬ Connected g Dᶜ) :
    ∃ v, star g v ⊆ D ∧ ∀ e ∈ star g v, Connected g (insert e Dᶜ) := by
  obtain ⟨v,hv⟩ := small_star hw hp hd
  refine ⟨v,hv,?_⟩
  intro e he
  by_contra hc
  have hs : ¬ Connected g (D.erase e)ᶜ := by
    rwa [show (D.erase e)ᶜ = insert e Dᶜ by ext; simp]
  obtain ⟨u,hu⟩ := small_star hw (card_erase_le.trans hp) hs
  have hne : u ≠ v := by rintro rfl; exact (mem_erase.mp (hu he)).1 rfl
  have hg : border g {u,v} ⊆ D := by
    intro d h
    have hh : d ∈ star g u ∨ d ∈ star g v := by
      simp only [Paired.star,mem_filter,mem_univ,true_and,ne_eq,decide_eq_decide]
      simp only [mem_border,mem_insert,mem_singleton] at h
      tauto
    exact hh.elim (fun h => erase_subset _ _ (hu h)) (fun h => hv h)
  have h₁ := card_pair hne
  have h₂ : 2 ≤ (univ \ ({u,v} : Finset V)).card := by rw [card_sdiff (subset_univ _),card_univ]; omega
  have hh := shore_bound hw (by decide : 1 ≤ 2) h₁.ge h₂
  have := card_le_card hg
  omega

#print axioms five_removed


end
end RailBridge.FactorSwap
