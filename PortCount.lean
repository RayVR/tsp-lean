import PartWidths

/-!
# A cut pays for the selected ports in one part

Count a port only if its part has a second selected vertex and at most two ports.
The cut of that part has six or more edges. Add the bounds for all parts.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J]
    {g : E → Option V × Option V} {b a : Fin 4 → V} {r : V} {l : V → J}

theorem port_count (hg : Quartic g) (h6 : SixCuts g) (hl : Function.Surjective l)
    (ha : ∀ j, b j ≠ a j) {P : Finset E} (hf : Flat (interior g r) Pᶜ l) :
    4 * Fintype.card J + (univ.filter fun j => l (b j) = l (a j) ∧
      (univ.filter fun k => l (b k) = l (b j)).card ≤ 2).card ≤ 2 * P.card + 4 := by
  let D := univ.filter fun j => l (b j) = l (a j) ∧
    (univ.filter fun k => l (b k) = l (b j)).card ≤ 2
  have hpart (u : J) :
      4 + (D.filter fun j => l (b j) = u).card ≤
        boundary g (fun v => decide (Option.map l v = some u)) := by
    by_cases h : (D.filter fun j => l (b j) = u).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hjD,rfl⟩ := mem_filter.mp hj
      obtain ⟨ha',hh⟩ := (mem_filter.mp hjD).2
      have hle : (D.filter fun k => l (b k) = l (b j)).card ≤ 2 := by
        refine le_trans (card_le_card ?_) hh
        exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
      let T := univ.filter fun v => Option.map l v = some (l (b j))
      have hlo : 2 ≤ T.card := by
        have hsub : {some (b j),some (a j)} ⊆ T := by
          apply insert_subset <;> simp [T,ha',singleton_subset_iff]
        simpa only [card_pair (show some (b j) ≠ some (a j) by simpa using ha j)] using
          card_le_card hsub
      obtain ⟨k,hk⟩ : ∃ k, l (b k) ≠ l (b j) := by
        apply Classical.byContradiction
        intro hall
        push_neg at hall
        simp [hall] at hh
      have hup : 2 ≤ Tᶜ.card := by
        have hsub : {none,some (b k)} ⊆ Tᶜ := by
          apply insert_subset <;> simp [singleton_subset_iff,T,hk]
        simpa only [card_pair (show (none : Option V) ≠ some (b k) by simp)] using
          card_le_card hsub
      have hcut := h6 T hlo hup
      simp only [T,mem_filter,mem_univ,true_and] at hcut
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,add_zero]
    obtain ⟨v,hv⟩ := hl u
    exact hg.cuts _ ⟨none,some v,by simp [hv]⟩
  have h := (sum_le_sum (s := univ) fun u _ => hpart u).trans (PairRank.cut_sum hg hf)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm,
    sum_card_fiberwise_eq_card_filter D univ (fun j => l (b j))] at h
  simpa [D] using h

#print axioms port_count
end
end RailBridge.Paired
