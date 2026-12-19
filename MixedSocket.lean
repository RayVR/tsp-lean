import SocketShare

/-!
# A terminal cut for mixed caps

A tight cut through one selected square can end at one unit edge.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

theorem Mixed.terminal_cut (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {f : V → Bool} {i : I} {d : Bool} (hf : price x f = 2)
    (hi : Along (view v f i) d) (hz : ∀ j, j ≠ i → shift (view v f j) = 0) :
    ∃ g : V → Bool, price x g = 2 ∧ Along (view v g i) d ∧
      (∀ j, j ≠ i → ∀ p q, view v g j p = view v g j q) ∧
      (∀ j p q, g (t (j,p)) = g (t (j,q))) ∧
      ∃ u w, 1 ≤ x u w ∧ g u ≠ g w ∧
        ∀ a b, 1 ≤ x a b → g a ≠ g b →
          (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  classical
  by_cases hu : ∃ u w, 1 ≤ x u w ∧ f u ≠ f w
  · obtain ⟨u,w,huw,hfw⟩ := hu
    obtain ⟨_,_,hsq,htri,a,b,hab,hfab,hone⟩ := h.terminal_cut_of_unit hn hf hi huw hfw
    exact ⟨f,hf,hi,hsq,htri,a,b,hab,hfab,hone⟩
  · push_neg at hu
    rcases h.residual_cap hf hi hu with ⟨j,p,hji,hcross⟩ | ⟨j,p,q,hpq,hcross⟩
    · have hle : share (view v f j) ≤ 1 := by
        have hs := h.squares_le {i,j} (fee f) (fee_symm f) (fee_nonneg f)
        rw [sum_insert, sum_singleton] at hs
        · rw [part_fee,part_fee] at hs
          change share (view v f i) + share (view v f j) ≤ price x f at hs
          rw [hf,hi.share_eq] at hs
          linarith
        · simpa using hji.symm
      have hs : share (view v f j) = 1 :=
        share_eq_one_of_pos_le (share_pos hcross) hle
      obtain ⟨r,hr,_⟩ := isolated_square (hz j hji) hs
      exact h.terminal_cut_of_square hn hf hi hji hu r hr hs
    · obtain ⟨r,hr⟩ := isolated_triangle
        (c := fun s => f (t (j,s))) ⟨p,q,hcross⟩
      exact h.terminal_cut_of_triangle hn hf hi hu j r hr

#print axioms Mixed.terminal_cut

end
end SquareAxes
