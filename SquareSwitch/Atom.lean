import SquareSwitch.Inside
import SquareSwitch.Widths

/-!
# Only two original factors need cut tests on an atom

Every cut that a mixed row misses has size divisible by four.
The atom condition then excludes all nonzero sizes below eight.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable (s : Switches g I) [Fintype V] [Fintype I] {A : Finset I}

omit [Fintype V] in
theorem four_dvd (hq : ∀ i, s.Square i) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (U : Finset V) (hf : ∀ e ∈ s.row A, (g e).1 ∈ U ↔ (g e).2 ∈ U) :
    4 ∣ (border g U).card := by
  have hc : color (s.mixed A) false ∩ border g U = border g U := by
    refine inter_eq_right.mpr fun e he => ?_
    have hn : e ∉ s.row A := fun h => (mem_border.mp he) (hf e h)
    simpa [row,color] using hn
  have hw := CycleMidpoint.shore_degrees hl (color (s.mixed A) false) U
  rw [hc] at hw
  simp only [s.mixed_two,sum_const,smul_eq_mul] at hw
  obtain ⟨a,ha⟩ := s.even_size hl hf
  obtain ⟨b,hb⟩ := s.even_inside hq hl hs hf
  exact ⟨a-b,by omega⟩

theorem mixed_width (hq : ∀ i, s.Square i) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (h₆ : SixCuts g) : ∀ B, Width g 8 (s.row B) := by
  intro A U hU hne hf
  have hu := s.even_size hl hf
  have hv := s.even_size (A := A) (U := Uᶜ) hl (fun e he => by simp [hf e he])
  have hp := card_pos.mpr hU
  have ht := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (show Uᶜ ≠ ∅ by simpa using hne))
  rw [Nat.even_iff] at hu hv
  have h := h₆ U (by omega) (by omega)
  rw [← card_border_boundary] at h
  have := s.four_dvd hq hl (h₆.simple hg hn) U hf
  omega

theorem of_atom (hq : ∀ i, s.Square i) (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (h₆ : SixCuts g)
    (hw : ∀ b, Width g 8 (color s.first b)) : s.WideRows :=
  s.eight hq hw (s.mixed_width hq hn hl hg h₆)

#print axioms of_atom

end Switches

end
end RailBridge.SquareSwitch
