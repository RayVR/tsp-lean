import SplitAnchor
import PartRoot

/-!
# Paths after deletion of a root with three splits

In each sample, the vertices of each color must have paths of that color to each other.
A second vertex sees the two colors in all samples. These paths are also available after root deletion.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {x : Fin 3 → E → Bool}

omit [Fintype V] in
theorem Ports.two_of_split (he : Ports g e) {z : E → Bool} (hz : Parity g z)
    (hs : cutState (z ∘ e) ≠ 0) (c : Bool) :
    (color z c ∩ star g none).card = 2 := by
  obtain ⟨b,hb⟩ := state_flip (pattern _) (z ∘ e) (pattern_even _) (he.even hz)
    (pattern_state (cutState (z ∘ e)))
  have h : color z c ∩ star g none = (star g none).filter fun d => z d = c := by
    ext d
    simp [color,and_comm]
  rw [h,card_filter,← he.2,sum_image he.1.injOn]
  change (∑ i, if (z ∘ e) i = c then (1:ℕ) else 0) = 2
  simp_rw [← hb]
  exact (show ∀ s : Fin 4, s ≠ 0 → ∀ b c : Bool,
      (∑ i, if (pattern s i ^^ b) = c then (1:ℕ) else 0) = 2 by
        simp only [Fin.sum_univ_four]
        unfold pattern
        decide) _ hs b c

theorem split_paths (hg : Quartic g) (he : Ports g e)
    (h₀ : Parity g (x 0)) (h₁ : Parity g (x 1))
    (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    (hs : cutState (x 0 ∘ e) = 1) (ht : cutState (x 1 ∘ e) = 2)
    (hc : ∀ i c (f : Option V → Bool), PairRank.Flat g (color (x i) c) f →
      ∀ u v : V, (∃ d ∈ star g (some u), x i d = c) →
        (∃ d ∈ star g (some v), x i d = c) → f (some u) = f (some v)) :
    ∃ a : V, ∀ i c (f : V → Bool), PairRank.Flat (interior g a) (color (x i) c) f →
      ∀ u : V, (∃ d ∈ star g (some u), x i d = c) → f u = f a := by
  obtain ⟨a,ha⟩ := split_anchor he h₀ h₁ hx hs ht
  have hp := parity_three h₀ h₁ hx
  have hn : ∀ i, cutState (x i ∘ e) ≠ 0 := by
    intro i
    fin_cases i
    · exact hs ▸ (by decide : (1:Fin 4) ≠ 0)
    · exact ht ▸ (by decide : (2:Fin 4) ≠ 0)
    · exact ((three_states hx e).1 hs ht) ▸ (by decide : (3:Fin 4) ≠ 0)
  refine ⟨a,fun i c f hf u hu => ?_⟩
  obtain ⟨w,hw⟩ := PairRank.Flat.extend (even_color (hp i) hg c)
    (he.two_of_split (hp i) (hn i) c) hf
  exact hc i c _ hw u a hu (ha i c)

#print axioms Ports.two_of_split
#print axioms split_paths
end
end RailBridge.Paired
