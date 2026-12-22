import MarkIncidence
import MarkedAtoms

/-!
# Cuts in the graph of color components

A cut of this graph is the set of disagreements between two labels.
Each label is constant on the components of one color.
-/

namespace RailBridge.Binary

open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {x : E → ZMod 2}

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

/-- The same cut bound holds after identification of nodes on each side. -/
theorem incidence_four {I : Type} (hg : Paired.Quartic g)
    (k : V → I × I)
    (hcover : ∀ p : I, ∃ v, p = (k v).1 ∨ p = (k v).2)
    (hparts : ∀ (b : I → Bool) e,
      (x e = 0 → b (k (g e).1).1 = b (k (g e).2).1) ∧
      (x e = 1 → b (k (g e).1).2 = b (k (g e).2).2))
    (h : ∀ u w, OnParts g x 0 u → OnParts g x 1 w →
      (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card)
    (b : I → Bool) (hb : PathSubtour.Nonconstant b) :
    4 ≤ boundary k b := by
  let l (i : V) := b (k i).1
  let r (i : V) := b (k i).2
  have hl : OnParts g x 0 (bit ∘ l) := by
    intro e he
    exact sub_eq_zero.mpr (congrArg bit ((hparts b e).1 he))
  have hr : OnParts g x 1 (bit ∘ r) := by
    intro e he
    exact sub_eq_zero.mpr (congrArg bit ((hparts b e).2 he))
  rcases h _ _ hl hr with hh | hh
  · have heq (v) : l v = r v := bit_inj (hh v)
    have hc (e : E) : l (g e).1 = l (g e).2 := by
      rcases (show x e = 0 ∨ x e = 1 by generalize x e = a; fin_cases a <;> simp) with h0|h1
      · exact (hparts b e).1 h0
      · rw [heq,heq (g e).2]
        exact (hparts b e).2 h1
    have hconst (p : I) : ∃ i, b p = l i := by
      obtain ⟨i,hp|hp⟩ := hcover p
      · exact ⟨i, by rw [hp]⟩
      · exact ⟨i, by rw [hp]; exact (heq i).symm⟩
    obtain ⟨p,q,hpq⟩ := hb
    obtain ⟨i,hi⟩ := hconst p
    obtain ⟨j,hj⟩ := hconst q
    have h4 := hg.cuts l ⟨i,j,by rwa [← hi, ← hj]⟩
    have hz : boundary g l = 0 := sum_eq_zero fun e _ => by simp [jump,hc]
    omega
  · have heq (v : V) : jump (l v) (r v) = if bit (l v) ≠ bit (r v) then 1 else 0 := by
      by_cases he : l v = r v
      · simp [he,jump]
      · have hne : bit (l v) ≠ bit (r v) := fun k => he (bit_inj k)
        simp [he,jump,hne]
    change 4 ≤ ∑ v, jump (l v) (r v)
    simp only [heq, sum_boole]
    exact hh

#print axioms incidence_four
end
end RailBridge.Binary
