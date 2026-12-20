import CycleBoundary
import GraphBoundary

/-!
# Four sides with different colors across a rail cut

Each rail has one color at its two ends. Use a loopless port graph with `k` or more edges on each nonconstant site cut.
Then each nonconstant rail cut has two or more mixed sites. The cycle permutation then has four or more
sides with different colors.
-/

namespace CyclePorts

open Finset RailBridge

/-- The site cut hypothesis gives four or more cycle sides across each nonconstant rail cut. -/
theorem four_sides_of_cut {V E : Type} {k : ℕ} [NeZero k]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k)) (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1, (p j).2 + 1))
    (hloop : ∀ e, (p (e, false)).1 ≠ (p (e, true)).1)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f)
    (f : E → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  let g (x : V × Fin k) : Bool := f (p.symm x).1
  have hg (j : E × Bool) : g (p j) = f j.1 := by simp [g]
  apply circle_count p C hC (d := 2) f g hg
  let X := univ.filter fun v : V => ∃ i j : Fin k, g (v, i) ≠ g (v, j)
  by_contra hsmall
  change ¬ 2 ≤ X.card at hsmall
  have hx1 : X.card ≤ 1 := by omega
  have hpure (b : Bool) : ∃ u : V, ∀ i : Fin k, g (u, i) = b := by
    obtain ⟨e, he⟩ := both_colors f hf b
    have hor (s : Bool) :
        (∀ i : Fin k, g ((p (e, s)).1, i) = b) ∨ (p (e, s)).1 ∈ X := by
      by_cases ha : ∀ i : Fin k, g ((p (e, s)).1, i) = b
      · exact Or.inl ha
      · right
        push_neg at ha
        obtain ⟨i, hi⟩ := ha
        refine mem_filter.mpr ⟨mem_univ _, i, (p (e, s)).2, ?_⟩
        rw [Prod.mk.eta, hg, he]
        exact hi
    by_cases h0 : (p (e, false)).1 ∈ X
    · have h1 : (p (e, true)).1 ∉ X := fun h1 =>
        (by omega : ¬1 < X.card) (one_lt_card.mpr ⟨_, h0, _, h1, hloop e⟩)
      exact ⟨(p (e, true)).1, (hor true).resolve_right h1⟩
    · exact ⟨(p (e, false)).1, (hor false).resolve_right h0⟩
  let c : V → Bool := fun v => g (v, 0)
  have hnc : PathSubtour.Nonconstant c := by
    obtain ⟨u0, hu0⟩ := hpure false
    obtain ⟨u1, hu1⟩ := hpure true
    exact ⟨u0, u1, by simp [c, hu0 0, hu1 0]⟩
  have hkc : k ≤ boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) c := hcut c hnc
  let cross := univ.filter fun e : E => c (p (e, false)).1 ≠ c (p (e, true)).1
  have hbd : boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) c = cross.card := by
    rw [boundary, card_filter]
    refine sum_congr rfl fun e _ => ?_
    unfold jump
    split_ifs <;> simp_all
  have hsub : cross ⊆ (X ×ˢ (univ.erase (0 : Fin k))).image (fun x => (p.symm x).1) := by
    intro e he
    have hne : c (p (e, false)).1 ≠ c (p (e, true)).1 := (mem_filter.mp he).2
    have hmis : ∃ s : Bool, g (p (e, s)) ≠ c (p (e, s)).1 := by
      by_contra h
      push_neg at h
      have hf0 := h false
      have hf1 := h true
      rw [hg] at hf0 hf1
      exact hne (hf0.symm.trans hf1)
    obtain ⟨s, hs⟩ := hmis
    refine mem_image.mpr ⟨p (e, s), mem_product.mpr ⟨?_, ?_⟩, by simp⟩
    · refine mem_filter.mpr ⟨mem_univ _, (p (e, s)).2, 0, ?_⟩
      simpa only [Prod.mk.eta, c] using hs
    · refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro hz
      apply hs
      change g (p (e, s)) = g ((p (e, s)).1, 0)
      rw [← hz, Prod.mk.eta]
  have hcard : cross.card ≤ k - 1 := calc
    cross.card ≤ ((X ×ˢ (univ.erase (0 : Fin k))).image (fun x => (p.symm x).1)).card :=
      card_le_card hsub
    _ ≤ (X ×ˢ (univ.erase (0 : Fin k))).card := card_image_le
    _ = X.card * (univ.erase (0 : Fin k)).card := card_product _ _
    _ = X.card * (k - 1) := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    _ ≤ 1 * (k - 1) := Nat.mul_le_mul_right _ hx1
    _ = k - 1 := one_mul _
  have hpos : 0 < k := NeZero.pos k
  omega

#print axioms four_sides_of_cut

end CyclePorts
