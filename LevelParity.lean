import StepCover

/-!
Cut parity adds one unit to the sum of missing height steps.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

namespace PathConfiguration

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
variable {x : V → V → ℝ} {B : I → Finset (Finset V)}
variable {p : I → ℕ} {z : V → ℝ}

/-- Odd column incidence adds one unit to the cut bound. -/
theorem level_parity (h : PathConfiguration B p z) (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    (ho : Odd (Fintype.card I)) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (Fintype.card I : ℝ) + 1 ≤ cutWeight x (heightSet z t) +
      2 * ∑ i, gapWeight (p i) (gapSteps x z (covered (B i)) (p i)) t := by
  classical
  let H := heightSet z t
  let f : I → Finset V := fun i => covered (B i)
  let G := univ.image f
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨v, hvi, _⟩ := h.height_exists i 0
    have hvj : v ∈ covered (B j) := by simpa [f, hij] using hvi
    exact (disjoint_left.mp (h.columns i j hne)) hvi hvj
  have hcardG : G.card = Fintype.card I := by
    simp [G, card_image_of_injective _ hf]
  have hhits : hits G H = G := by
    unfold hits
    apply filter_eq_self.mpr
    intro A hAG
    obtain ⟨i, _, rfl⟩ := mem_image.mp hAG
    obtain ⟨v, hvi, hzv⟩ := h.height_exists i 0
    refine ⟨v, mem_inter.mpr ⟨?_, hvi⟩⟩
    simp [H, heightSet, hzv, ht.1]
  have hdisj : ∀ A ∈ G, ∀ D ∈ G, A ≠ D → Disjoint A D := by
    intro A hAG D hDG hAD
    obtain ⟨i, _, rfl⟩ := mem_image.mp hAG
    obtain ⟨j, _, rfl⟩ := mem_image.mp hDG
    exact h.columns i j (fun hij => hAD (congrArg f hij))
  have hodd : Odd (hits G H).card := by
    rw [hhits, hcardG]
    exact ho
  have hparity := handle_parity hx he H G hdisj hodd
  have hfilter : G.filter (missing x H) =
      (univ.filter fun i => missing x H (f i)).image f := by
    ext A
    simp only [mem_filter, mem_image, mem_univ, true_and, G]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  have hfilterCard : ((G.filter (missing x H)).card : ℝ) =
      ∑ i, if missing x H (f i) then (1 : ℝ) else 0 := by
    rw [hfilter, card_image_of_injective _ hf]
    simp
  have hsteps : (∑ i, if missing x H (f i) then (1 : ℝ) else 0) ≤
      ∑ i, gapWeight (p i) (gapSteps x z (covered (B i)) (p i)) t := by
    apply sum_le_sum
    intro i _
    simpa [H, f] using step_cover (x := x) h i t ht
  rw [hhits, hcardG, hfilterCard] at hparity
  linarith

#print axioms level_parity

end PathConfiguration

end

end FractionalCuts
