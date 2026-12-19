import Mathlib.Data.Fintype.Prod
import PrismBase
import JoinRank

/-!
# Label merge on prism columns

Each pair of endpoints removes a maximum of one label from the image.
-/

namespace PrismBarrier

/-- Find a column label map on `City n` that agrees on `σ` and gives the lower
limit on the image size. -/
theorem merge_labels {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n))
    (hs : ∃ s : Finset (Fin n),
      (∀ v : City n, v.1 = (σ v).1 ∨
        ∃ i ∈ s, (v.1 = i ∧ (σ v).1 = i + 1) ∨ (v.1 = i + 1 ∧ (σ v).1 = i)) ∧
      2 * s.card ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (σ v).1)).card) :
    ∃ g : City n → City n, (∀ v, g v = g (σ v)) ∧ (∀ v w, v.1 = w.1 → g v = g w) ∧
      2 * n ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (σ v).1)).card +
        2 * (Finset.univ.image g).card := by
  obtain ⟨s, hstep, hscard⟩ := hs
  obtain ⟨h, hpair, hcard⟩ := RailBridge.finite_label_merge s (fun i : Fin n => i) (fun i : Fin n => i + 1)
  let g : City n → City n := fun v => (h v.1, false)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro v
    rcases hstep v with hv | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp [g, hv]
    · simp [g, h1, h2, hpair i hi]
    · simp [g, h1, h2, (hpair i hi).symm]
  · intro v w hvw
    simp [g, hvw]
  · have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
    have himg : (Finset.univ.image h).card ≤ (Finset.univ.image g).card := by
      let emb : Fin n → City n := fun i => (i, false)
      have hemb : Function.Injective emb := fun i j hij => congrArg Prod.fst hij
      calc
        (Finset.univ.image h).card
            = ((Finset.univ.image h).image emb).card :=
          (Finset.card_image_of_injective _ hemb).symm
        _ ≤ (Finset.univ.image g).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩
    omega

#print axioms merge_labels

end PrismBarrier
