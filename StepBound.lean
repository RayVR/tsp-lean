import HeightSets
import NestedGaps

/-!
Missing height steps give nested cut gaps in one column.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

namespace PathConfiguration

variable {V I : Type} [Fintype V] [DecidableEq V] [Nontrivial I]
variable {x : V → V → ℝ} {B : I → Finset (Finset V)}
variable {p : I → ℕ} {z : V → ℝ}

/-- Missing steps add two units to the cut bound of the column. -/
theorem step_bound (h : PathConfiguration B p z) (hx : SubtourFeasible x) (i : I) :
    2 * (((gapSteps x z (covered (B i)) (p i)).card : ℝ) + 1) ≤
      cutWeight x (covered (B i)) := by
  classical
  let A := covered (B i)
  let C : Fin (p i) → Finset V := fun j => heightSet z ((j.val : ℝ) / p i)
  let G := gapSteps x z A (p i)
  let M := G.image C
  have hpReal : 0 < (p i : ℝ) := Nat.cast_pos.mpr (h.positive i)
  have hmem (j : Fin (p i)) (v : V) :
      v ∈ C j ↔ z v ≤ (j.val : ℝ) / p i := by
    simp [C, heightSet]
  have hstrict {j k : Fin (p i)} (hjk : j < k) : A ∩ C j ⊂ A ∩ C k := by
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro v hv
      have hv' := mem_inter.mp hv
      apply mem_inter.mpr
      refine ⟨hv'.1, (hmem k v).mpr ?_⟩
      exact ((hmem j v).mp hv'.2).trans
        ((div_le_div_iff_of_pos_right hpReal).mpr (by exact_mod_cast hjk.le))
    · intro heq
      obtain ⟨v, hvA, hz⟩ := h.height_exists i k.castSucc
      have hvK : v ∈ A ∩ C k := by
        apply mem_inter.mpr
        refine ⟨hvA, (hmem k v).mpr ?_⟩
        simpa using hz.le
      have hvJ : v ∉ C j := by
        rw [hmem, hz]
        exact not_le_of_gt
          ((div_lt_div_iff_of_pos_right hpReal).mpr (by exact_mod_cast hjk))
      exact hvJ (mem_inter.mp (heq.symm ▸ hvK)).2
  have hCinj : Function.Injective C := by
    intro j k heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact (hstrict hjk).ne (congrArg (fun D => A ∩ D) heq)
    · exact (hstrict hkj).ne (congrArg (fun D => A ∩ D) heq).symm
  have ha : A.Nonempty := by
    obtain ⟨v, hv, _⟩ := h.height_exists i 0
    exact ⟨v, hv⟩
  have hpA : A ≠ univ := by
    obtain ⟨r, hri⟩ := exists_ne i
    obtain ⟨v, hvr, _⟩ := h.height_exists r 0
    have hvA : v ∉ A := by
      exact fun hv => (disjoint_left.mp (h.columns r i hri)) hvr hv
    exact fun heq => hvA (by rw [heq]; exact mem_univ v)
  have hpart : ∀ H ∈ M, (A ∩ H).Nonempty ∧ (A ∩ Hᶜ).Nonempty := by
    intro H hHM
    obtain ⟨j, hjG, rfl⟩ := mem_image.mp hHM
    constructor
    · obtain ⟨v, hvA, hz⟩ := h.height_exists i j.castSucc
      refine ⟨v, mem_inter.mpr ⟨hvA, (hmem j v).mpr ?_⟩⟩
      simpa using hz.le
    · obtain ⟨v, hvA, hz⟩ := h.height_exists i j.succ
      refine ⟨v, mem_inter.mpr ⟨hvA, mem_compl.mpr ?_⟩⟩
      rw [hmem, hz]
      exact not_le_of_gt ((div_lt_div_iff_of_pos_right hpReal).mpr (by
        exact_mod_cast (show j.val < j.val + 1 by omega)))
  have hn : ∀ H ∈ M, ∀ K ∈ M, H ≠ K →
      (A ∩ H ⊂ A ∩ K ∨ A ∩ K ⊂ A ∩ H) := by
    intro H hHM K hKM hHK
    obtain ⟨j, hjG, rfl⟩ := mem_image.mp hHM
    obtain ⟨k, hkG, rfl⟩ := mem_image.mp hKM
    have hjk : j ≠ k := fun heq => hHK (heq ▸ rfl)
    rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact Or.inl (hstrict hjk)
    · exact Or.inr (hstrict hkj)
  have hm : ∀ H ∈ M, objective (internalAcross H A) x = 0 := by
    intro H hHM
    obtain ⟨j, hjG, rfl⟩ := mem_image.mp hHM
    exact (mem_filter.mp hjG).2
  have hbound := nested_missing hx M A hpA ha hpart hn hm
  have hcard : M.card = G.card := card_image_of_injective G hCinj
  rw [hcard] at hbound
  simpa [A, G] using hbound

#print axioms step_bound

end PathConfiguration

end

end FractionalCuts
