import CircuitFactors.Regions
import CircuitFactors.Switches
import ManyPairs.LiftEven

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Combine the local choices and preserve their splits when the two colors acquire degree two. -/
theorem interior_halves (C : Finpartition (univ : Finset V))
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (D R : Finset V → Finset E) (Y : Finset E)
    (hr : ∀ A ∈ C.parts, R A ⊆ inside g A)
    (he : ∀ A ∈ C.parts, ∀ v ∈ A,
      Even (D A ∩ star g v).card ∧
      Even ((Y ∪ R A) ∩ star g v).card ∧
      ((Y ∪ R A) ∩ (D A ∩ star g v)).card % 2 =
        ((D A ∩ star g v).card / 2) % 2)
    (hg : Quartic g) :
    ∃ X : Finset E, (∀ v, (X ∩ star g v).card = 2) ∧
      ∀ A ∈ C.parts, ∀ v ∈ A,
        2 * (X ∩ (D A ∩ star g v)).card = (D A ∩ star g v).card := by
  obtain ⟨M, hm, hlocal, _⟩ := local_halves (P := C.parts) C.disjoint
    (fun A hA v hv => (he A hA v hv).1) (fun _ => ∅) (by simp)
  let Z := Y ∪ C.parts.biUnion R
  have hlocalZ (A : Finset V) (hA : A ∈ C.parts) (v : V) (hv : v ∈ A) :
      Z ∩ star g v = (Y ∪ R A) ∩ star g v := by
    ext e
    simp only [Z, mem_inter, mem_union, mem_biUnion]
    constructor
    · rintro ⟨heY | ⟨B, hB, heR⟩, heS⟩
      · exact ⟨Or.inl heY, heS⟩
      · have heI := mem_inside.mp (hr B hB heR)
        have hvB : v ∈ B := by
          rcases (CycleMidpoint.star_iff hl).mp heS with h | h
          · exact h ▸ heI.1
          · exact h ▸ heI.2
        have hBA : B = A := C.eq_of_mem_parts hB hA hvB hv
        exact ⟨Or.inr (hBA ▸ heR), heS⟩
    · rintro ⟨heY | heR, heS⟩
      · exact ⟨Or.inl heY, heS⟩
      · exact ⟨Or.inr ⟨A, hA, heR⟩, heS⟩
  have hZeven : EvenState g Z := by
    apply even_of_even_degrees
    intro v
    have hA : C.part v ∈ C.parts := C.part_mem.mpr (mem_univ v)
    have hv : v ∈ C.part v := C.mem_part_self.mpr (mem_univ v)
    rw [hlocalZ (C.part v) hA v hv]
    exact (he (C.part v) hA v hv).2.1
  let B := univ.filter fun v => (M v).card = 2
  have hmarked : ∀ v ∈ B,
      M v ⊆ star g v ∧ (M v).card = 2 ∧ (Z ∩ M v).card = 1 := by
    intro v hvB
    have hA : C.part v ∈ C.parts := C.part_mem.mpr (mem_univ v)
    have hvA : v ∈ C.part v := C.mem_part_self.mpr (mem_univ v)
    have hM : M v = D (C.part v) ∩ star g v := hlocal _ hA _ hvA
    have hMcard : (M v).card = 2 := (mem_filter.mp hvB).2
    refine ⟨(hm v).1, hMcard, ?_⟩
    have hZD : Z ∩ (D (C.part v) ∩ star g v) =
        (Y ∪ R (C.part v)) ∩ (D (C.part v) ∩ star g v) := by
      ext e
      have hz := congrArg (fun S : Finset E => e ∈ S)
        (hlocalZ (C.part v) hA v hvA)
      simp only [mem_inter] at hz ⊢
      tauto
    have hmod := (he (C.part v) hA v hvA).2.2
    rw [hM] at hMcard ⊢
    rw [hZD]
    have hle := card_le_card (inter_subset_right :
      (Y ∪ R (C.part v)) ∩ (D (C.part v) ∩ star g v) ⊆
        D (C.part v) ∩ star g v)
    omega
  obtain ⟨X, _, hdegree, hsplit⟩ := balance_marked_row hl hg hZeven hmarked
  refine ⟨X, hdegree, ?_⟩
  intro A hA v hvA
  have hM : M v = D A ∩ star g v := hlocal A hA v hvA
  have hsub : M v ⊆ star g v := (hm v).1
  have hcardle := card_le_card hsub
  rw [hg.degree] at hcardle
  obtain ⟨k, hk⟩ := (hm v).2
  rcases (show (M v).card = 0 ∨ (M v).card = 2 ∨ (M v).card = 4 by omega) with
      hzero | htwo | hfour
  · rw [← hM, card_eq_zero.mp hzero]
    simp
  · have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, htwo⟩
    rw [← hM, hsplit v hvB, htwo]
  · have hMstar : M v = star g v :=
      eq_of_subset_of_card_le hsub (by rw [hfour, hg.degree])
    rw [← hM, hMstar, hdegree, hg.degree]

#print axioms interior_halves

end
end RailBridge.Paired
