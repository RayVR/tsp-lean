import CircuitFactors.HalfPort

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- First set the required parities on the path edges. Correct the degrees in the connected remainder. -/
theorem fill (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} {D Y : Finset E}
    (hY : Disjoint Y (inside g A))
    (hy : Even (Y ∩ border g A).card)
    (hj : Joins g (inside g A \ D) A)
    (hD : D ⊆ inside g A ∪ border g A)
    (hb : ∃ b : V → Bool, ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2)
    (hi : Even (D ∩ inside g A).card)
    (hc : (D ∩ border g A).card = 2)
    (hv : ∀ v ∈ A, Even (D ∩ star g v).card)
    (hx : (Y ∩ (D ∩ border g A)).card = 1) :
    ∃ R ⊆ inside g A, ∀ v ∈ A,
      Even ((Y ∪ R) ∩ star g v).card ∧
      ((Y ∪ R) ∩ (D ∩ star g v)).card % 2 =
        ((D ∩ star g v).card / 2) % 2 := by
  obtain ⟨R₀, hR₀, hhalf⟩ := half_port hl hD hb hi hc hv hx
  let C := inside g A \ D
  let W := Y ∪ R₀
  let z : V → ZMod 2 := fun v =>
    if v ∈ A then ((W ∩ star g v).card : ZMod 2) else 0
  have hWR : Disjoint W (inside g A \ D) := by
    apply Finset.disjoint_left.mpr
    intro e heW heC
    have heW' : e ∈ Y ∪ R₀ := by simpa [W] using heW
    rcases mem_union.mp heW' with heY | heR
    · exact Finset.disjoint_left.mp hY heY (mem_sdiff.mp heC).1
    · exact (mem_sdiff.mp heC).2 ((mem_inter.mp (hR₀ heR)).1)
  have hWborder : W ∩ border g A = Y ∩ border g A := by
    ext e
    simp only [W, mem_inter, mem_union]
    constructor
    · rintro ⟨heY | heR, heB⟩
      · exact ⟨heY, heB⟩
      · have heI := (mem_inter.mp (hR₀ heR)).2
        exact (mem_border.mp heB (iff_of_true (mem_inside.mp heI).1 (mem_inside.mp heI).2)).elim
    · rintro ⟨heY, heB⟩
      exact ⟨Or.inl heY, heB⟩
  have hWsum : Even (∑ v ∈ A, (W ∩ star g v).card) := by
    rw [CycleMidpoint.shore_degrees hl W A, hWborder]
    exact hy.add (even_two_mul _)
  have hcompatible : ∀ u, (∀ e ∈ C, Binary.diff g u e = 0) →
      ∑ v, z v * u v = 0 := by
    intro u hu
    by_cases hA : A.Nonempty
    · obtain ⟨a, ha⟩ := hA
      have hconst : ∀ v ∈ A, u v = u a := by
        intro v hvA
        have heq := hj v hvA a ha (fun w => decide (u w = 1)) (fun e he => ?_)
        · generalize hv : u v = x at heq ⊢
          generalize ha' : u a = y at heq ⊢
          fin_cases x <;> fin_cases y <;> simp [hv, ha'] at heq ⊢
        · have heu := hu e (mem_inter.mp he).1
          rw [Binary.diff, sub_eq_zero] at heu
          simp [heu]
      have hzsum : (∑ v, z v) = 0 := by
        calc
          (∑ v, z v) = ∑ v ∈ A, z v := by
            symm
            apply sum_subset (subset_univ A)
            intro v _ hvA
            simp [z, hvA]
          _ = ∑ v ∈ A, ((W ∩ star g v).card : ZMod 2) := by
            apply sum_congr rfl
            intro v hvA
            simp [z, hvA]
          _ = ((∑ v ∈ A, (W ∩ star g v).card : ℕ) : ZMod 2) := by
            rw [Nat.cast_sum]
          _ = 0 := ZMod.eq_zero_iff_even.mpr hWsum
      calc
        (∑ v, z v * u v) = ∑ v, z v * u a := by
          apply sum_congr rfl
          intro v _
          by_cases hvA : v ∈ A
          · rw [hconst v hvA]
          · simp [z, hvA]
        _ = (∑ v, z v) * u a := by rw [sum_mul]
        _ = 0 := by rw [hzsum, zero_mul]
    · have hAe : A = ∅ := not_nonempty_iff_eq_empty.mp hA
      simp [z, hAe]
  obtain ⟨Q, hQC, hmarks⟩ :=
    CycleMidpoint.exists_marked_subset (g := g) (C := C) z hcompatible
  let R := R₀ ∪ Q
  refine ⟨R, ?_, ?_⟩
  · intro e heR
    rcases mem_union.mp heR with heR₀ | heQ
    · exact (mem_inter.mp (hR₀ heR₀)).2
    · exact (mem_sdiff.mp (hQC heQ)).1
  intro v hvA
  have hWQ : Disjoint W Q := hWR.mono_right hQC
  have hstar : (Y ∪ R) ∩ star g v =
      (W ∩ star g v) ∪ (Q ∩ star g v) := by
    ext e
    simp only [R, W, mem_inter, mem_union]
    tauto
  have heven : Even ((Y ∪ R) ∩ star g v).card := by
    rw [hstar, card_union_of_disjoint
      (hWQ.mono inter_subset_left inter_subset_left)]
    apply ZMod.eq_zero_iff_even.mp
    rw [Nat.cast_add]
    have hparity := hmarks.parity hl v
    rw [show z v = ((W ∩ star g v).card : ZMod 2) by simp [z, hvA]] at hparity
    rw [hparity, CharTwo.add_self_eq_zero]
  refine ⟨heven, ?_⟩
  have hDset : (Y ∪ R) ∩ (D ∩ star g v) =
      (R₀ ∪ (Y ∩ (D ∩ border g A))) ∩ star g v := by
    ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨heY | heR, heD, heS⟩
      · refine ⟨Or.inr ⟨heY, heD, ?_⟩, heS⟩
        rcases mem_union.mp (hD heD) with heI | heB
        · exact (Finset.disjoint_left.mp hY heY heI).elim
        · exact heB
      · rcases mem_union.mp heR with heR₀ | heQ
        · exact ⟨Or.inl heR₀, heS⟩
        · exact ((mem_sdiff.mp (hQC heQ)).2 heD).elim
    · rintro ⟨heR₀ | ⟨heY, heD, _⟩, heS⟩
      · exact ⟨Or.inr (mem_union_left Q heR₀),
          (mem_inter.mp (hR₀ heR₀)).1, heS⟩
      · exact ⟨Or.inl heY, heD, heS⟩
  rw [hDset]
  exact hhalf v hvA

#print axioms fill

end
end RailBridge.Paired
