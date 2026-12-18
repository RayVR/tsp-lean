import SplitPrices

/-!
# Split conversion on two shores

Each split produces one nonempty split in each shore. The converted
distances increase by at most one copy of the shore split.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem exists_shore_orientation (A S : Finset V)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hS : S.Nonempty) (hSp : S ≠ univ) :
    ∃ T : Finset V, (T = S ∨ T = Sᶜ) ∧
      (T ∩ A).Nonempty ∧ (Tᶜ ∩ Aᶜ).Nonempty := by
  by_cases h : (S ∩ A).Nonempty ∧ (Sᶜ ∩ Aᶜ).Nonempty
  · exact ⟨S, Or.inl rfl, h⟩
  refine ⟨Sᶜ, Or.inr rfl, ?_, ?_⟩
  · by_contra hne
    have hsub : A ⊆ S := by
      intro a ha
      by_contra haS
      exact hne ⟨a, mem_inter.mpr ⟨by simpa, ha⟩⟩
    have hleft : (S ∩ A).Nonempty := hA.mono fun _ ha => mem_inter.mpr ⟨hsub ha, ha⟩
    have hmiss : ∃ x, x ∉ S := by
      by_contra hall
      apply hSp
      exact eq_univ_of_forall fun x => not_not.mp (not_exists.mp hall x)
    obtain ⟨x, hx⟩ := hmiss
    have hxA : x ∉ A := fun hxA => hx (hsub hxA)
    have hright : (Sᶜ ∩ Aᶜ).Nonempty :=
      ⟨x, mem_inter.mpr ⟨by simpa, by simpa⟩⟩
    exact h ⟨hleft, hright⟩
  · simp only [compl_compl]
    by_contra hne
    have hsub : S ⊆ A := by
      intro s hs
      by_contra hsA
      exact hne ⟨s, mem_inter.mpr ⟨hs, by simpa⟩⟩
    have hleft : (S ∩ A).Nonempty := hS.mono fun _ hs => mem_inter.mpr ⟨hs, hsub hs⟩
    have hright : (Sᶜ ∩ Aᶜ).Nonempty := hAc.mono fun x hx => by
      have hxS : x ∉ S := fun hxS => (mem_compl.mp hx) (hsub hxS)
      exact mem_inter.mpr ⟨by simpa, hx⟩
    exact h ⟨hleft, hright⟩

private theorem converted_across_le (A T : Finset V) (i j : V) :
    across (T ∩ A) i j + across (Tᶜ ∩ Aᶜ) i j ≤
      across T i j + across A i j := by
  by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
    simp [across, hiT, hjT, hiA, hjA]

omit [Fintype V] in
private theorem lengthSum_add (L R : Multiset (Finset V)) (i j : V) :
    lengthSum (L + R) i j = lengthSum L i j + lengthSum R i j := by
  simp [lengthSum, Multiset.map_add, Multiset.sum_add]

omit [Fintype V] in
private theorem lengthSum_replicate (q : ℕ) (S : Finset V) (i j : V) :
    lengthSum (Multiset.replicate q S) i j = q * across S i j := by
  simp [lengthSum, Multiset.map_replicate]

theorem shore_split_conversion (A : Finset V) (hA : 2 ≤ A.card)
    (hAc : 2 ≤ Aᶜ.card) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) :
    ∃ L R : Multiset (Finset V),
      L.card = M.card ∧ R.card = M.card ∧
      (∀ S ∈ L, S.Nonempty ∧ S ⊆ A) ∧
      (∀ S ∈ R, S.Nonempty ∧ S ⊆ Aᶜ) ∧
      ∀ i j, lengthSum L i j + lengthSum R i j ≤
        lengthSum M i j + M.card * across A i j := by
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hAcne : Aᶜ.Nonempty := card_pos.mp (by omega)
  induction M using Multiset.induction_on with
  | empty =>
      exact ⟨0, 0, by simp [lengthSum]⟩
  | cons S M ih =>
      have hS := hm S (Multiset.mem_cons_self S M)
      have hM : ∀ T ∈ M, T.Nonempty ∧ T ≠ univ := by
        intro T hT
        exact hm T (Multiset.mem_cons_of_mem hT)
      obtain ⟨L, R, hLc, hRc, hL, hR, hle⟩ := ih hM
      obtain ⟨T, hTS, hU, hW⟩ :=
        exists_shore_orientation A S hAne hAcne hS.1 hS.2
      let U := T ∩ A
      let W := Tᶜ ∩ Aᶜ
      have hUS : U ⊆ A := inter_subset_right
      have hWS : W ⊆ Aᶜ := inter_subset_right
      have hacross (i j : V) : across S i j = across T i j := by
        rcases hTS with rfl | rfl
        · rfl
        · exact (across_compl S i j).symm
      refine ⟨U ::ₘ L, W ::ₘ R, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hLc]
      · simp [hRc]
      · intro P hP
        rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact ⟨hU, hUS⟩
        · exact hL P hP
      · intro P hP
        rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact ⟨hW, hWS⟩
        · exact hR P hP
      · intro i j
        have hlocal : across U i j + across W i j ≤
            across T i j + across A i j := by
          simpa [U, W] using converted_across_le A T i j
        have hrest := hle i j
        rw [lengthSum_cons, lengthSum_cons, lengthSum_cons, hacross]
        rw [Multiset.card_cons]
        calc
          across U i j + lengthSum L i j +
                (across W i j + lengthSum R i j) =
              (across U i j + across W i j) +
                (lengthSum L i j + lengthSum R i j) := by omega
          _ ≤ (across T i j + across A i j) +
                (lengthSum M i j + M.card * across A i j) :=
              Nat.add_le_add hlocal hrest
          _ = across T i j + lengthSum M i j +
                (M.card + 1) * across A i j := by
              simp only [Nat.add_mul, one_mul]
              omega

theorem shore_split_conversion_with_copies (A : Finset V) (hA : 2 ≤ A.card)
    (hAc : 2 ≤ Aᶜ.card) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) (q : ℕ) :
    ∃ L R : Multiset (Finset V),
      L.card = M.card + q ∧ R.card = M.card + q ∧
      (∀ S ∈ L, S.Nonempty ∧ S ⊆ A) ∧
      (∀ S ∈ R, S.Nonempty ∧ S ⊆ Aᶜ) ∧
      (∀ i j, lengthSum L i j + lengthSum R i j ≤
        lengthSum M i j + (M.card + 2 * q) * across A i j) ∧
      ∀ i ∈ A, ∀ j ∈ Aᶜ,
        q ≤ lengthSum L j i ∧ q ≤ lengthSum R i j := by
  obtain ⟨L₀, R₀, hLc, hRc, hL, hR, hle⟩ :=
    shore_split_conversion A hA hAc M hm
  let L := Multiset.replicate q A + L₀
  let R := Multiset.replicate q Aᶜ + R₀
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hAcne : Aᶜ.Nonempty := card_pos.mp (by omega)
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L, hLc, add_comm]
  · simp [R, hRc, add_comm]
  · intro S hS
    rcases Multiset.mem_add.mp hS with hS | hS
    · have : S = A := by simpa using (Multiset.mem_replicate.mp hS).2
      subst S
      exact ⟨hAne, Subset.rfl⟩
    · exact hL S hS
  · intro S hS
    rcases Multiset.mem_add.mp hS with hS | hS
    · have : S = Aᶜ := by simpa using (Multiset.mem_replicate.mp hS).2
      subst S
      exact ⟨hAcne, Subset.rfl⟩
    · exact hR S hS
  · intro i j
    rw [show lengthSum L i j = q * across A i j + lengthSum L₀ i j by
      simp [L, lengthSum_add, lengthSum_replicate]]
    rw [show lengthSum R i j = q * across A i j + lengthSum R₀ i j by
      simp [R, lengthSum_add, lengthSum_replicate, across_compl]]
    have hi := hle i j
    calc
      q * across A i j + lengthSum L₀ i j +
            (q * across A i j + lengthSum R₀ i j) =
          (lengthSum L₀ i j + lengthSum R₀ i j) +
            2 * (q * across A i j) := by omega
      _ ≤ (lengthSum M i j + M.card * across A i j) +
            2 * (q * across A i j) := Nat.add_le_add_right hi _
      _ = lengthSum M i j + (M.card + 2 * q) * across A i j := by ring
  · intro i hi j hj
    constructor
    · rw [show lengthSum L j i = q + lengthSum L₀ j i by
        simp [L, lengthSum_add, lengthSum_replicate, across, hi,
          mem_compl.mp hj]]
      omega
    · rw [show lengthSum R i j = q + lengthSum R₀ i j by
        simp [R, lengthSum_add, lengthSum_replicate, across, hi,
          mem_compl.mp hj]]
      omega

#print axioms shore_split_conversion
#print axioms shore_split_conversion_with_copies

end

end HalfCuts
