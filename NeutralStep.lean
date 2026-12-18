import NodeBudget
import ArmDeficit

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two nested neutral split sides cannot have a short positive step. -/
theorem neutral_step {U : V → V → V → ℝ} (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S) (q : V → ℕ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hsmall : weigh U (triError k q (lengthSum L)) + totalSpare U L < 1)
    (A C : Finset V) (hA : A ∈ splitSides L) (hC : C ∈ splitSides L)
    (hAC : A ⊂ C) (hqA : ∀ i ∈ A, k ∣ q i)
    (hqB : ∀ j ∈ C \ A, k ∣ q j)
    (hdist : ∀ i ∈ A, ∀ j ∈ C \ A, 0 < lengthSum L i j ∧ lengthSum L i j < k) :
    False := by
  classical
  let B := C \ A
  let r : V → V → ℝ := fun i j ↦ (armError k q (lengthSum L) i j : ℝ)
  have ha : large A := splitSide_large hm hA
  have hc : large C := splitSide_large hm hC
  have hsub : A ⊆ C := hAC.subset
  have hbne : B.Nonempty := by
    obtain ⟨b, hbC, hbA⟩ := (ssubset_iff_of_subset hsub).mp hAC
    exact ⟨b, mem_sdiff.mpr ⟨hbC, hbA⟩⟩
  have hbproper : B ≠ univ := by
    obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide) hc.2)
    intro h
    have hvB : v ∈ B := h.symm ▸ mem_univ v
    exact (mem_compl.mp hv) (mem_sdiff.mp hvB).1
  have hdAB : Disjoint A B := disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hj).2 hi
  have hunion : A ∪ B = C := union_sdiff_of_subset hsub
  have herror (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ B) :
      2 ≤ armError k q (lengthSum L) i j := by
    obtain ⟨ai, hai⟩ := hqA i hi
    obtain ⟨aj, haj⟩ := hqB j hj
    have ht := arm_total hk q (lengthSum L) i j (he i j)
    have hp := he i j
    obtain ⟨t, htpar⟩ := hp
    have hn0 : armError k q (lengthSum L) i j ≠ 0 := by
      intro hz
      rw [hz] at ht
      have hmod := congrArg (fun n : ℕ ↦ n % k) ht
      rw [hai, haj] at hmod
      have hrhs : (2 * k * armPrice k q (lengthSum L) i j) % k = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨2 * armPrice k q (lengthSum L) i j, ?_⟩
        ring
      dsimp at hmod
      simp only [zero_add] at hmod
      change (lengthSum L i j + k * ai + k * aj) % k =
        (2 * k * armPrice k q (lengthSum L) i j) % k at hmod
      rw [hrhs] at hmod
      simp [Nat.add_mod, Nat.mul_mod, hk.ne'] at hmod
      have hlt := (hdist i hi j hj).2
      have hpos := (hdist i hi j hj).1
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    have hn1 : armError k q (lengthSum L) i j ≠ 1 := by
      intro ho
      rw [ho] at ht
      have hodd : 1 + 2 * t = 2 * k * armPrice k q (lengthSum L) i j := by
        calc
          _ = 1 + (lengthSum L i j + q i + q j) := by omega
          _ = _ := by simpa [Nat.add_assoc] using ht
      have hpar := congrArg (fun n : ℕ ↦ n % 2) hodd
      norm_num [Nat.add_mod, Nat.mul_mod] at hpar
    omega
  have hrsymm (i j : V) : r i j = r j i := by
    have hs : lengthSum L i j + q i + q j = lengthSum L j i + q j + q i := by
      rw [length_symm L i j]
      omega
    unfold r armError armPrice
    rw [hs]
  let g : V → V → ℝ := fun i j ↦
    delta A i j + delta B i j - delta C i j
  have hg (i j : V) : g i j =
      if (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) then 2 else 0 := by
    have hiC : i ∈ C ↔ i ∈ A ∨ i ∈ B := by rw [← hunion, mem_union]
    have hjC : j ∈ C ↔ j ∈ A ∨ j ∈ B := by rw [← hunion, mem_union]
    have hiD : ¬ (i ∈ A ∧ i ∈ B) := fun h ↦ disjoint_left.mp hdAB h.1 h.2
    have hjD : ¬ (j ∈ A ∧ j ∈ B) := fun h ↦ disjoint_left.mp hdAB h.1 h.2
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
      by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
      simp_all [g, delta] <;> norm_num
  have hgr (i j : V) : g i j ≤ r i j := by
    rw [hg]
    split_ifs with h
    · rcases h with h | h
      · change (2 : ℝ) ≤ (armError k q (lengthSum L) i j : ℝ)
        exact_mod_cast herror i h.1 j h.2
      · rw [hrsymm]
        change (2 : ℝ) ≤ (armError k q (lengthSum L) j i : ℝ)
        exact_mod_cast herror j h.2 i h.1
    · exact Nat.cast_nonneg _
  have hobj : cutWeight (used U) A + cutWeight (used U) B -
      cutWeight (used U) C ≤ objective r (used U) := by
    have h := objective_mono hu.feasible hgr
    unfold g at h
    rw [show (fun i j ↦ delta A i j + delta B i j - delta C i j) =
        fun i j ↦ (delta A i j + delta B i j) + (-1) * delta C i j by
      funext i j
      ring, objective_add, objective_add, objective_mul,
      objective_delta hu.symmetric, objective_delta hu.symmetric,
      objective_delta hu.symmetric] at h
    linarith
  have hcutA : 8 / 3 ≤ cutWeight (used U) A := by
    have hs := hu.cut_slack A ha
    unfold slack at hs
    linarith
  have hcutB : 2 ≤ cutWeight (used U) B := hu.feasible.subtour B hbne hbproper
  have hcutC : 3 * cutWeight (used U) C = 2 * (spare U C + 4) := by
    linarith [spare_cut hu C]
  have hspare : spare U C ≤ totalSpare U L := by
    have one {S : Finset V} (hS : S ∈ L) : spare U S ≤ totalSpare U L := by
      unfold totalSpare
      apply Multiset.single_le_sum
      · intro z hz
        obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hz
        exact spare_nonneg hu (hm T hT)
      · exact Multiset.mem_map.mpr ⟨S, hS, rfl⟩
    rcases splitSide_mem_or_compl_mem hC with h | h
    · exact one h
    · have hs := one h
      have heq : spare U Cᶜ = spare U C := by
        unfold spare
        rw [compl_compl]
        ring
      linarith
  have herr := weigh_triError hu k q (lengthSum L)
  linarith

#print axioms neutral_step

end
end HalfCuts
