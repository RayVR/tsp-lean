import CeilingRadii
import BranchCount

/-!
# Radius pruning at terminal shores

Equality in the radius sum bound forces a zero radius in each terminal shore.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Equality in the radius bound forces a zero radius in every terminal shore. -/
theorem terminal_radius_zero {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → V → ℕ)
    (hcost : objective (fun i j => (f i j : ℝ)) x < 2)
    (L : Multiset (Finset V))
    (hlarge : ∀ S ∈ L, large S) (b : V → ℕ)
    (hb : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hcard : L.card = 2 * ∑ i, b i) {T : Finset V}
    (hT : T ∈ terminalSides L) : ∃ i ∈ T, b i = 0 := by
  classical
  by_contra hzero
  push_neg at hzero
  have hterm := mem_terminalSides.mp hT
  obtain ⟨S, hSL, hsep⟩ :
      ∃ S ∈ L, ∀ i j, across S i j = across T i j := by
    rcases splitSide_mem_or_compl_mem hterm.1 with hTL | hTcL
    · exact ⟨T, hTL, fun _ _ => rfl⟩
    · exact ⟨Tᶜ, hTcL, fun i j => across_compl T i j⟩
  let K := L.erase S
  let c : V → ℕ := fun i => if i ∈ T then b i - 1 else b i
  have hKcard : K.card + 1 = L.card := Multiset.card_erase_add_one hSL
  have hsum : (∑ i, c i) + T.card = ∑ i, b i := by
    have hind : (∑ i, if i ∈ T then 1 else 0) = T.card := by simp
    rw [← hind, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · have hbi : 0 < b i := Nat.pos_of_ne_zero (hzero i hi)
      simp [c, hi]
      omega
    · simp [c, hi]
  have hlen (i j : V) :
      lengthSum L i j = across T i j + lengthSum K i j := by
    rw [show L = S ::ₘ K by exact (Multiset.cons_erase hSL).symm, lengthSum_cons,
      hsep]
  have hKlarge : ∀ A ∈ K, A.Nonempty ∧ A ≠ univ := by
    intro A hAK
    have hAL : A ∈ L := Multiset.mem_of_mem_erase hAK
    have h := hlarge A hAL
    refine ⟨card_pos.mp (lt_of_lt_of_le (by decide) h.1), ?_⟩
    intro hAu
    have : Aᶜ.card = 0 := by simp [hAu]
    have hc : 2 ≤ Aᶜ.card := h.2
    omega
  have hbK : ∀ i j, f i j = 0 → lengthSum K i j ≤ c i + c j := by
    intro i j hf
    have hij := hb i j hf
    rw [hlen i j] at hij
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · have hz := hterm.2.2 i hi j hj
      rw [hlen i j] at hz
      simp [c, hi, hj]
      omega
    · have hbi : 0 < b i := Nat.pos_of_ne_zero (hzero i hi)
      simp [c, hi, hj, across] at hij ⊢
      omega
    · have hbj : 0 < b j := Nat.pos_of_ne_zero (hzero j hj)
      simp [c, hi, hj, across] at hij ⊢
      omega
    · simpa [c, hi, hj, across] using hij
  have hbound := radius_sum_bound hx f hcost K hKlarge c hbK
  have hTpos : 0 < T.card := card_pos.mpr hterm.2.1
  omega

#print axioms terminal_radius_zero

end

end HalfCuts
