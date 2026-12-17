import OddMatching

/-!
# Parity of atomic matching matrices

Each entry of an atomic matching matrix is zero or two, and each vertex has one mate.
Each symmetric natural price gives an even objective value.
Each odd vertex subset has a cut weight of two or more.
-/

namespace OddMatching
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V]

/-- Each entry of an atomic matching matrix is zero or more. -/
theorem Atom.nonneg {x : V → V → ℝ} (hx : Atom x) (u v : V) : 0 ≤ x u v := by
  rcases hx.entries u v with h | h <;> linarith

variable [DecidableEq V]

/-- Each vertex has only one mate with entry two. -/
theorem Atom.exists_mate {x : V → V → ℝ} (hx : Atom x) : ∀ a, ∃! b, x a b = 2 := by
  intro a
  have hex : ∃ b, x a b = 2 := by
    by_contra h
    push_neg at h
    have hzero : ∀ b, x a b = 0 := fun b => (hx.entries a b).resolve_right (h b)
    have hsum : ∑ w : V, x a w = 0 := by simp [hzero]
    linarith [hx.row a]
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, fun c hc => ?_⟩
  by_contra hcb
  have hsub : ({c, b} : Finset V) ⊆ univ := subset_univ _
  have hle : ∑ w ∈ ({c, b} : Finset V), x a w ≤ ∑ w : V, x a w :=
    sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hx.nonneg a w
  rw [sum_pair hcb, hc, hb, hx.row a] at hle
  linarith

/-- On each vertex subset, the double sum of a symmetric natural price equals four times a natural number. -/
theorem Atom.region_sum_four {x : V → V → ℝ} (hx : Atom x) (S : Finset V)
    (C : V → V → ℕ) (hs : ∀ a b, C a b = C b a) :
    ∃ n : ℕ, ∑ a ∈ S, ∑ b ∈ S, (C a b : ℝ) * x a b = 4 * (n : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert v T hv ih =>
    obtain ⟨n, hn⟩ := ih
    have hrow : ∃ m : ℕ, ∑ a ∈ T, (C v a : ℝ) * x v a = 2 * (m : ℝ) := by
      clear hv hn
      induction T using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert u U hu ihu =>
        obtain ⟨m, hm⟩ := ihu
        rw [sum_insert hu, hm]
        rcases hx.entries v u with h0 | h2
        · exact ⟨m, by rw [h0]; ring⟩
        · exact ⟨C v u + m, by rw [h2]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := hrow
    have hsym : ∑ a ∈ T, (C a v : ℝ) * x a v = ∑ a ∈ T, (C v a : ℝ) * x v a := by
      refine sum_congr rfl fun a _ => ?_
      rw [hs a v, hx.symm a v]
    refine ⟨m + n, ?_⟩
    rw [sum_insert hv, sum_insert hv, hx.diag v, mul_zero, zero_add]
    have hsplit : ∑ a ∈ T, ∑ b ∈ insert v T, (C a b : ℝ) * x a b =
        (∑ a ∈ T, (C a v : ℝ) * x a v) + ∑ a ∈ T, ∑ b ∈ T, (C a b : ℝ) * x a b := by
      simp_rw [sum_insert hv, sum_add_distrib]
    rw [hsplit, hsym, hm, hn]
    push_cast
    ring

/-- An atomic matching matrix obeys all conditions of a matching point. -/
theorem Atom.point {x : V → V → ℝ} (hx : Atom x) : Point x := by
  refine ⟨hx.symm, hx.diag, hx.nonneg, hx.row, fun S hodd => ?_⟩
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨n, hn⟩ := hx.region_sum_four S (fun _ _ => 1) (fun _ _ => rfl)
  have hinner : ∑ a ∈ S, ∑ b ∈ S, x a b = 4 * (n : ℝ) := by
    simpa using hn
  have htotal := cutWeight_eq_two_mul_card_sub hx.row S
  unfold crossWeight at htotal
  have hcut_nonneg : 0 ≤ cutWeight x S := by
    unfold cutWeight crossWeight
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => hx.nonneg a b
  have hcardR : (S.card : ℝ) = 2 * (k : ℝ) + 1 := by
    exact_mod_cast hk
  have hnlt : (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnle : n ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnlt)
  have hnleR : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnle
  linarith

/-- Each symmetric natural price gives an even objective value on an atomic matching matrix. -/
theorem Atom.even_cost {x : V → V → ℝ} (hx : Atom x) (C : V → V → ℕ)
    (hs : ∀ a b, C a b = C b a) :
    ∃ n : ℕ, objective (fun a b => (C a b : ℝ)) x = 2 * (n : ℝ) := by
  obtain ⟨n, hn⟩ := hx.region_sum_four univ C hs
  refine ⟨n, ?_⟩
  unfold objective
  rw [hn]
  ring

#print axioms Atom.nonneg
#print axioms Atom.exists_mate
#print axioms Atom.region_sum_four
#print axioms Atom.point
#print axioms Atom.even_cost

end
end OddMatching
