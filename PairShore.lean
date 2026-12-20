import ReliableRank
import TwoFreeRank

/-!
# Connected rules from connected pairs on a regular shore

A regular shore gives a partition bound from a connected set of pairs.
Each pair separates with a maximum probability of `1 / 6`.
A four-color map on a regular shore gives a connected rule at `corner 0`.
In this corollary, each pair connects in a minimum of five of the six two-color samples.
-/

namespace CutParityLaw

open Finset RailBridge

noncomputable section

/-- The internal edges active in two-color sample `x`. -/
def colorSample {I B : Type} [Fintype B]
    (e : B → (I × Fin 4) × (I × Fin 4)) (κ : I → Equiv.Perm (Fin 4))
    (x : Fin 3 × Bool) : Finset B :=
  univ.filter fun b => parity (x.1.castSucc, x.2) (κ (e b).1.1 (e b).1.2) = true

private theorem pair_eq_of_bool_connected {I B : Type} [DecidableEq I]
    {g : B → I × I} {X : Finset B} {p : I × I}
    (h : ∀ z : I → Bool, (∀ b ∈ X, z (g b).1 = z (g b).2) → z p.1 = z p.2)
    {f : I → I} (hf : ∀ b ∈ X, f (g b).1 = f (g b).2) :
    f p.1 = f p.2 := by
  have hEq := h (fun i => decide (f i = f p.1))
    (fun b hb => congrArg (fun q => decide (q = f p.1)) (hf b hb))
  exact (by simpa using hEq.symm : f p.2 = f p.1).symm

/-- Sample patterns on a regular shore give a connected rule from a connected set of pairs.
Each pair separates with a maximum probability of `1 / 6`. -/
theorem hasRule_of_pairs {I B Ω : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    [Nonempty I] [Fintype Ω]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    {k : Fin 3} {c : I → Fin 3}
    {μ : Ω → ℝ} {r : Ω → Pattern} {t : Ω → I → Pattern} {S : Ω → Finset B}
    (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1)
    (hproj_r : Projects μ r (corner k))
    (hproj_t : ∀ i, Projects μ (fun x => t x i) (corner (c i)))
    (hhalf : ∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2)
    (F : Finset (I × I)) (hc : Connected id F)
    (hjoin : ∀ p ∈ F, ∀ f : Ω → I → I,
      (∀ x, ∀ b ∈ S x, f x (lower e b).1 = f x (lower e b).2) →
      (∑ x, if f x p.1 ≠ f x p.2 then μ x else 0) ≤ 1 / 6)
    (hpoint : ∀ x, (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
      (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
        (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))) :
    HasRule u e k := by
  have hpart : PartitionBounds (fun _ : Ω => lower e) S μ (fun _ => 1 / 12) := by
    refine RailBridge.partition_of_pairs (g := lower e) S μ hμ F hc (t := 1 / 6)
      (by norm_num) hjoin fun P f hf => ?_
    have hnat : 4 * ((univ.image f).card - 1) ≤ 2 * (P \ ∅).card :=
      regular_partition_bound hreg (Sx := ∅) fun b hb => by
        rcases hb with hb | hb
        · exact (not_mem_empty b hb).elim
        · exact hf b hb
    rw [sdiff_empty] at hnat
    have hreal : (4 : ℝ) * (((univ.image f).card - 1 : ℕ) : ℝ) ≤ 2 * (P.card : ℝ) := by
      exact_mod_cast hnat
    simp only [sum_const, nsmul_eq_mul]
    linarith
  exact hasRule_of_samples hu hreg hμ hsum hproj_r hproj_t hhalf hpart hpoint

/-- A four-color map on a regular shore with rainbow children and a rainbow root gives a connected rule at `corner 0`.
Each pair in a connected set connects in a minimum of five of the six two-color samples. -/
theorem color_pair_rule {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    [Nonempty I] {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (κ : I → Equiv.Perm (Fin 4))
    (hr : Function.Bijective (fun j => κ (u j).1 (u j).2))
    (he : ∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2)
    (F : Finset (I × I)) (hc : Connected id F)
    (hfive : ∀ p ∈ F, ∃ T : Finset (Fin 3 × Bool), 5 ≤ T.card ∧
      ∀ x ∈ T, ∀ z : I → Bool,
        (∀ b ∈ colorSample e κ x, z (lower e b).1 = z (lower e b).2) →
        z p.1 = z p.2) :
    HasRule u e 0 := by
  let μ : Fin 3 × Bool → ℝ := fun _ => 1 / 6
  let r₀ : Fin 3 × Bool → Pattern := fun x => (x.1.castSucc, x.2)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun j => κ (u j).1 (u j).2) hr
  let r : Fin 3 × Bool → Pattern := fun x => Cycle.reorderPattern σ.symm (r₀ x)
  let t : Fin 3 × Bool → I → Pattern := fun x i => Cycle.reorderPattern (κ i).symm (r₀ x)
  let S : Fin 3 × Bool → Finset B := colorSample e κ
  have hμ : ∀ x, 0 ≤ μ x := fun _ => by norm_num [μ]
  have hsum : ∑ x, μ x = 1 := by
    simp only [μ, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num
  have hproj_r₀ : Projects μ r₀ (corner 0) := by
    intro s b
    fin_cases s <;> cases b <;>
      simp [μ, r₀, corner, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  have hproj_r : Projects μ r (corner 0) :=
    Triangles.reorder_uniform hproj_r₀ σ.symm
  have hproj_t : ∀ i, Projects μ (fun x => t x i) (corner 0) := fun i =>
    Triangles.reorder_uniform hproj_r₀ (κ i).symm
  have hr_parity (x : Fin 3 × Bool) (j : Fin 4) :
      parity (r x) j = parity (r₀ x) (κ (u j).1 (u j).2) := by
    have h := Cycle.reorderPattern_parity σ.symm (r₀ x) (σ j)
    rw [Equiv.symm_apply_apply] at h
    simpa only [r, σ, Equiv.ofBijective_apply] using h
  have ht_parity (x : Fin 3 × Bool) (i : I) (j : Fin 4) :
      parity (t x i) j = parity (r₀ x) (κ i j) := by
    simpa only [t, Equiv.symm_apply_apply] using
      Cycle.reorderPattern_parity (κ i).symm (r₀ x) (κ i j)
  have hhalf : ∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2 := by
    intro b
    have hm : (∑ x, if b ∈ S x then μ x else 0) =
        ∑ x, if parity (r₀ x) (κ (e b).1.1 (e b).1.2) then μ x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      simp [S, colorSample, r₀]
    rw [hm, Cycle.sample_bitMass hproj_r₀]
    exact (feasibleRegion_iff_moments.mp ⟨(corner_valid 0).1, (corner_valid 0).2.1⟩).2.1 _
  have hjoin : ∀ p ∈ F, ∀ f : Fin 3 × Bool → I → I,
      (∀ x, ∀ b ∈ S x, f x (lower e b).1 = f x (lower e b).2) →
      (∑ x, if f x p.1 ≠ f x p.2 then μ x else 0) ≤ 1 / 6 := by
    intro p hp f hf
    obtain ⟨T, hTcard, hTconn⟩ := hfive p hp
    let D : Finset (Fin 3 × Bool) := univ.filter fun x => f x p.1 ≠ f x p.2
    have hsub : D ⊆ univ \ T := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ x, fun hxT => (mem_filter.mp hx).2 ?_⟩
      exact pair_eq_of_bool_connected (hTconn x hxT) (hf x)
    have hDcard : D.card ≤ 1 := by
      have hle : D.card ≤ (univ \ T).card := card_le_card hsub
      have hcompl : (univ \ T).card = (univ : Finset (Fin 3 × Bool)).card - T.card :=
        card_sdiff (subset_univ T)
      have huniv : (univ : Finset (Fin 3 × Bool)).card = 6 := by decide
      omega
    have hsumD : (∑ x : Fin 3 × Bool, if f x p.1 ≠ f x p.2 then μ x else 0) =
        (D.card : ℝ) * (1 / 6) := by
      rw [← sum_filter]
      simp [D, μ]
    have hDreal : (D.card : ℝ) ≤ 1 := by exact_mod_cast hDcard
    rw [hsumD]
    linarith
  refine hasRule_of_pairs hu hreg (c := fun _ => 0) hμ hsum hproj_r hproj_t hhalf F hc hjoin
    fun x => ⟨fun j => ?_, fun b => ?_⟩
  · rw [ht_parity, hr_parity]
  · simp only [ht_parity, S, colorSample, r₀, mem_filter, mem_univ, true_and, he b, and_self]

#print axioms hasRule_of_pairs
#print axioms color_pair_rule

end
end CutParityLaw
