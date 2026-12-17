import Mathlib.Tactic

/-!
A real weight on subsets of size `m` in `Fin L` has value `1` at `S` and values in `[-1, 1]`.
The sum of `a T * f T` is `0` for each function `f` that depends only on a maximum of `d` indices.
-/

namespace DirectedGap
open Finset

/-- A real weight on subsets of size `m` has value `1` at `S` and values in `[-1, 1]`.
The sum of `a T * f T` is `0` for each function `f` that depends only on a maximum of `d` indices. -/
theorem slice_trade {L m d : ℕ} (hm : d < m) (hL : m + d < L)
    (S : Finset (Fin L)) (hS : S.card = m) :
    ∃ a : Finset (Fin L) → ℝ, a S = 1 ∧ (∀ T, -1 ≤ a T ∧ a T ≤ 1) ∧
      ∀ (D : Finset (Fin L)), D.card ≤ d →
      ∀ f : Finset (Fin L) → ℝ, (∀ R T, (∀ i ∈ D, i ∈ R ↔ i ∈ T) → f R = f T) →
      ∑ T ∈ (univ : Finset (Fin L)).powersetCard m, a T * f T = 0 := by
  have hu_card : Fintype.card (Fin (d + 1)) ≤ Fintype.card {x // x ∈ S} := by
    simp only [Fintype.card_fin, Fintype.card_coe, hS]
    omega
  have hv_card : Fintype.card (Fin (d + 1)) ≤ Fintype.card {x // x ∈ Sᶜ} := by
    simp only [Fintype.card_fin, Fintype.card_coe, card_compl, hS]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hu_card
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hv_card
  let p : Fin (d + 1) → Fin L := fun k => (u k).1
  let q : Fin (d + 1) → Fin L := fun k => (v k).1
  have hp_mem : ∀ k, p k ∈ S := fun k => (u k).2
  have hq_mem : ∀ k, q k ∉ S := fun k => mem_compl.mp (v k).2
  have hp_inj : Function.Injective p := fun j k h => u.injective (Subtype.ext h)
  have hq_inj : Function.Injective q := fun j k h => v.injective (Subtype.ext h)
  have hpq : ∀ j k, p j ≠ q k := fun j k h => hq_mem k (h ▸ hp_mem j)
  let h : Finset (Fin (d + 1)) → Finset (Fin L) :=
    fun X => (S \ X.image p) ∪ X.image q
  have hh_empty : h ∅ = S := by
    simp [h]
  have hh_card : ∀ X, (h X).card = m := by
    intro X
    have hdisj : Disjoint (S \ X.image p) (X.image q) := by
      rw [disjoint_left]
      intro x hxS hxQ
      rcases mem_image.mp hxQ with ⟨k, _, rfl⟩
      exact hq_mem k (mem_sdiff.mp hxS).1
    have hsub : X.image p ⊆ S := by
      intro x hx
      rcases mem_image.mp hx with ⟨k, _, rfl⟩
      exact hp_mem k
    have hle : X.card ≤ m := by
      calc X.card = (X.image p).card := (card_image_of_injective X hp_inj).symm
        _ ≤ S.card := card_le_card hsub
        _ = m := hS
    rw [card_union_of_disjoint hdisj, card_sdiff hsub,
      card_image_of_injective X hp_inj, card_image_of_injective X hq_inj, hS]
    omega
  have hq_in_h : ∀ X k, q k ∈ h X ↔ k ∈ X := by
    intro X k
    simp only [h, mem_union, mem_sdiff, mem_image]
    constructor
    · rintro (⟨hS_mem, _⟩ | ⟨j, hj, hqj⟩)
      · exact False.elim (hq_mem k hS_mem)
      · exact hq_inj hqj ▸ hj
    · intro hk
      exact Or.inr ⟨k, hk, rfl⟩
  have hh_inj : Function.Injective h := by
    intro X Y hXY
    ext k
    rw [← hq_in_h X k, ← hq_in_h Y k, hXY]
  let a : Finset (Fin L) → ℝ := fun T =>
    ∑ X : Finset (Fin (d + 1)), if h X = T then (-1 : ℝ) ^ X.card else 0
  have ha_h : ∀ X, a (h X) = (-1 : ℝ) ^ X.card := by
    intro X
    simp [a, hh_inj.eq_iff]
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← hh_empty, ha_h]
    simp
  · intro T
    by_cases hT : ∃ X, h X = T
    · rcases hT with ⟨X, rfl⟩
      rw [ha_h]
      rcases neg_one_pow_eq_or ℝ X.card with h1 | h1 <;> rw [h1] <;> norm_num
    · have ha0 : a T = 0 := by
        apply sum_eq_zero
        intro X _
        have hne : h X ≠ T := fun hEq => hT ⟨X, hEq⟩
        simp [hne]
      rw [ha0]
      norm_num
  · intro D hD f hf
    have hsum : ∑ T ∈ (univ : Finset (Fin L)).powersetCard m, a T * f T =
        ∑ X : Finset (Fin (d + 1)), (-1 : ℝ) ^ X.card * f (h X) := by
      simp_rw [a, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [sum_ite_eq, if_pos (mem_powersetCard.mpr ⟨subset_univ _, hh_card X⟩)]
    rw [hsum]
    have hex : ∃ k : Fin (d + 1), p k ∉ D ∧ q k ∉ D := by
      by_contra hall
      push_neg at hall
      let g : Fin (d + 1) → Fin L := fun k => if p k ∈ D then p k else q k
      have hg_inj : Function.Injective g := by
        intro j k hjk
        dsimp only [g] at hjk
        split_ifs at hjk with hj hk hk
        · exact hp_inj hjk
        · exact False.elim (hpq j k hjk)
        · exact False.elim (hpq k j hjk.symm)
        · exact hq_inj hjk
      have hg_sub : (univ : Finset (Fin (d + 1))).image g ⊆ D := by
        intro x hx
        rcases mem_image.mp hx with ⟨k, _, rfl⟩
        dsimp only [g]
        split_ifs with hpk
        · exact hpk
        · exact hall k hpk
      have hcard : d + 1 ≤ D.card := by
        calc d + 1 = (univ : Finset (Fin (d + 1))).card := by simp
          _ = ((univ : Finset (Fin (d + 1))).image g).card :=
            (card_image_of_injective _ hg_inj).symm
          _ ≤ D.card := card_le_card hg_sub
      omega
    rcases hex with ⟨k, hpk, hqk⟩
    have hf_ins : ∀ X, k ∉ X → f (h (insert k X)) = f (h X) := by
      intro X _
      apply hf
      intro i hi
      have hip : i ≠ p k := fun hEq => hpk (hEq ▸ hi)
      have hiq : i ≠ q k := fun hEq => hqk (hEq ▸ hi)
      simp [h, hip, hiq]
    let e : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) :=
      fun X => if k ∈ X then X.erase k else insert k X
    have he_inv : Function.Involutive e := by
      intro X
      dsimp only [e]
      by_cases hk : k ∈ X
      · simp [hk, insert_erase hk]
      · simp [hk, erase_insert hk]
    let F : Finset (Fin (d + 1)) → ℝ := fun X => (-1 : ℝ) ^ X.card * f (h X)
    have hF_neg : ∀ X, F (e X) = -F X := by
      intro X
      dsimp only [F, e]
      by_cases hk : k ∈ X
      · rw [if_pos hk]
        have hXe : insert k (X.erase k) = X := insert_erase hk
        have hne : k ∉ X.erase k := not_mem_erase k X
        have hcard : X.card = (X.erase k).card + 1 := by
          rw [← card_insert_of_not_mem hne, hXe]
        have hfe : f (h (X.erase k)) = f (h X) := by
          rw [← hf_ins _ hne, hXe]
        rw [hcard, hfe, pow_succ]
        ring
      · rw [if_neg hk, card_insert_of_not_mem hk, hf_ins X hk, pow_succ]
        ring
    have hcomp : ∑ X : Finset (Fin (d + 1)), F (e X) = ∑ X : Finset (Fin (d + 1)), F X :=
      Equiv.sum_comp (he_inv.toPerm e) F
    have hneg : ∑ X : Finset (Fin (d + 1)), F (e X) = -∑ X : Finset (Fin (d + 1)), F X := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun X _ => hF_neg X
    linarith

#print axioms slice_trade

end DirectedGap
