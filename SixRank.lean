import EightRank
import PartitionCharge

/-!
# Partition bounds for six samples

Six equal samples include each edge 3 times.
Each usual cut has a minimum of 12 with a maximum total vertex charge of 4.
In sample 4, a singleton cut at vertex `v` has a minimum of 3.
-/

namespace CutParityLaw.Triangles

open Finset

noncomputable section

private theorem crossing_subset_sdiff {B I : Type} [Fintype B] [DecidableEq B] [DecidableEq I]
    {g : B → I × I} {P Sx : Finset B} {f : I → I}
    (hf : ∀ e, e ∈ Sx ∨ e ∉ P → f (g e).1 = f (g e).2) :
    (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P \ Sx := by
  intro e he
  have hne : f (g e).1 ≠ f (g e).2 := (mem_filter.mp he).2
  refine mem_sdiff.mpr ⟨?_, ?_⟩
  · by_contra hnP
    exact hne (hf e (Or.inr hnP))
  · intro heS
    exact hne (hf e (Or.inl heS))

private theorem normal_sample_bound {B I : Type} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]
    {g : B → I × I} {P Sx : Finset B} {f : I → I}
    (hf : ∀ e, e ∈ Sx ∨ e ∉ P → f (g e).1 = f (g e).2)
    {a : I → ℕ} (hbudget : ∑ i : I, a i ≤ 4)
    (hcut : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      (∀ e ∈ Sx, z (g e).1 = z (g e).2) →
      12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
        ∑ i ∈ univ.filter (fun i => z i = true), a i)
    (hn : 2 ≤ (univ.image f).card) :
    12 * ((univ.image f).card - 1) + 8 ≤ 2 * (P \ Sx).card := by
  have hpart := RailBridge.partition_edges g f 12 a (by
    intro j hj hother
    obtain ⟨u, _, hu⟩ := mem_image.mp hj
    let z : I → Bool := fun i => decide (f i = j)
    have hnc : PathSubtour.Nonconstant z := by
      obtain ⟨w, hw⟩ := hother
      exact ⟨w, u, by simp [z, hu, hw]⟩
    have hs : ∀ e ∈ Sx, z (g e).1 = z (g e).2 := by
      intro e he
      exact congrArg (fun q => decide (q = j)) (hf e (Or.inl he))
    simpa only [z, decide_eq_true_eq] using hcut z hnc hs) (by omega)
  have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ (P \ Sx).card :=
    card_le_card (crossing_subset_sdiff hf)
  omega

private theorem exceptional_edge_lower {B I : Type} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]
    {g : B → I × I} {P Sx : Finset B} {f : I → I}
    (hf : ∀ e, e ∈ Sx ∨ e ∉ P → f (g e).1 = f (g e).2)
    {a : I → ℕ} (hbudget : ∑ i : I, a i ≤ 4) {v : I}
    (hcut : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      (∀ e ∈ Sx, z (g e).1 = z (g e).2) →
      12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
          ∑ i ∈ univ.filter (fun i => z i = true), a i ∨
        ((univ.filter (fun i => z i = true) = {v} ∨
          univ.filter (fun i => z i = false) = {v}) ∧
          3 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card))
    (hn : 2 ≤ (univ.image f).card) :
    3 ≤ (P \ Sx).card := by
  obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (univ.image f).card)
  obtain ⟨u, _, hu⟩ := mem_image.mp hj
  obtain ⟨j', hj', hne⟩ := exists_ne_of_one_lt_card (by omega : 1 < (univ.image f).card) j
  obtain ⟨w, _, hw⟩ := mem_image.mp hj'
  let z : I → Bool := fun i => decide (f i = j)
  have hnc : PathSubtour.Nonconstant z := ⟨w, u, by simp [z, hu, hw, hne]⟩
  have hs : ∀ e ∈ Sx, z (g e).1 = z (g e).2 := by
    intro e he
    exact congrArg (fun q => decide (q = j)) (hf e (Or.inl he))
  have h3 : 3 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card := by
    rcases hcut z hnc hs with h12 | ⟨_, h3⟩
    · have hsum_le : ∑ i ∈ univ.filter (fun i => z i = true), a i ≤ ∑ i : I, a i :=
        sum_le_sum_of_subset (subset_univ _)
      omega
    · exact h3
  have hsub : (univ.filter fun e => z (g e).1 ≠ z (g e).2) ⊆
      (univ.filter fun e => f (g e).1 ≠ f (g e).2) := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ e, fun heq => (mem_filter.mp he).2 ?_⟩
    simp [z, heq]
  exact h3.trans ((card_le_card hsub).trans (card_le_card (crossing_subset_sdiff hf)))

private theorem exceptional_sample_bound {B I : Type} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]
    {g : B → I × I} {P Sx : Finset B} {f : I → I}
    (hf : ∀ e, e ∈ Sx ∨ e ∉ P → f (g e).1 = f (g e).2)
    {a : I → ℕ} (hbudget : ∑ i : I, a i ≤ 4) {v : I}
    (hcut : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      (∀ e ∈ Sx, z (g e).1 = z (g e).2) →
      12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
          ∑ i ∈ univ.filter (fun i => z i = true), a i ∨
        ((univ.filter (fun i => z i = true) = {v} ∨
          univ.filter (fun i => z i = false) = {v}) ∧
          3 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card))
    (hn : 2 ≤ (univ.image f).card) :
    12 * ((univ.image f).card - 1) ≤ 2 * (P \ Sx).card + 6 := by
  by_cases hn2 : (univ.image f).card = 2
  · have h3 := exceptional_edge_lower hf hbudget hcut hn
    omega
  have hn3 : 3 ≤ (univ.image f).card := by omega
  let a' : I → ℕ := fun i => a i + if i = v then 9 else 0
  have hbudget' : ∑ i : I, a' i ≤ 13 := by
    have hsum : ∑ i : I, a' i = (∑ i : I, a i) + 9 := by
      simp [a', sum_add_distrib]
    omega
  have hpart := RailBridge.partition_edges g f 12 a' (by
    intro j hj hother
    obtain ⟨u, _, hu⟩ := mem_image.mp hj
    let z : I → Bool := fun i => decide (f i = j)
    have hnc : PathSubtour.Nonconstant z := by
      obtain ⟨w, hw⟩ := hother
      exact ⟨w, u, by simp [z, hu, hw]⟩
    have hs : ∀ e ∈ Sx, z (g e).1 = z (g e).2 := by
      intro e he
      exact congrArg (fun q => decide (q = j)) (hf e (Or.inl he))
    rcases hcut z hnc hs with h12 | ⟨hcase, h3⟩
    · have hle : ∑ i ∈ univ.filter (fun i => z i = true), a i ≤
          ∑ i ∈ univ.filter (fun i => f i = j), a' i := by
        have hfilt : univ.filter (fun i => z i = true) = univ.filter (fun i => f i = j) := by
          ext i
          simp [z]
        rw [hfilt]
        exact sum_le_sum fun i _ => Nat.le_add_right _ _
      change 12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
        ∑ i ∈ univ.filter (fun i => f i = j), a' i
      omega
    · have hnot_false : univ.filter (fun i => z i = false) ≠ {v} := by
        intro hfalse
        have herase : 1 < ((univ.image f).erase j).card := by
          rw [card_erase_of_mem hj]
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := one_lt_card.mp herase
        obtain ⟨u₁, _, hu₁⟩ := mem_image.mp (mem_erase.mp hj₁).2
        obtain ⟨u₂, _, hu₂⟩ := mem_image.mp (mem_erase.mp hj₂).2
        have hu₁f : u₁ ∈ univ.filter (fun i => z i = false) := by
          simp [z, hu₁, (mem_erase.mp hj₁).1]
        have hu₂f : u₂ ∈ univ.filter (fun i => z i = false) := by
          simp [z, hu₂, (mem_erase.mp hj₂).1]
        rw [hfalse, mem_singleton] at hu₁f hu₂f
        exact hj12 (by rw [← hu₁, ← hu₂, hu₁f, hu₂f])
      have htrue : univ.filter (fun i => z i = true) = {v} :=
        hcase.resolve_right hnot_false
      have hfilt : univ.filter (fun i => f i = j) = {v} := by
        simpa [z] using htrue
      rw [hfilt, sum_singleton]
      have hav : 9 ≤ a' v := by simp [a']
      change 12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card + a' v
      omega) (by omega)
  have hcross : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ (P \ Sx).card :=
    card_le_card (crossing_subset_sdiff hf)
  omega

/-- Six equal samples give the partition bound of `1 / 12` with one singleton cut at `v` in sample 4. -/
theorem six_rank {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (g : B → I × I) (S : Fin 6 → Finset B)
    (hfreq : ∀ e : B, (univ.filter fun x : Fin 6 => e ∈ S x).card = 3)
    (a : I → ℕ) (hbudget : ∑ i : I, a i ≤ 4) (v : I)
    (hcut : ∀ (x : Fin 6) (z : I → Bool), PathSubtour.Nonconstant z →
      (∀ e ∈ S x, z (g e).1 = z (g e).2) →
      12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
          ∑ i ∈ univ.filter (fun i => z i = true), a i ∨
        (x = 4 ∧
          (univ.filter (fun i => z i = true) = {v} ∨
           univ.filter (fun i => z i = false) = {v}) ∧
          3 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card)) :
    RailBridge.PartitionBounds (fun _ : Fin 6 => g) S (fun _ => 1 / 6) (fun _ => 1 / 12) := by
  intro P f hf
  have hsum_m : ∑ x : Fin 6, (P \ S x).card = 3 * P.card := by
    calc
      ∑ x : Fin 6, (P \ S x).card
          = ∑ x : Fin 6, ∑ e ∈ P, if e ∉ S x then 1 else 0 := by
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_filter]
            have hfilt : P.filter (fun e => e ∉ S x) = P \ S x := by
              ext e
              simp [mem_sdiff]
            rw [hfilt]
            simp
      _ = ∑ e ∈ P, ∑ x : Fin 6, if e ∉ S x then 1 else 0 := sum_comm
      _ = ∑ _e ∈ P, 3 := by
            refine sum_congr rfl fun e _ => ?_
            have hcard : (univ.filter fun x : Fin 6 => e ∈ S x).card +
                (univ.filter fun x : Fin 6 => e ∉ S x).card = 6 := by
              simpa using filter_card_add_filter_neg_card_eq_card
                (s := (univ : Finset (Fin 6))) (p := fun x => e ∈ S x)
            have h3 := hfreq e
            rw [← card_filter]
            omega
      _ = 3 * P.card := by
            simp [mul_comm]
  have hnorm_slack (x : Fin 6) (hx : x ≠ 4) (hn : 2 ≤ (univ.image (f x)).card) :
      12 * ((univ.image (f x)).card - 1) + 8 ≤ 2 * (P \ S x).card := by
    refine normal_sample_bound (hf x) hbudget ?_ hn
    intro z hnc hs
    rcases hcut x z hnc hs with h12 | ⟨hx4, _⟩
    · exact h12
    · exact False.elim (hx hx4)
  have hnorm_le (x : Fin 6) (hx : x ≠ 4) :
      12 * ((univ.image (f x)).card - 1) ≤ 2 * (P \ S x).card := by
    by_cases hn : (univ.image (f x)).card ≤ 1
    · have hz : (univ.image (f x)).card - 1 = 0 := Nat.sub_eq_zero_of_le hn
      simp [hz]
    · have hs := hnorm_slack x hx (by omega)
      omega
  have hcut4 : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      (∀ e ∈ S 4, z (g e).1 = z (g e).2) →
      12 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
          ∑ i ∈ univ.filter (fun i => z i = true), a i ∨
        ((univ.filter (fun i => z i = true) = {v} ∨
          univ.filter (fun i => z i = false) = {v}) ∧
          3 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card) := by
    intro z hnc hs
    rcases hcut 4 z hnc hs with h12 | ⟨_, hcase, h3⟩
    · exact Or.inl h12
    · exact Or.inr ⟨hcase, h3⟩
  have hnat : ∑ x : Fin 6, 12 * ((univ.image (f x)).card - 1) ≤ 6 * P.card := by
    by_cases h4 : (univ.image (f 4)).card ≤ 1
    · calc
        ∑ x : Fin 6, 12 * ((univ.image (f x)).card - 1)
            ≤ ∑ x : Fin 6, 2 * (P \ S x).card := by
              refine sum_le_sum fun x _ => ?_
              by_cases hx : x = 4
              · subst hx
                have hz : (univ.image (f 4)).card - 1 = 0 := Nat.sub_eq_zero_of_le h4
                simp [hz]
              · exact hnorm_le x hx
        _ = 2 * ∑ x : Fin 6, (P \ S x).card := (mul_sum _ _ _).symm
        _ = 6 * P.card := by rw [hsum_m]; omega
    · have h4ge : 2 ≤ (univ.image (f 4)).card := by omega
      have h4bound : 12 * ((univ.image (f 4)).card - 1) ≤ 2 * (P \ S 4).card + 6 :=
        exceptional_sample_bound (hf 4) hbudget hcut4 h4ge
      by_cases hother : ∃ x₀ : Fin 6, x₀ ≠ 4 ∧ 2 ≤ (univ.image (f x₀)).card
      · obtain ⟨x₀, hx₀, hn₀⟩ := hother
        have hx₀bound := hnorm_slack x₀ hx₀ hn₀
        have hx₀mem : x₀ ∈ (univ : Finset (Fin 6)).erase 4 :=
          mem_erase.mpr ⟨hx₀, mem_univ x₀⟩
        have hsplitL : ∑ x : Fin 6, 12 * ((univ.image (f x)).card - 1) =
            12 * ((univ.image (f 4)).card - 1) + 12 * ((univ.image (f x₀)).card - 1) +
            ∑ x ∈ ((univ : Finset (Fin 6)).erase 4).erase x₀,
              12 * ((univ.image (f x)).card - 1) := by
          rw [← add_sum_erase _ _ (mem_univ (4 : Fin 6)), ← add_sum_erase _ _ hx₀mem, add_assoc]
        have hsplitR : ∑ x : Fin 6, 2 * (P \ S x).card =
            2 * (P \ S 4).card + 2 * (P \ S x₀).card +
            ∑ x ∈ ((univ : Finset (Fin 6)).erase 4).erase x₀, 2 * (P \ S x).card := by
          rw [← add_sum_erase _ _ (mem_univ (4 : Fin 6)), ← add_sum_erase _ _ hx₀mem, add_assoc]
        have hrest :
            ∑ x ∈ ((univ : Finset (Fin 6)).erase 4).erase x₀,
              12 * ((univ.image (f x)).card - 1) ≤
            ∑ x ∈ ((univ : Finset (Fin 6)).erase 4).erase x₀, 2 * (P \ S x).card := by
          refine sum_le_sum fun x hx => ?_
          exact hnorm_le x (mem_erase.mp (mem_erase.mp hx).2).1
        have htot : ∑ x : Fin 6, 2 * (P \ S x).card = 6 * P.card := by
          rw [← mul_sum, hsum_m]
          omega
        omega
      · push_neg at hother
        have hsum4 : ∑ x : Fin 6, 12 * ((univ.image (f x)).card - 1) =
            12 * ((univ.image (f 4)).card - 1) := by
          refine sum_eq_single 4 (fun x _ hx => ?_) (fun h => (h (mem_univ 4)).elim)
          have hle1 : (univ.image (f x)).card ≤ 1 := by
            have := hother x hx
            omega
          have hz : (univ.image (f x)).card - 1 = 0 := Nat.sub_eq_zero_of_le hle1
          simp [hz]
        have h3 : 3 ≤ (P \ S 4).card := exceptional_edge_lower (hf 4) hbudget hcut4 h4ge
        have hleP : (P \ S 4).card ≤ P.card := card_le_card sdiff_subset
        omega
  have hreal : ∑ x : Fin 6, (12 : ℝ) * (((univ.image (f x)).card - 1 : ℕ) : ℝ) ≤
      6 * (P.card : ℝ) := by
    exact_mod_cast hnat
  calc
    ∑ x : Fin 6, (1 / 6 : ℝ) * (((univ.image (f x)).card - 1 : ℕ) : ℝ)
        = (1 / 72 : ℝ) * ∑ x : Fin 6, (12 : ℝ) * (((univ.image (f x)).card - 1 : ℕ) : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => by ring
    _ ≤ (1 / 72 : ℝ) * (6 * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal (by norm_num)
    _ = ∑ _e ∈ P, (1 / 12 : ℝ) := by
          simp only [sum_const, nsmul_eq_mul]
          ring

#print axioms six_rank

end

end CutParityLaw.Triangles
