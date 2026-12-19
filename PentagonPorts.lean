import LegPortReduction
import ArmOrder

/-!
# Port map on five tight legs

Five ordered blocks divide the vertex set `Σ i : Fin 5, W i`.
For different blocks, the four port weights sum to the weight between the blocks.
When `x` is symmetric, nonnegative, and half-integral, each `portWeight` value is half-integral.
If each pair of different blocks has mass `1 / 2`, then only one port pair has weight `1 / 2`.
If each port has row sum `1`, then two other legs connect to port `false` of each leg.
-/

namespace TightChain

open Finset
open scoped BigOperators

private lemma sum_legPort_block {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [∀ i, DecidableEq (W i)]
    (i : I) (g : (Σ k, W k) → ℝ) :
    (∑ a : Bool, ∑ u ∈ univ.filter (fun u : Σ k, W k => legPort u = (i, a)), g u) =
      ∑ u : W i, g ⟨i, u⟩ := by
  have hpart (a : Bool) :
      univ.filter (fun u : Σ k, W k => legPort u = (i, a)) =
        (univ.filter (fun u : W i => decide (u ≠ ⊥) = a)).image (Sigma.mk i) := by
    ext ⟨j, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, legPort, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ha⟩
      exact ⟨w, ha, rfl⟩
    · rintro ⟨u, hu, hEq⟩
      cases hEq
      exact ⟨rfl, hu⟩
  simp_rw [hpart]
  have hinj : Function.Injective (Sigma.mk i : W i → Σ k, W k) := fun _ _ h => by cases h; rfl
  have hstep (a : Bool) :
      (∑ u ∈ (univ.filter (fun u : W i => decide (u ≠ ⊥) = a)).image (Sigma.mk i), g u) =
        ∑ u ∈ univ.filter (fun u : W i => decide (u ≠ ⊥) = a), g ⟨i, u⟩ :=
    Finset.sum_image fun _ _ _ _ h => hinj h
  simp_rw [hstep]
  exact Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (W i)))
    (t := (univ : Finset Bool)) (g := fun u : W i => decide (u ≠ ⊥))
    (fun _ _ => mem_univ _) (fun u => g ⟨i, u⟩)

/-- Show that the sum of `portWeight legPort x` between two different blocks is equal to the block mass. -/
theorem sum_portWeight_legPort_blocks {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [∀ i, DecidableEq (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) {i j : I} (hij : i ≠ j) :
    (∑ a : Bool, ∑ b : Bool, portWeight legPort x (i, a) (j, b)) =
      ∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ := by
  have hpw (a b : Bool) :
      portWeight legPort x (i, a) (j, b) =
        ∑ u ∈ univ.filter (fun u : Σ k, W k => legPort u = (i, a)),
          ∑ v ∈ univ.filter (fun v : Σ k, W k => legPort v = (j, b)), x u v := by
    unfold portWeight
    exact if_neg hij
  simp_rw [hpw]
  calc
    (∑ a : Bool, ∑ b : Bool,
        ∑ u ∈ univ.filter (fun u : Σ k, W k => legPort u = (i, a)),
          ∑ v ∈ univ.filter (fun v : Σ k, W k => legPort v = (j, b)), x u v)
      = ∑ a : Bool,
          ∑ u ∈ univ.filter (fun u : Σ k, W k => legPort u = (i, a)),
            ∑ b : Bool, ∑ v ∈ univ.filter (fun v : Σ k, W k => legPort v = (j, b)), x u v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a : Bool, ∑ u ∈ univ.filter (fun u : Σ k, W k => legPort u = (i, a)),
          ∑ v : W j, x u ⟨j, v⟩ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
        exact sum_legPort_block j (fun v => x u v)
    _ = ∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ :=
        sum_legPort_block i (fun u => ∑ v : W j, x u ⟨j, v⟩)

/-- Show that half-integral edge weights give half-integral values of `portWeight`. -/
theorem portWeight_half_integral {I V : Type*} [DecidableEq I] [Fintype V]
    (port : V → I × Bool) {x : V → V → ℝ}
    (hhalf : ∀ u v : V, ∃ k : ℕ, 2 * x u v = k) (p q : I × Bool) :
    ∃ k : ℕ, 2 * portWeight port x p q = k := by
  unfold portWeight
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    exact ⟨0, by simp⟩
  · rw [if_neg h]
    refine exists_nat_two_mul_sum _ _ fun u _ => ?_
    exact exists_nat_two_mul_sum _ _ fun v _ => hhalf u v

private lemma bool_pair_half_integral_sum_half (f : Bool → Bool → ℝ)
    (hhalf : ∀ a b, ∃ k : ℕ, 2 * f a b = k)
    (hsum : (∑ a : Bool, ∑ b : Bool, f a b) = 1 / 2) :
    ∃ a₀ b₀ : Bool, ∀ a b : Bool, f a b = if a = a₀ ∧ b = b₀ then (1 / 2 : ℝ) else 0 := by
  choose k hk using hhalf
  have hksum_real :
      ((k false false + k false true + k true false + k true true : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
    have h2 : 2 * (∑ a : Bool, ∑ b : Bool, f a b) = 1 := by linarith
    simp only [Fintype.sum_bool] at h2
    push_cast
    linarith [hk false false, hk false true, hk true false, hk true true]
  have hksum : k false false + k false true + k true false + k true true = 1 :=
    Nat.cast_injective hksum_real
  have hval (a b : Bool) : f a b = (k a b : ℝ) / 2 := by linarith [hk a b]
  by_cases hff : k false false = 1
  · have hft : k false true = 0 := by omega
    have htf : k true false = 0 := by omega
    have htt : k true true = 0 := by omega
    refine ⟨false, false, fun a b => ?_⟩
    cases a <;> cases b <;> simp [hval, hff, hft, htf, htt]
  · by_cases hft : k false true = 1
    · have hff0 : k false false = 0 := by omega
      have htf : k true false = 0 := by omega
      have htt : k true true = 0 := by omega
      refine ⟨false, true, fun a b => ?_⟩
      cases a <;> cases b <;> simp [hval, hff0, hft, htf, htt]
    · by_cases htf : k true false = 1
      · have hff0 : k false false = 0 := by omega
        have hft0 : k false true = 0 := by omega
        have htt : k true true = 0 := by omega
        refine ⟨true, false, fun a b => ?_⟩
        cases a <;> cases b <;> simp [hval, hff0, hft0, htf, htt]
      · have hff0 : k false false = 0 := by omega
        have hft0 : k false true = 0 := by omega
        have htf0 : k true false = 0 := by omega
        have htt : k true true = 1 := by omega
        refine ⟨true, true, fun a b => ?_⟩
        cases a <;> cases b <;> simp [hval, hff0, hft0, htf0, htt]

/-- Give a port map `d` for a half-integral matrix `x` on five legs.
Each pair of different legs has weight `1 / 2` on one port pair and `0` on the other three.
At each leg `i`, two other legs connect to port `false`. -/
theorem pentagon_ports
    {W : Fin 5 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderBot (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ x u v)
    (hsymm : ∀ u v, x u v = x v u)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hmass : ∀ i j : Fin 5, i ≠ j → (∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩) = 1 / 2)
    (hrow : ∀ p : Fin 5 × Bool, ∑ q : Fin 5 × Bool, portWeight legPort x p q = 1) :
    ∃ d : Fin 5 → Fin 5 → Bool,
      (∀ i j a b, portWeight legPort x (i, a) (j, b) =
        if i ≠ j ∧ d i j = a ∧ d j i = b then (1 / 2 : ℝ) else 0) ∧
      (∀ i : Fin 5, (Finset.univ.filter (fun j => i ≠ j ∧ d i j = false)).card = 2) := by
  classical
  have _ := portWeight_nonneg legPort hnonneg
  let w : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ := portWeight legPort x
  let d : Fin 5 → Fin 5 → Bool := fun i j =>
    decide (0 < w (i, true) (j, false) + w (i, true) (j, true))
  have hw_formula : ∀ i j a b, w (i, a) (j, b) =
      if i ≠ j ∧ d i j = a ∧ d j i = b then (1 / 2 : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · intro a b
      subst hij
      simp [w, portWeight_same_block]
    · have hsum : (∑ a : Bool, ∑ b : Bool, w (i, a) (j, b)) = 1 / 2 := by
        rw [show (∑ a : Bool, ∑ b : Bool, w (i, a) (j, b)) =
            ∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ from
          sum_portWeight_legPort_blocks x hij]
        exact hmass i j hij
      obtain ⟨a₀, b₀, hab⟩ := bool_pair_half_integral_sum_half (fun a b => w (i, a) (j, b))
        (fun a b => portWeight_half_integral legPort hhalf (i, a) (j, b)) hsum
      have hd_ij : d i j = a₀ := by
        dsimp only [d]
        cases a₀ <;> cases b₀ <;> simp [hab]
      have hd_ji : d j i = b₀ := by
        dsimp only [d]
        have hsym_f : w (j, true) (i, false) = w (i, false) (j, true) :=
          portWeight_symm legPort hsymm (j, true) (i, false)
        have hsym_t : w (j, true) (i, true) = w (i, true) (j, true) :=
          portWeight_symm legPort hsymm (j, true) (i, true)
        rw [hsym_f, hsym_t]
        cases a₀ <;> cases b₀ <;> simp [hab]
      intro a b
      rw [hab a b, hd_ij, hd_ji]
      cases a <;> cases b <;> cases a₀ <;> cases b₀ <;> simp [hij]
  refine ⟨d, hw_formula, ?_⟩
  intro i
  have hrow_i : ∑ q : Fin 5 × Bool, w (i, false) q = 1 := hrow (i, false)
  rw [Fintype.sum_prod_type] at hrow_i
  have hinner (j : Fin 5) :
      (∑ b : Bool, w (i, false) (j, b)) =
        if i ≠ j ∧ d i j = false then (1 / 2 : ℝ) else 0 := by
    simp_rw [hw_formula i j false]
    by_cases h : i ≠ j ∧ d i j = false
    · rcases h with ⟨hij, hd⟩
      simp only [hij, hd, true_and, ↓reduceIte, Fintype.sum_bool]
      cases d j i <;> norm_num
    · have hfalse (b : Bool) : ¬ (i ≠ j ∧ d i j = false ∧ d j i = b) := by
        rintro ⟨hij, hd, _⟩
        exact h ⟨hij, hd⟩
      simp [h, hfalse]
  simp_rw [hinner] at hrow_i
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hrow_i
  have hcard_real :
      ((Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card : ℝ) = ((2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_injective hcard_real

#print axioms sum_portWeight_legPort_blocks
#print axioms portWeight_half_integral
#print axioms pentagon_ports

end TightChain
