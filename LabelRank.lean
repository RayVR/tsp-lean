import LabelMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Rank limit from label separation

A matrix with the separation property gives a linear map with a zero kernel.
The dimension of the domain is less than or equal to the dimension of the codomain.
This inequality gives a limit on the sum of partition ranks.
-/

namespace RailBridge
open Finset

variable {V E I J K : Type} [Field K] [Fintype I]
    {g : E → V × V} {S : I → Finset E} {A : J → I → K}

/-- Label separation gives a limit on the sum of partition ranks from `J` and `h`. -/
theorem Separates.rank [Fintype V] [Nonempty V] [DecidableEq V] [Fintype J]
    (ha : Separates g S A)
    (f : I → V → V) (h : V → V) (hc : ∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2)
    (hf : ∀ i u v, h u = h v → f i u = f i v) :
    (∑ i, ((univ.image (f i)).card - 1)) ≤ Fintype.card J * ((univ.image h).card - 1) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  let Q : I → Finset V := fun i => (univ.image (f i)).erase (f i v0)
  let R : Finset V := (univ.image h).erase (h v0)
  let val (x : ∀ i, ↥(Q i) → K) (i : I) (w : V) : K :=
    if hw : w ∈ Q i then x i ⟨w, hw⟩ else 0
  let ext (x : ∀ i, ↥(Q i) → K) (i : I) (v : V) : K := val x i (f i v)
  have hval_add (x y : ∀ i, ↥(Q i) → K) (i : I) (w : V) :
      val (x + y) i w = val x i w + val y i w := by
    by_cases hw : w ∈ Q i <;> simp [val, hw]
  have hval_smul (c : K) (x : ∀ i, ↥(Q i) → K) (i : I) (w : V) :
      val (c • x) i w = c * val x i w := by
    by_cases hw : w ∈ Q i <;> simp [val, hw]
  have hext_v0 (x : ∀ i, ↥(Q i) → K) (i : I) : ext x i v0 = 0 := by
    simp [ext, val, Q]
  have hrep_ex (r : ↥R) : ∃ v : V, h v = r.1 := by
    rcases mem_image.mp (mem_of_mem_erase r.2) with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  let rep (r : ↥R) : V := Classical.choose (hrep_ex r)
  have hrep (r : ↥R) : h (rep r) = r.1 := Classical.choose_spec (hrep_ex r)
  let T : (∀ i, ↥(Q i) → K) →ₗ[K] (J → ↥R → K) :=
    { toFun := fun x j r => ∑ i, A j i * ext x i (rep r)
      map_add' := fun x y => by
        ext j r
        simp [ext, hval_add, mul_add, sum_add_distrib]
      map_smul' := fun c x => by
        ext j r
        simp [ext, hval_smul, mul_left_comm, mul_sum] }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmix : ∀ j v, (∑ i, A j i * ext x i v) = 0 := by
      intro j v
      by_cases hv : h v = h v0
      · have h0 : ∀ i, ext x i v = 0 := fun i => by
          simp only [ext, hf i v v0 hv]
          exact hext_v0 x i
        simp [h0]
      · have hmem : h v ∈ R := mem_erase.mpr ⟨hv, mem_image_of_mem h (mem_univ v)⟩
        let r : ↥R := ⟨h v, hmem⟩
        have hfeq : ∀ i, ext x i v = ext x i (rep r) := fun i => by
          simp only [ext, hf i v (rep r) (hrep r).symm]
        calc
          ∑ i, A j i * ext x i v = ∑ i, A j i * ext x i (rep r) := by
            simp only [hfeq]
          _ = T x j r := rfl
          _ = 0 := by simp [hx]
    have hconst : ∀ i u v, ext x i u = ext x i v :=
      ha (ext x)
        (fun i e he => by simp only [ext, hc i e he])
        (fun j u v => by rw [hmix j u, hmix j v])
    funext i q
    rcases mem_image.mp (mem_of_mem_erase q.2) with ⟨v, _, hv⟩
    have hxq : ext x i v = x i q := by
      simp [ext, val, hv, q.2]
    rw [← hxq, hconst i v v0, hext_v0 x i]
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank K (∀ i, ↥(Q i) → K) = ∑ i, ((univ.image (f i)).card - 1) := by
    rw [Module.finrank_pi_fintype K]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi K, Fintype.card_coe]
    exact card_erase_of_mem (mem_image_of_mem (f i) (mem_univ v0))
  have hcod : Module.finrank K (J → ↥R → K) = Fintype.card J * ((univ.image h).card - 1) := by
    rw [Module.finrank_pi_fintype K]
    simp only [Module.finrank_pi K, Fintype.card_coe, sum_const, card_univ, smul_eq_mul]
    rw [card_erase_of_mem (mem_image_of_mem h (mem_univ v0))]
  rw [hdom, hcod] at hle
  exact hle

#print axioms Separates.rank

end RailBridge

/-!
# A common charge for all partitions
-/

namespace RailBridge
open Finset

variable {V E I J K : Type} [Field K] [Fintype I] [Fintype J] [Fintype V] [Nonempty V] [DecidableEq V]
    {g : E → V × V} {S : I → Finset E} {A : J → I → K}

/-- A bound on the weight of each column gives one charge for all edge subsets. -/
theorem Separates.bound (ha : Separates g S A)
    (p : I → ℝ) {w t : ℝ} (hw : 0 ≤ w) (hp : ∀ i, p i ≤ w)
    (ht : Fintype.card J * w ≤ t) : RankBound g S p t := by
  apply RankBound.of_vertex
  intro f h hc hf
  have hr := ha.rank h f hc hf
  calc
    _ ≤ ∑ i, w * (((univ.image (h i)).card - 1 : ℕ) : ℝ) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (by positivity)
    _ ≤ w * ((Fintype.card J : ℝ) * (((univ.image f).card - 1 : ℕ) : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hw
    _ = (((univ.image f).card - 1 : ℕ) : ℝ) * (Fintype.card J * w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

#print axioms Separates.bound

end RailBridge
