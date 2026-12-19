import PortRigid
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Sparsity bound for a rigid symmetric matrix

A symmetric real matrix `b` with zero diagonal has nonzero entries only in rows in a finite set `R`.
A finite family `d` gives linear constraints on `b`.
For the port table, one constraint suffices for each tight block union and its complement.
No different symmetric matrix has the same zero entries, the same row sums, and the same values of `d`.
The number of nonzero entries of `b` is at most `2 * (R.card + Fintype.card T)`.
-/

open scoped BigOperators

namespace TightChain

open Finset

/-- The number of nonzero entries of a rigid symmetric matrix is less than or equal to
two times `R.card + Fintype.card T`. -/
theorem table_rank
    {P T : Type*} [Fintype P] [DecidableEq P] [Fintype T]
    {b : P → P → ℝ} {d : T → (P → P → ℝ) →ₗ[ℝ] ℝ} {R : Finset P}
    (hsym : ∀ u v, b u v = b v u)
    (hdiag : ∀ u, b u u = 0)
    (hr : ∀ u v, b u v ≠ 0 → u ∈ R)
    (hrigid : ∀ y : P → P → ℝ,
      (∀ u v, y u v = y v u) →
      (∀ u v, b u v = 0 → y u v = 0) →
      (∀ u, ∑ v, y u v = ∑ v, b u v) →
      (∀ t, d t y = d t b) →
      y = b) :
    ((univ : Finset (P × P)).filter (fun e => b e.1 e.2 ≠ 0)).card ≤
      2 * (R.card + Fintype.card T) := by
  let ord : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let S : Finset (P × P) := (univ : Finset (P × P)).filter (fun e => b e.1 e.2 ≠ 0)
  let E : Finset (P × P) :=
    (univ : Finset (P × P)).filter (fun e => ord e.1 < ord e.2 ∧ b e.1 e.2 ≠ 0)
  let E' : Finset (P × P) :=
    (univ : Finset (P × P)).filter (fun e => ord e.2 < ord e.1 ∧ b e.1 e.2 ≠ 0)
  have hS : S = E ∪ E' := by
    ext ⟨u, v⟩
    simp only [S, E, E', mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hne
      have huv : u ≠ v := by
        rintro rfl
        exact hne (hdiag u)
      rcases lt_or_gt_of_ne (ord.injective.ne huv) with hlt | hgt
      · exact Or.inl ⟨hlt, hne⟩
      · exact Or.inr ⟨hgt, hne⟩
    · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
  have hdisj : Disjoint E E' := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  have hE' : E'.card = E.card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      have h := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, h.1, by simpa [hsym] using h.2⟩
    · intro e₁ _ e₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro e he
      have h := (mem_filter.mp he).2
      exact ⟨(e.2, e.1), mem_filter.mpr ⟨mem_univ _, h.1, by simpa [hsym] using h.2⟩, by cases e; rfl⟩
  have hScard : S.card = 2 * E.card := by
    rw [hS, card_union_of_disjoint hdisj, hE', two_mul]
  have hrev : ∀ u v, (u, v) ∈ E → (v, u) ∉ E := fun u v h1 h2 =>
    lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  let M : (↑E → ℝ) →ₗ[ℝ] (P → P → ℝ) :=
    { toFun := fun w u v =>
        if h : (u, v) ∈ E then w ⟨(u, v), h⟩
        else if h' : (v, u) ∈ E then w ⟨(v, u), h'⟩
        else 0
      map_add' := fun w z => by
        funext u v
        by_cases h1 : (u, v) ∈ E <;> by_cases h2 : (v, u) ∈ E <;> simp [h1, h2]
      map_smul' := fun c w => by
        funext u v
        by_cases h1 : (u, v) ∈ E <;> by_cases h2 : (v, u) ∈ E <;> simp [h1, h2] }
  have hMsym : ∀ w u v, M w u v = M w v u := fun w u v => by
    by_cases h1 : (u, v) ∈ E
    · simp [M, h1, hrev u v h1]
    · by_cases h2 : (v, u) ∈ E <;> simp [M, h1, h2]
  have hMsupp : ∀ w u v, b u v = 0 → M w u v = 0 := fun w u v h0 => by
    have h1 : (u, v) ∉ E := fun h => (mem_filter.mp h).2.2 h0
    have h2 : (v, u) ∉ E := fun h => (mem_filter.mp h).2.2 (by rwa [hsym])
    simp [M, h1, h2]
  let Φ : (↑E → ℝ) →ₗ[ℝ] (↑R → ℝ) × (T → ℝ) :=
    { toFun := fun w => (fun u => ∑ v, M w u.1 v, fun t => d t (M w))
      map_add' := fun w z =>
        Prod.ext
          (funext fun u => by simp [Finset.sum_add_distrib])
          (funext fun t => by simp)
      map_smul' := fun c w =>
        Prod.ext
          (funext fun u => by simp [Finset.mul_sum])
          (funext fun t => by simp) }
  have hΦ : Function.Injective Φ := by
    intro w z hwz
    have hΔ : Φ (w - z) = 0 := by rw [map_sub, hwz, sub_self]
    have hrowR : ∀ u ∈ R, ∑ v, M (w - z) u v = 0 := fun u hu =>
      congrFun (congrArg Prod.fst hΔ) ⟨u, hu⟩
    have hd0 : ∀ t, d t (M (w - z)) = 0 := fun t =>
      congrFun (congrArg Prod.snd hΔ) t
    have hy : b + M (w - z) = b := by
      refine hrigid (b + M (w - z)) ?_ ?_ ?_ ?_
      · intro u v
        simp only [Pi.add_apply]
        rw [hsym u v, hMsym (w - z) u v]
      · intro u v h0
        simp only [Pi.add_apply]
        rw [h0, hMsupp (w - z) u v h0, add_zero]
      · intro u
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        have hzero : ∑ v, M (w - z) u v = 0 := by
          by_cases hu : u ∈ R
          · exact hrowR u hu
          · exact Finset.sum_eq_zero fun v _ =>
              hMsupp (w - z) u v (by_contra fun hne => hu (hr u v hne))
        rw [hzero, add_zero]
      · intro t
        rw [map_add, hd0 t, add_zero]
    have hM0 : M (w - z) = 0 := add_eq_left.mp hy
    funext e
    apply sub_eq_zero.mp
    have he := congrFun (congrFun hM0 e.1.1) e.1.2
    simpa [M, e.2] using he
  have hrank : E.card ≤ R.card + Fintype.card T := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  calc
    S.card = 2 * E.card := hScard
    _ ≤ 2 * (R.card + Fintype.card T) := Nat.mul_le_mul_left 2 hrank

#print axioms table_rank

open FractionalCuts

/-- The number of edges between ports is at most the number of occupied ports plus the number of selected cuts. -/
theorem port_rank
    {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderTop (W i)] [∀ i, OrderBot (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {T : Type} [Fintype T]
    (U : T → Finset I)
    (hU : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → ∃ t, S = U t ∨ S = (U t)ᶜ) :
    ((univ : Finset ((I × Bool) × (I × Bool))).filter
      (fun e => portWeight legPort x e.1 e.2 ≠ 0)).card ≤
      2 * ((univ.image (legPort (W := W))).card + Fintype.card T) := by
  let b : (I × Bool) → (I × Bool) → ℝ := portWeight legPort x
  let R : Finset (I × Bool) := univ.image (legPort (W := W))
  let d : T → ((I × Bool) → (I × Bool) → ℝ) →ₗ[ℝ] ℝ := fun t =>
    { toFun := fun y => cutWeight y (univ.filter fun p : I × Bool => p.1 ∈ U t)
      map_add' := fun y z => by
        unfold cutWeight crossWeight
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        unfold cutWeight crossWeight
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hsym : ∀ p q, b p q = b q p := portWeight_symm legPort hx.1.symm
  have hdiag : ∀ p, b p p = 0 := fun p => portWeight_same_block legPort x rfl
  have hr : ∀ p q, b p q ≠ 0 → p ∈ R := by
    intro p q hne
    by_contra hp
    apply hne
    unfold b portWeight
    split_ifs with h
    · rfl
    · refine Finset.sum_eq_zero fun u hu => ?_
      exact False.elim (hp (mem_image.mpr ⟨u, mem_univ u, (mem_filter.mp hu).2⟩))
  refine table_rank (b := b) (d := d) (R := R) hsym hdiag hr ?_
  intro y hysym hy0 hyrow hd
  refine port_rigid hx ht hysym hy0 hyrow ?_
  intro S hS hSc hcut
  obtain ⟨t, rfl | rfl⟩ := hU S hS hSc hcut
  · calc
      cutWeight y (univ.filter fun p : I × Bool => p.1 ∈ U t) = d t y := rfl
      _ = d t b := hd t
      _ = cutWeight x (armUnion W (U t)) := cutWeight_legPort x (U t)
      _ = 2 := hcut
  · have hcompl :
        (univ.filter fun p : I × Bool => p.1 ∈ (U t)ᶜ) =
          (univ.filter fun p : I × Bool => p.1 ∈ U t)ᶜ := by
      ext p
      simp
    calc
      cutWeight y (univ.filter fun p : I × Bool => p.1 ∈ (U t)ᶜ)
          = cutWeight y (univ.filter fun p : I × Bool => p.1 ∈ U t)ᶜ := by rw [hcompl]
      _ = cutWeight y (univ.filter fun p : I × Bool => p.1 ∈ U t) := cutWeight_compl hysym _
      _ = d t y := rfl
      _ = d t b := hd t
      _ = cutWeight b (univ.filter fun p : I × Bool => p.1 ∈ U t) := rfl
      _ = cutWeight b (univ.filter fun p : I × Bool => p.1 ∈ U t)ᶜ := (cutWeight_compl hsym _).symm
      _ = cutWeight b (univ.filter fun p : I × Bool => p.1 ∈ (U t)ᶜ) := by rw [hcompl]
      _ = cutWeight x (armUnion W (U t)ᶜ) := cutWeight_legPort x (U t)ᶜ
      _ = 2 := hcut

#print axioms port_rank

end TightChain
