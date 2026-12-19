import LegPortReduction
import UnionCuts

/-!
# Lift of signed port changes

A signed symmetric matrix `b` on ports is zero where `portWeight port x` is zero.
From `b`, `port_change` gives a signed symmetric matrix `z` on vertices.
The matrix `z` is zero where `x` is zero and on vertex pairs in the same block.
The matrix `z` gives `portWeight port z = b`.
Cuts of block unions have the same weight in the two tables.
Equal row sums at the ports give the block totals and the exterior weights at the bottom vertices.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

variable {I V : Type*} [DecidableEq I] [Fintype V]

/-- Give a signed symmetric matrix `z` on vertices from a signed symmetric matrix `b` on ports.
The matrix `z` is zero where `x` is zero and in each block, and gives `portWeight port z = b`. -/
theorem port_change (port : V → I × Bool) {x : V → V → ℝ}
    (hx_symm : ∀ u v, x u v = x v u)
    {b : (I × Bool) → (I × Bool) → ℝ}
    (hb_symm : ∀ p q, b p q = b q p)
    (hzero : ∀ p q, portWeight port x p q = 0 → b p q = 0) :
    ∃ z : V → V → ℝ,
      (∀ u v, z u v = z v u) ∧
      (∀ u v, x u v = 0 → z u v = 0) ∧
      (∀ u v, (port u).1 = (port v).1 → z u v = 0) ∧
      portWeight port z = b := by
  let z : V → V → ℝ := fun u v =>
    externalWeight port x u v * (b (port u) (port v) / portWeight port x (port u) (port v))
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [z]
    rw [hb_symm (port u) (port v), portWeight_symm port hx_symm (port u) (port v)]
    unfold externalWeight
    by_cases h : (port u).1 = (port v).1
    · simp [h]
    · simp [h, Ne.symm h, hx_symm u v]
  · intro u v hx0
    simp [z, externalWeight, hx0]
  · intro u v hblk
    simp [z, externalWeight, hblk]
  · funext p q
    by_cases hblk : p.1 = q.1
    · rw [portWeight_same_block port z hblk, hzero p q (portWeight_same_block port x hblk)]
    · have hsum :
          portWeight port z p q =
            portWeight port x p q * (b p q / portWeight port x p q) := by
        calc
          portWeight port z p q
              = ∑ u ∈ univ.filter (fun u => port u = p),
                  ∑ v ∈ univ.filter (fun v => port v = q),
                    x u v * (b p q / portWeight port x p q) := by
                rw [portWeight, if_neg hblk]
                refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
                simp [z, externalWeight, (mem_filter.mp hu).2, (mem_filter.mp hv).2, hblk]
          _ = (∑ u ∈ univ.filter (fun u => port u = p),
                ∑ v ∈ univ.filter (fun v => port v = q), x u v) *
                (b p q / portWeight port x p q) := by
                simp_rw [← sum_mul]
          _ = portWeight port x p q * (b p q / portWeight port x p q) := by
                congr 1
                rw [portWeight, if_neg hblk]
      rw [hsum]
      by_cases hw : portWeight port x p q = 0
      · rw [hw, zero_mul, hzero p q hw]
      · exact mul_div_cancel₀ (b p q) hw

#print axioms port_change

end

/-- A block union and its ports have equal cut weights. -/
theorem cutWeight_legPort {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderBot (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (S : Finset I) :
    FractionalCuts.cutWeight (portWeight (legPort (W := W)) x)
      (Finset.univ.filter fun p : I × Bool => p.1 ∈ S) =
    FractionalCuts.cutWeight x (armUnion W S) := by
  let f : (I × Bool) → (I × Bool) → ℝ := fun p q => if p.1 ∈ S ∧ q.1 ∉ S then 1 else 0
  have hlhs :
      FractionalCuts.cutWeight (portWeight (legPort (W := W)) x)
          (Finset.univ.filter fun p : I × Bool => p.1 ∈ S) =
        ∑ p : I × Bool, ∑ q : I × Bool, portWeight (legPort (W := W)) x p q * f p q := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcompl :
        (Finset.univ.filter fun q : I × Bool => q.1 ∈ S)ᶜ =
          Finset.univ.filter fun q : I × Bool => q.1 ∉ S := by
      ext q
      simp
    rw [hcompl, Finset.sum_filter]
    by_cases hp : p.1 ∈ S
    · rw [if_pos hp]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.1 ∉ S
      · simp [f, hp, hq]
      · simp [f, hp, hq]
    · rw [if_neg hp]
      symm
      exact Finset.sum_eq_zero fun q _ => by simp [f, hp]
  have hrhs :
      FractionalCuts.cutWeight x (armUnion W S) =
        ∑ u : Σ i, W i, ∑ v : Σ i, W i,
          externalWeight (legPort (W := W)) x u v * f (legPort u) (legPort v) := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    rw [armUnion_compl]
    unfold armUnion
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
    by_cases hu : u.1 ∈ S
    · rw [if_pos hu]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 ∈ Sᶜ
      · have hv' : v.1 ∉ S := Finset.mem_compl.mp hv
        have hne : u.1 ≠ v.1 := fun heq => hv' (heq ▸ hu)
        simp [f, externalWeight, legPort, hu, hv, hv', hne]
      · have hv' : v.1 ∈ S := by simpa using hv
        simp [f, legPort, hu, hv, hv']
    · rw [if_neg hu]
      symm
      exact Finset.sum_eq_zero fun v _ => by simp [f, legPort, hu]
  rw [hlhs, hrhs]
  exact sum_portWeight_mul (legPort (W := W)) x f

/-- Show that `portWeight legPort x` is equal to `portWeight legPort z` if `x` and `z` are equal between different blocks. -/
theorem portWeight_congr_external {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderBot (W i)]
    {x z : (Σ i, W i) → (Σ i, W i) → ℝ}
    (h : ∀ u v, u.1 ≠ v.1 → x u v = z u v) :
    portWeight (legPort (W := W)) x = portWeight legPort z := by
  funext p q
  by_cases hpq : p.1 = q.1
  · rw [portWeight_same_block _ _ hpq, portWeight_same_block _ _ hpq]
  · unfold portWeight
    rw [if_neg hpq, if_neg hpq]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hu1 : u.1 = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hu).2
    have hv1 : v.1 = q.1 := congrArg Prod.fst (Finset.mem_filter.mp hv).2
    exact h u v (by rw [hu1, hv1]; exact hpq)

#print axioms cutWeight_legPort
#print axioms portWeight_congr_external

open FractionalCuts

/-- Give the block total, the bottom row sum, and the zero-exterior row sums of `z`. -/
theorem port_totals
    {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderBot (W i)] [∀ i, OrderTop (W i)]
    {x z : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hz0 : ∀ u v, x u v = 0 → z u v = 0)
    (hzoff : ∀ u v, u.1 = v.1 → z u v = 0)
    (hr : ∀ p, (∑ q, portWeight (legPort (W := W)) z p q) = ∑ q, portWeight legPort x p q)
    (i : I) :
    (∑ u : W i, ∑ v : Σ k, W k, z ⟨i, u⟩ v) = 2 ∧
    (∑ v : Σ k, W k, z ⟨i, ⊥⟩ v) = exterior x (Sigma.mk i) ⊥ ∧
    (∀ u : W i, exterior x (Sigma.mk i) u = 0 → (∑ v : Σ k, W k, z ⟨i, u⟩ v) = 0) := by
  have hz_row (u : W i) :
      (∑ v : Σ k, W k, z ⟨i, u⟩ v) = externalMass legPort z ⟨i, u⟩ := by
    unfold externalMass externalWeight
    refine sum_congr rfl fun v _ => ?_
    dsimp only [legPort]
    split_ifs with h
    · exact hzoff ⟨i, u⟩ v h
    · rfl
  have hfilt_false :
      univ.filter (fun u : Σ k, W k => legPort u = (i, false)) = {⟨i, ⊥⟩} := by
    ext ⟨j, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, legPort, Prod.mk.injEq,
      decide_eq_false_iff_not, not_not, Sigma.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, HEq.rfl⟩
    · rintro ⟨rfl, hw⟩
      exact ⟨rfl, eq_of_heq hw⟩
  have hfilt_true :
      univ.filter (fun u : Σ k, W k => legPort u = (i, true)) =
        (univ.erase (⊥ : W i)).image (Sigma.mk i) := by
    ext ⟨j, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, legPort, Prod.mk.injEq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hw⟩
      exact ⟨w, ⟨hw, trivial⟩, rfl⟩
    · rintro ⟨t, ⟨htne, _⟩, hEq⟩
      cases hEq
      exact ⟨rfl, htne⟩
  have hbot_eq :
      (∑ v : Σ k, W k, z ⟨i, ⊥⟩ v) = exterior x (Sigma.mk i) ⊥ := by
    have h := hr (i, false)
    rw [portWeight_sum_right, portWeight_sum_right, hfilt_false,
      sum_singleton, sum_singleton, externalMass_legPort_eq_exterior x] at h
    rw [hz_row ⊥, h]
  have hrest_eq :
      (∑ u ∈ univ.erase (⊥ : W i), ∑ v : Σ k, W k, z ⟨i, u⟩ v) =
        ∑ u ∈ univ.erase (⊥ : W i), exterior x (Sigma.mk i) u := by
    have h := hr (i, true)
    rw [portWeight_sum_right, portWeight_sum_right, hfilt_true,
      sum_image (fun _ _ _ _ hEq => by cases hEq; rfl),
      sum_image (fun _ _ _ _ hEq => by cases hEq; rfl)] at h
    calc
      (∑ u ∈ univ.erase (⊥ : W i), ∑ v : Σ k, W k, z ⟨i, u⟩ v)
          = ∑ u ∈ univ.erase (⊥ : W i), externalMass legPort z ⟨i, u⟩ :=
        sum_congr rfl fun u _ => hz_row u
      _ = ∑ u ∈ univ.erase (⊥ : W i), externalMass legPort x ⟨i, u⟩ := h
      _ = ∑ u ∈ univ.erase (⊥ : W i), exterior x (Sigma.mk i) u :=
        sum_congr rfl fun u _ => externalMass_legPort_eq_exterior x i u
  have hsuf_bot : (univ.filter fun t : W i => (⊥ : W i) ≤ t) = univ := by
    ext t
    simp [bot_le]
  have hcut_two : (∑ u : W i, exterior x (Sigma.mk i) u) = 2 := by
    have hbot_cut := ht i ⊥
    rw [hsuf_bot] at hbot_cut
    unfold cutWeight crossWeight at hbot_cut
    rw [sum_image (fun _ _ _ _ hEq => by cases hEq; rfl)] at hbot_cut
    exact hbot_cut
  have htotal : (∑ u : W i, ∑ v : Σ k, W k, z ⟨i, u⟩ v) = 2 := by
    rw [← add_sum_erase univ (fun u : W i => ∑ v : Σ k, W k, z ⟨i, u⟩ v) (mem_univ ⊥),
      hbot_eq, hrest_eq,
      add_sum_erase univ (fun u : W i => exterior x (Sigma.mk i) u) (mem_univ ⊥),
      hcut_two]
  have hzero : ∀ u : W i, exterior x (Sigma.mk i) u = 0 →
      (∑ v : Σ k, W k, z ⟨i, u⟩ v) = 0 := by
    intro u hu
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : i = v.1
    · exact hzoff ⟨i, u⟩ v hv
    · have hv_mem : v ∈ (univ.image (Sigma.mk i : W i → Σ k, W k))ᶜ := by
        simp only [mem_compl, mem_image, mem_univ, true_and, not_exists]
        intro t htEq
        exact hv (congrArg Sigma.fst htEq)
      have hx0 : x ⟨i, u⟩ v = 0 := by
        unfold exterior at hu
        exact (sum_eq_zero_iff_of_nonneg fun q _ => hx.nonneg ⟨i, u⟩ q).mp hu v hv_mem
      exact hz0 ⟨i, u⟩ v hx0
  exact ⟨htotal, hbot_eq, hzero⟩

#print axioms port_totals

end TightChain
