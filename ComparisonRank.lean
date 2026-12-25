import SignedRank
import RecolorMean
import PairCharges

/-!
# A necessary bound on the number of independent comparisons

Include the specified comparison and all charged local pairs.
Count a positive coefficient twice and a negative coefficient once.
The weighted count plus the number of paid edges must exceed
three times the rank of the tests on changes that avoid the root.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]
    {g : E → V × V} {r : Fin 4 → E} {s : Fin 4} {u : V}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    {q : I → ℝ} {x : I → E → Bool} {F : I → Finset E} {K : Submodule 𝔽 (E → 𝔽)}
    {P : Finset E} {a b : J → E} {t : J → ℝ}

variable [Fintype V]

/-- The space K can be a complement of the changes that preserve
each test. Coefficients of zero impose no restriction. -/
theorem BalancedTest.comparison_count (h : BalancedTest g u r s w c ρ q x F)
    (hg : Quartic g) (o : Rest u) (hP : ∀ e, e ∈ P ↔ 0 < w e)
    (hc : ∀ y, Parity g y → c y = ∑ j, t j * (2 - 3 * diff (y (a j)) (y (b j))))
    (he : ∀ j, t j ≠ 0 → sep q x (a j) (b j) = 2/3)
    (hk : ∀ z ∈ K, Parity g (fun e => decide (z e = 1)) ∧ ∀ j, z (r j) = 0)
    (hi : ∀ z ∈ K, (∀ j, t j ≠ 0 → z (a j) = z (b j)) → z = 0) :
    3 * finrank 𝔽 K < P.card + ∑ j, if t j = 0 then 0 else if 0 < t j then 2 else 1 := by
  let T := univ.filter fun j => t j ≠ 0
  have ht (j : T) : t j.val ≠ 0 := (mem_filter.mp j.property).2
  letI : Nonempty (Rest u) := ⟨o⟩
  let G := interior (rootGraph u g) o
  have ha (U) : Connected G U ↔ Away g u U := ⟨fun h => rootGraph_away.mp (away_of_interior h),
    fun h => (rootGraph_away.mpr h).interior o⟩
  have hc' (y) (hy : Parity g y) :
      c y = ∑ j : T, t j.val * (2 - 3 * diff (y (a j.val)) (y (b j.val))) := by
    rw [hc y hy,sum_coe_sort T (fun j => t j * (2 - 3 * diff (y (a j)) (y (b j))))]
    exact (sum_subset (subset_univ T) fun j _ hj => by
      have hz : t j = 0 := by simpa [T] using hj
      rw [hz,zero_mul]).symm
  let L (e : E) : Module.Dual 𝔽 (E → 𝔽) := LinearMap.proj e
  let R : K →ₗ[𝔽] (T → 𝔽) :=
    LinearMap.pi fun j : T => ((L (a j.val) - L (b j.val)).comp K.subtype)
  have hR (z : K) (j : T) : R z j = 0 ↔ z.val (a j.val) = z.val (b j.val) := sub_eq_zero
  have hinj : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro z hz
    refine Subtype.ext (hi z.val z.property ?_)
    intro j hj
    exact (hR z ⟨j,by simp [T,hj]⟩).mp (congrFun hz _)
  obtain ⟨_,hb,hr⟩ := h.signed_rank (interior_connected (root_quartic u hg) o) ha hP hc' ht
    (fun j => he _ (ht j)) hk R hR
  rw [LinearMap.finrank_range_of_inj hinj] at hb
  have hh := interior_rank_half (root_quartic u hg) o P
  have hpos : 0 < (P.card : ℝ) := by
    obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero (h.prices.2.trans_ne one_ne_zero)
    exact_mod_cast card_pos.mpr (show P.Nonempty from
      ⟨e,(hP e).mpr (lt_of_le_of_ne (h.prices.1 e) he.symm)⟩)
  have hcT : (∑ j : T, if 0 < t j.val then (2 : ℝ) else 1) =
      ∑ j, if t j = 0 then 0 else if 0 < t j then 2 else 1 := by
    rw [sum_coe_sort T (fun j => if 0 < t j then (2 : ℝ) else 1)]
    simp [T,sum_filter,ite_not]
  rw [hcT] at hr
  have hfinal : 3 * (finrank 𝔽 K : ℝ) < P.card +
      ∑ j, if t j = 0 then (0 : ℝ) else if 0 < t j then 2 else 1 := by
    linarith only [hb,hr,hh,mul_lt_mul_of_pos_right h.high hpos]
  exact_mod_cast hfinal

variable {C : V → (E → Bool) → ℝ} {e f : E} {γ : ℝ}

/-- Apply the count to the actual state prices and the comparison.
Each mark and the second pair after a contraction use the same rule. -/
theorem BalancedTest.charged_pairs
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y e) (y f)))
      ρ q x F)
    (hg : Quartic g) (o : Rest u) (hP : ∀ i, i ∈ P ↔ 0 < w i) (A : PairCharges g u C)
    (hγ : 0 ≤ γ) (hf : γ ≠ 0 → sep q x e f = 2/3)
    (he : ∀ v j, A.a v j ≠ 0 → sep q x (A.d v 0) (A.d v j.succ) = 2/3)
    (hk : ∀ z ∈ K, Parity g (fun i => decide (z i = 1)) ∧ ∀ j, z (r j) = 0)
    (hi : ∀ z ∈ K, (γ ≠ 0 → z e = z f) →
      (∀ v j, A.a v j ≠ 0 → z (A.d v 0) = z (A.d v j.succ)) → z = 0) :
    3 * finrank 𝔽 K < P.card + ((if γ = 0 then 0 else 2) +
      ∑ v, ∑ j, if A.a v j = 0 then 0 else if 0 < A.a v j then 2 else 1) := by
  let a : Option (V × Fin 3) → E := fun i => i.elim e (fun j => A.d j.1 0)
  let b : Option (V × Fin 3) → E := fun i => i.elim f (fun j => A.d j.1 j.2.succ)
  let t : Option (V × Fin 3) → ℝ := fun i => i.elim γ (fun j => A.a j.1 j.2)
  have hh := h.comparison_count hg o hP (a := a) (b := b) (t := t) (by
    intro y hy
    simp [Fintype.sum_option,Fintype.sum_prod_type,a,b,t,A.read _ _ hy,add_comm]) (by
    rintro (_|⟨v,j⟩)
    · exact hf
    exact he v j) hk (fun z hz ht => hi z hz (ht none) (fun v j => ht (some (v,j))))
  have ht : (if γ = 0 then 0 else if 0 < γ then (2 : ℕ) else 1) =
      if γ = 0 then 0 else 2 := by
    by_cases hγ' : γ = 0
    · simp [hγ']
    simp [hγ',lt_of_le_of_ne hγ (Ne.symm hγ')]
  simpa only [Fintype.sum_option,Fintype.sum_prod_type,t,Option.elim_none,Option.elim_some,ht]
    using hh

#print axioms BalancedTest.charged_pairs
end
end RailBridge.Paired
