import TurnCircuit

/-!
# The exact repair budget for a family of color changes

A second graph specifies the permitted changes. They must be even
in that graph, use only permitted edges and contain a specified edge.
The cut equations test for a change with a repair of price at most B.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E : Type} [Fintype E] [DecidableEq E]
    {G : E → W × W} {w : E → ℝ}

/-- The boundary on a flow changes by its intersection with Y. -/
theorem flow_change (G : E → W × W) (x : E → Bool) (Y : Finset E)
    (D : E → 𝔽) (p : W → 𝔽) :
    (∑ i, (if x i ^^ decide (i ∈ Y) then D i else 0) * Binary.diff G p i) =
      (∑ i, (if x i then D i else 0) * Binary.diff G p i) +
        ∑ i ∈ Y, D i * Binary.diff G p i := by
  conv_rhs =>
    rhs
    rw [← univ_inter Y,← filter_mem_eq_inter,sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Y <;> cases hx : x i <;> simp [hi,CharTwo.add_self_eq_zero]

variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- For each order the criterion is exact. Each label is zero at
earlier vertices and constant on the free edges for its own price.
Use the zero label for the first vertex. -/
theorem change_budget_iff (hall : Connected G univ) (hw : ∀ i, 0 ≤ w i)
    {k : W → ℕ} (hk : Function.Injective k) (J : E → V × V) (U : Finset E) (f : E)
    (x : E → Bool) (B : ℝ) :
    (∃ Y ⊆ U, EvenState J Y ∧ f ∈ Y ∧
      ∃ H, (∀ b, Connected G (color (fun i => x i ^^ decide (i ∈ Y)) b ∪ H)) ∧
        (∑ i ∈ H, w i) ≤ B) ↔
    ∃ (a : W → ℝ) (D : W → E → 𝔽), (∀ v, 0 ≤ a v) ∧ (∑ v, a v) ≤ B ∧
      (∀ v, Binary.Flow G (D v)) ∧
      ∀ (z : V → 𝔽) (p : W → W → 𝔽),
        (∀ v, (¬ (∃ u, k u < k v) → p v = 0) ∧ (∀ u, k u < k v → p v u = 0) ∧
          ∀ i, w i ≤ a v → Binary.diff G (p v) i = 0) → ∀ b : 𝔽,
        (∀ i ∈ U, (if i = f then b else 0) + (∑ v, D v i * Binary.diff G (p v) i) =
          Binary.diff J z i) →
        b + (∑ v, (p v v - ∑ i, (if x i then D v i else 0) * Binary.diff G (p v) i)) = 0 := by
  let K (a : W → ℝ) (v : W) : Submodule 𝔽 (W → 𝔽) :=
    { carrier := {p | (¬ (∃ u, k u < k v) → p = 0) ∧ (∀ u, k u < k v → p u = 0) ∧
          ∀ i, w i ≤ a v → Binary.diff G p i = 0}
      zero_mem' := by simp [Binary.diff]
      add_mem' := by
        rintro p q ⟨hp,hp',hp''⟩ ⟨hq,hq',hq''⟩
        refine ⟨fun h => by simp [hp h,hq h],fun u hu => by simp [hp' u hu,hq' u hu],
          fun i hi => ?_⟩
        exact sub_eq_zero.mpr (congrArg₂ (· + ·) (sub_eq_zero.mp (hp'' i hi))
          (sub_eq_zero.mp (hq'' i hi)))
      smul_mem' := by
        rintro b p ⟨hp,hp',hp''⟩
        refine ⟨fun h => by simp [hp h],fun u hu => by simp [hp' u hu],fun i hi => ?_⟩
        exact sub_eq_zero.mpr (congrArg (b * ·) (sub_eq_zero.mp (hp'' i hi))) }
  let L (u : W) := (LinearMap.proj u : Module.Dual 𝔽 (W → 𝔽))
  let R (D : W → E → 𝔽) (v : W) : Module.Dual 𝔽 (W → 𝔽) :=
    L v - ∑ i, (if x i then D v i else 0) • (L (G i).1 - L (G i).2)
  have hR (D v p) : R D v p = p v - ∑ i, (if x i then D v i else 0) * Binary.diff G p i := by
    simp only [R,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have he (Y a D) :
      (∀ v p, p ∈ K a v → (∑ i ∈ Y, D v i * Binary.diff G p i) = R D v p) ↔
      (∀ v, (∃ u, k u < k v) → ∀ p, (∀ u, k u < k v → p u = 0) →
        (∀ i, w i ≤ a v → Binary.diff G p i = 0) →
        (∑ i, (if x i ^^ decide (i ∈ Y) then D v i else 0) * Binary.diff G p i) = p v) := by
    constructor
    · intro h v hv p hp ht
      have hh := h v p ⟨fun hn => (hn hv).elim,hp,ht⟩
      rw [hR] at hh
      rw [flow_change,hh,add_sub_cancel]
    intro h v p hp
    by_cases hv : ∃ u, k u < k v
    · rw [hR,eq_sub_iff_add_eq',← flow_change]
      exact h v hv p hp.2.1 hp.2.2
    simp [hp.1 hv,Binary.diff]
  constructor
  · rintro ⟨Y,hY,hy,hf,h⟩
    obtain ⟨a,D,h₀,hb,hD,hd⟩ := (repair_flow_bound hall hw hk _ _).mp h
    refine ⟨a,D,h₀,hb,hD,fun z p hp b hb' => ?_⟩
    have hh := (turn_circuit_iff J G U f D (K a) (R D)).mp
      ⟨Y,hY,hy,hf,(he Y a D).mpr hd⟩ z p hp b hb'
    simpa only [hR] using hh
  rintro ⟨a,D,h₀,hb,hD,hd⟩
  obtain ⟨Y,hY,hy,hf,hh⟩ := (turn_circuit_iff J G U f D (K a) (R D)).mpr (by
    intro z p hp b hb'
    simpa only [hR] using hd z p hp b hb')
  exact ⟨Y,hY,hy,hf,(repair_flow_bound hall hw hk _ _).mpr
    ⟨a,D,h₀,hb,hD,(he Y a D).mp hh⟩⟩

#print axioms change_budget_iff
end
end RailBridge.Paired
