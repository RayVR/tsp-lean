import CostlySeparation
import RootPartners

/-!
# A parity obstruction common to the costly rows

Use a family of even changes with zero root bits and one proposed
repair. Consider initial colors for which all these changes meet the
price limit of a costly row. The parity test for the comparison must
vanish on the binary span of the initial colors from all such rows.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {e f : E}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {γ δ d : ℝ}
    {q : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

/-- The same set of rows works for each price limit on a change.
The test also vanishes on sums of candidate colorings. Such sums
can have different root states and need not meet a price limit. -/
theorem TestFloor.comparison_parity
    (h : TestFloor g u r s w (fun y => c y + γ * (2 - 3 * diff (y e) (y f))) δ)
    (o : Rest u) (hr : ∀ j, r j ∈ star g u) (b : AffordableTest g u r s q x H)
    (hγ : 0 < γ) (hd : 0 < d) (hc : (∑ i, q i * c (x i)) + d ≤ δ) :
    ∃ M : Finset I, γ ≤ (3 * γ - d) * (∑ i ∈ M, q i) ∧ 1/3 < ∑ i ∈ M, q i ∧
      (∀ i ∈ M, x i e = x i f) ∧
      ∀ (F : Finset E) (K : Submodule 𝔽 (E → 𝔽)), K ≤ rootCycles (rootGraph u g) →
        0 < finrank 𝔽 K →
      let G := interior (rootGraph u g) o
      finrank 𝔽 K + 1 = (clusters G F univ).parts.card →
      let Y := {z : E → 𝔽 | ∃ i ∈ M, ∃ y : E → Bool,
        z = (fun j => ((y j).toNat : 𝔽)) ∧ Parity g y ∧
        (cutState (y ∘ r) = cutState (x i ∘ r) ∨
          s ≠ 0 ∧ cutState (x i ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ s) ∧
        ∀ a ∈ K, 6 * (∑ j ∈ F, w j) + c (fun j => y j ^^ decide (a j = 1)) ≤
          6 * (∑ j ∈ H i, w j) + c (x i) + d}
      ∀ z ∈ K ⊔ Submodule.span 𝔽 Y,
        (∑ a : K, if ∀ p : Rest u → 𝔽, p o = 0 → (∀ j ∈ F, Binary.diff G p j = 0) →
            (∀ v ∈ K, (∑ j, v j * (z+a.val) j * Binary.diff G p j) = 0) → p = 0
          then a.val e - a.val f else 0) = 0 := by
  obtain ⟨M,hm,hq,hM⟩ := h.costly_separation b hγ hd hc
  refine ⟨M,hm,hq,fun i hi => (hM i hi).1,?_⟩
  intro F K hk hk' G hl Y
  have hf (a) (ha : a ∈ K) : Binary.Flow G a :=
    (interior_flow o a (hk ha).2).mpr (hk ha).1
  obtain ⟨Z,_,hz,_,he,ht⟩ := repair_parity hf o hk' hl
  let l : Dual 𝔽 (E → 𝔽) := LinearMap.proj e
  let m : Dual 𝔽 (E → 𝔽) := LinearMap.proj f
  let A := l - m
  have hy : Y ⊆ LinearMap.ker (A.comp Z) := by
    rintro _ ⟨i,hi,y,rfl,hp,hs,hc'⟩
    apply LinearMap.mem_ker.mpr
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,ha,hm,hu⟩ := (ht _ A).1 hn (if y e = y f then 1 else 0)
    let t j := y j ^^ decide (a j = 1)
    have hu' (k) : Away g u (color t k ∪ F) := by
      unfold t
      rw [xor_binary_change]
      exact rootGraph_away.mp (away_of_interior (hu k))
    have hr' : t ∘ r = y ∘ r := by
      funext j
      have hz := (hk ha).2 (r j) (by rw [live_root_star]; exact hr j)
      simp [t,hz]
    have hd' : t e ≠ t f := by
      exact (show ∀ s t : Bool, ∀ v w : 𝔽, v - w = (if s = t then 1 else 0) →
        (s ^^ decide (v = 1)) ≠ (t ^^ decide (w = 1)) by decide) _ _ _ _ hm
    exact not_lt_of_ge (hc' a ha) ((hM i hi).2 t F
      (hp.xor (Binary.flow_parity (original_flow ⟨a,hk ha⟩))) hu' (by rw [hr']; exact hs) hd')
  have hall : K ⊔ Submodule.span 𝔽 Y ≤ LinearMap.ker (A.comp Z) :=
    sup_le (fun a ha => LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,hz a ha,map_zero]))
      (Submodule.span_le.mpr hy)
  intro z hZ
  have hh := LinearMap.mem_ker.mp (hall hZ)
  rw [LinearMap.comp_apply,he,map_sum] at hh
  simpa only [apply_ite A,map_zero,A,l,m,LinearMap.sub_apply,LinearMap.proj_apply] using hh

#print axioms TestFloor.comparison_parity
end
end RailBridge.Paired
