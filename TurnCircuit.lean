import TurnFlows
import ParityBudget

/-!
# Select an even change by cut equations

The equations for all turns have to hold for one change of colors.
Each obstruction uses one cut in the graph of permitted changes
and one binary label for each turn.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E W I : Type} [DecidableEq E]

/-- A linear test on an even subset of U can have a prescribed
value exactly when each combination that is a cut has value zero. -/
theorem even_subset_iff {L : Type} [AddCommGroup L] [Module 𝔽 L]
    (J : E → V × V) (U : Finset E) (A : L →ₗ[𝔽] (E → 𝔽)) (b : Module.Dual 𝔽 L) :
    (∃ Y ⊆ U, EvenState J Y ∧ ∀ p, (∑ i ∈ Y, A p i) = b p) ↔
    ∀ p z, (∀ i ∈ U, A p i = Binary.diff J z i) → b p = 0 := by
  classical
  constructor
  · rintro ⟨Y,hY,he,ha⟩ p z hz
    rw [← ha p,sum_congr rfl (fun i hi => hz i (hY hi))]
    simpa only [Binary.diff,CharTwo.sub_eq_add] using he z
  intro h
  let d (i : U) : Module.Dual 𝔽 (L × (V → 𝔽)) :=
    { toFun := fun t => A t.1 i - Binary.diff J t.2 i
      map_add' := fun x y => by simp [Binary.diff]; ring
      map_smul' := fun c x => by simp [Binary.diff]; ring }
  obtain ⟨q,hq⟩ := Trail.exists_coeff d (b.comp (LinearMap.fst ..))
    (fun t ht => h t.1 t.2 fun i hi => sub_eq_zero.mp (ht ⟨i,hi⟩))
  let r (i : E) := if hi : i ∈ U then q ⟨i,hi⟩ else 0
  let Y := U.filter fun i => r i = 1
  have hy (p z) : (∑ i ∈ Y, (A p i - Binary.diff J z i)) = b p := by
    refine Eq.trans ?_ (hq (p,z)).symm
    change _ = ∑ i : U, q i * (A p i - Binary.diff J z i)
    unfold Y
    rw [sum_filter,← sum_coe_sort U (fun i =>
      if r i = 1 then A p i - Binary.diff J z i else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [show r i = q i by simp [r,i.property]]
    generalize q i = a
    fin_cases a <;> simp
  refine ⟨Y,filter_subset _ _,fun z => ?_,fun p => ?_⟩
  · simpa [Binary.diff,CharTwo.sub_eq_add] using hy 0 z
  simpa [Binary.diff] using hy p 0

variable [Fintype I]

/-- One equation specifies f. The other equations can use different
spaces of labels at different turns. A cut test combines them all.
The right sides R can also prescribe a change of the boundaries. -/
theorem turn_circuit_iff (J : E → V × V) (G : E → W × W) (U : Finset E) (f : E)
    (D : I → E → 𝔽) (K : I → Submodule 𝔽 (W → 𝔽)) (R : I → Module.Dual 𝔽 (W → 𝔽)) :
    (∃ Y ⊆ U, EvenState J Y ∧ f ∈ Y ∧
      ∀ v p, p ∈ K v → (∑ i ∈ Y, D v i * Binary.diff G p i) = R v p) ↔
    ∀ (z : V → 𝔽) (p : I → W → 𝔽), (∀ v, p v ∈ K v) → ∀ a : 𝔽,
      (∀ i ∈ U, (if i = f then a else 0) + (∑ v, D v i * Binary.diff G (p v) i) =
        Binary.diff J z i) → a + (∑ v, R v (p v)) = 0 := by
  classical
  let A : (𝔽 × ((v : I) → K v)) →ₗ[𝔽] (E → 𝔽) :=
    { toFun := fun q i => (if i = f then q.1 else 0) +
        ∑ v, D v i * Binary.diff G (q.2 v).val i
      map_add' := by
        intro x y
        ext i
        simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,Submodule.coe_add,Binary.diff,
          add_sub_add_comm,mul_add,sum_add_distrib]
        split <;> ring
      map_smul' := by
        intro c x
        ext i
        simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          RingHom.id_apply,smul_eq_mul,Binary.diff,← mul_sub,mul_add,mul_ite,mul_zero,mul_sum]
        congr 1
        exact sum_congr rfl fun v _ => mul_left_comm .. }
  let b : Module.Dual 𝔽 (𝔽 × ((v : I) → K v)) :=
    { toFun := fun q => q.1 + ∑ v, R v (q.2 v).val
      map_add' := by
        intro x y
        simp [sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        simp [mul_add,mul_sum] }
  refine Iff.trans ?_ ((even_subset_iff J U A b).trans
    ⟨fun h z p hp a => h (a,fun v => ⟨p v,hp v⟩) z,
      fun h q z => h z (fun v => (q.2 v).val) (fun v => (q.2 v).property) q.1⟩)
  constructor
  · rintro ⟨Y,hY,he,hf,hq⟩
    refine ⟨Y,hY,he,fun q => ?_⟩
    change (∑ i ∈ Y, ((if i = f then q.1 else 0) +
      ∑ v, D v i * Binary.diff G (q.2 v).val i)) = q.1 + ∑ v, R v (q.2 v).val
    rw [sum_add_distrib,sum_comm (s := Y) (t := (univ : Finset I))]
    congr 1
    · simp [hf]
    exact sum_congr rfl fun v _ => hq _ _ (q.2 v).property
  rintro ⟨Y,hY,he,hq⟩
  refine ⟨Y,hY,he,?_,fun v p hp => ?_⟩
  · apply Classical.byContradiction
    intro hn
    have := hq (1,0)
    simp [A,b,Binary.diff,hn] at this
  let q : (i : I) → K i := Pi.single v ⟨p,hp⟩
  have hz (j) (hj : j ≠ v) : q j = 0 := Pi.single_eq_of_ne hj _
  have hv : (q v).val = p := by simp [q]
  have hh (i) : (∑ j, D j i * Binary.diff G (q j).val i) = D v i * Binary.diff G p i := by
    rw [sum_eq_single_of_mem v (mem_univ _),hv]
    exact fun j _ hj => by simp [hz j hj,Binary.diff]
  have hr : (∑ j, R j (q j).val) = R v p := by
    rw [sum_eq_single_of_mem v (mem_univ _),hv]
    exact fun j _ hj => by simp [hz j hj]
  simpa [A,b,hh,hr] using hq (0,q)

#print axioms turn_circuit_iff
end
end RailBridge.Paired
