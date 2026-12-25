import TurnPrice
import SixPorts.Linear

/-!
# Linear equations for the price of a turn

Choose a binary flow for each turn. On this flow the new colors
must give odd degree at the turn and even degree after it.
Free edges can carry the correction. The same equations apply to
all colors under consideration.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {x : E → Bool} {v : V} {A : Finset V}

local notation "𝔽" => ZMod 2

/-- Select the earlier turns in A. The edge sets of the two colors
give one binary flow by addition. Conversely, each flow that meets
the label equations gives the required common boundary. -/
theorem turn_flow_iff (G : E → V × V) (x : E → Bool) (P : Finset E) (hv : v ∉ A) :
    (∃ z : V → 𝔽, z v ≠ 0 ∧ (∀ u, z u ≠ 0 → u ∈ A ∨ u = v) ∧
      ∀ b, ∃ d : E → 𝔽, (∀ e ∈ P, x e ≠ b → d e = 0) ∧
        ∀ f, (∑ e, d e * Binary.diff G f e) = ∑ u, z u * f u) ↔
    ∃ D : E → 𝔽, Binary.Flow G D ∧ ∀ f, (∀ u ∈ A, f u = 0) →
      (∀ e ∉ P, Binary.diff G f e = 0) →
      (∑ e, (if x e then D e else 0) * Binary.diff G f e) = f v := by
  constructor
  · rintro ⟨z,hz,ha,hd⟩
    obtain ⟨d,hd₀,h₀⟩ := hd false
    obtain ⟨c,hc,h₁⟩ := hd true
    refine ⟨d + c,fun f => ?_,fun f hf hp => ?_⟩
    · simp only [Pi.add_apply,add_mul,sum_add_distrib,h₀,h₁,CharTwo.add_self_eq_zero]
    trans ∑ e, c e * Binary.diff G f e
    · refine sum_congr rfl fun e _ => ?_
      by_cases h : e ∈ P
      · cases he : x e
        · rw [hc e h (by simp [he])]
          rfl
        rw [Pi.add_apply,hd₀ e h (by simp [he]),zero_add]
        rfl
      simp [hp e h]
    rw [h₁,sum_eq_single_of_mem v (mem_univ v)]
    · rw [show z v = 1 from (show ∀ a : 𝔽, a ≠ 0 → a = 1 by decide) _ hz,one_mul]
    intro u _ hne
    by_cases h : z u = 0
    · rw [h,zero_mul]
    rw [hf u ((ha u h).resolve_right hne),mul_zero]
  rintro ⟨D,hD,hh⟩
  obtain ⟨U,_,hm,_⟩ := component_spaces G
  let K := U Pᶜ
  have hK (f) : f ∈ K ↔ ∀ e ∉ P, Binary.diff G f e = 0 := by simp [K,hm]
  let L (u : V) := (LinearMap.proj u : (V → 𝔽) →ₗ[𝔽] 𝔽).comp K.subtype
  let φ : Module.Dual 𝔽 K :=
    (∑ e, (if x e then D e else 0) • (L (G e).1 - L (G e).2)) - L v
  have hφ (f : K) : φ f = (∑ e, (if x e then D e else 0) * Binary.diff G f.val e) -
      f.val v := by
    simp only [φ,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  obtain ⟨a,ha⟩ := Trail.exists_coeff (fun u : A => L u) φ (by
    intro f hf
    rw [hφ,sub_eq_zero]
    exact hh f.val (fun u hu => hf ⟨u,hu⟩) ((hK _).mp f.property))
  let z : V → 𝔽 := Pi.single v 1 + ∑ u : A, Pi.single u.val (a u)
  have hz (u) (hu : u ∉ A) : z u = if u = v then 1 else 0 := by
    have hne (i : A) : u ≠ i.val := fun h => hu (h ▸ i.property)
    simp [z,Finset.sum_apply,Pi.single_apply,hne]
  refine ⟨z,by simp [hz v hv],fun u hu => or_iff_not_imp_left.mpr fun h => ?_,
    (joint_boundary_iff (G := G) (x := x) (P := P) z).mp ?_⟩
  · exact Classical.byContradiction fun hn => hu ((hz u h).trans (if_neg hn))
  intro b f hf
  have hfK := (hK f).mpr fun e he => sub_eq_zero.mpr (hf e (.inl he))
  have he := ha ⟨f,hfK⟩
  rw [hφ] at he
  have heq : (∑ u, z u * f u) = ∑ e, (if x e then D e else 0) * Binary.diff G f e := by
    simp only [z,Pi.add_apply,add_mul,sum_add_distrib,Finset.sum_apply,sum_mul]
    rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset A))]
    simpa [Pi.single_apply,ite_mul,L] using (sub_eq_iff_eq_add'.mp he).symm
  rw [heq]
  cases b
  · refine Eq.trans (b := ∑ e, D e * Binary.diff G f e) (sum_congr rfl ?_) (hD f)
    intro e _
    cases hx : x e
    · simp [Binary.diff,hf e (.inr hx)]
    rfl
  apply sum_eq_zero
  intro e _
  cases hx : x e
  · exact zero_mul _
  simp [Binary.diff,hf e (.inr hx)]

#print axioms turn_flow_iff

variable [Nonempty V] {w : E → ℝ}


/-- For a fixed budget, select a price and a flow at each vertex.
After these choices the constraints on the colors are linear. -/
theorem repair_flow_bound (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    {k : V → ℕ} (hk : Function.Injective k) (x : E → Bool) (B : ℝ) :
    (∃ H, (∀ b, Connected G (color x b ∪ H)) ∧ (∑ e ∈ H, w e) ≤ B) ↔
    ∃ (a : V → ℝ) (D : V → E → 𝔽), (∀ v, 0 ≤ a v) ∧ (∑ v, a v) ≤ B ∧
      (∀ v, Binary.Flow G (D v)) ∧
      ∀ v, (∃ u, k u < k v) → ∀ f, (∀ u, k u < k v → f u = 0) →
        (∀ e, w e ≤ a v → Binary.diff G f e = 0) →
        (∑ e, (if x e then D v e else 0) * Binary.diff G f e) = f v := by
  obtain ⟨a,H,h₀,ha,hH,hwH,hmin⟩ := ordered_repair_price hall hw hk x
  have he (v l) (hl : 0 ≤ l) : a v ≤ l ↔ (∃ u, k u < k v) →
      ∃ D : E → 𝔽, Binary.Flow G D ∧ ∀ f, (∀ u, k u < k v → f u = 0) →
        (∀ e, w e ≤ l → Binary.diff G f e = 0) →
        (∑ e, (if x e then D e else 0) * Binary.diff G f e) = f v := by
    rw [ha v l hl]
    apply forall_congr'
    intro _
    simpa only [mem_filter,mem_univ,true_and,le_iff_lt_or_eq (a := k _) (b := k v),
      hk.eq_iff,not_lt] using turn_flow_iff G x (univ.filter fun e => l < w e)
        (v := v) (A := univ.filter fun u => k u < k v) (by simp)
  constructor
  · rintro ⟨F,hF,hb⟩
    have hd (v) : ∃ D : E → 𝔽, Binary.Flow G D ∧ ((∃ u, k u < k v) →
        ∀ f, (∀ u, k u < k v → f u = 0) →
          (∀ e, w e ≤ a v → Binary.diff G f e = 0) →
          (∑ e, (if x e then D e else 0) * Binary.diff G f e) = f v) := by
      by_cases h : ∃ u, k u < k v
      · obtain ⟨d,hf,hq⟩ := (he v _ (h₀ v)).mp le_rfl h
        exact ⟨d,hf,fun _ => hq⟩
      exact ⟨0,fun _ => by simp,fun hh => (h hh).elim⟩
    choose D hD hq using hd
    exact ⟨a,D,h₀,(hmin F hF).trans hb,hD,hq⟩
  rintro ⟨b,D,hb,hB,hD,hq⟩
  refine ⟨H,hH,hwH.trans_le ((sum_le_sum fun v _ => ?_).trans hB)⟩
  exact (he v _ (hb v)).mpr fun hv => ⟨D v,hD v,hq v hv⟩

#print axioms repair_flow_bound
end
end RailBridge.Paired
