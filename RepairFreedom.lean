import OddPrescriptions
import TurnFlows
import EulerBasis

/-!
# Free choices of colors with the same repair

Fix a repair H and a coloring that it connects. A flow at each
vertex reads the value of each label constant on H, relative to
an origin. Vary the coloring in an affine space. The values give
a family of linear maps on the label space.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {x : E → Bool} {H : Finset E}

/-- Each color together with H connects v to o. The sum of two
such connections reads the label of v minus the label of o. -/
theorem repair_flow_rows (hx : ∀ b, Connected G (color x b ∪ H)) (o : V) :
    ∃ D : V → E → 𝔽, (∀ v, Binary.Flow G (D v)) ∧ ∀ v (p : V → 𝔽), p o = 0 →
      (∀ i ∈ H, Binary.diff G p i = 0) →
      (∑ i, (if x i then D v i else 0) * Binary.diff G p i) = p v := by
  suffices hs : ∀ v, ∃ D : E → 𝔽, Binary.Flow G D ∧ ∀ p : V → 𝔽, p o = 0 →
      (∀ i ∈ H, Binary.diff G p i = 0) →
      (∑ i, (if x i then D i else 0) * Binary.diff G p i) = p v by
    choose D hD he using hs
    exact ⟨D,hD,he⟩
  intro v
  by_cases hvo : v = o
  · exact ⟨0,fun _ => by simp,fun p hp _ => by simp [hvo,hp]⟩
  have hh := turn_flow_iff G x Hᶜ (v := v) (A := {o}) (by simpa using hvo)
  simp only [mem_compl,not_not,mem_singleton,forall_eq] at hh
  apply hh.mp
  let z : V → 𝔽 := Pi.single v 1 + Pi.single o 1
  refine ⟨z,by simp [z,Pi.single_apply,hvo],fun u hu => ?_,?_⟩
  · by_contra! hn
    simp [z,Pi.single_apply,hn.1,hn.2] at hu
  suffices he : ∀ b, ∃ d : E → 𝔽, (∀ i ∈ Hᶜ, x i ≠ b → d i = 0) ∧
      ∀ p, (∑ i, d i * Binary.diff G p i) = ∑ u, z u * p u by simpa only [mem_compl] using he
  apply (joint_boundary_iff (G := G) (x := x) (P := Hᶜ) z).mp
  intro b p hp
  have he := Turns.label_const (hx b) p (by
    intro i hi
    apply hp
    simpa [color,or_comm] using hi) v o
  simp only [z,Pi.add_apply,add_mul,sum_add_distrib]
  simp [Pi.single_apply,ite_mul,he,CharTwo.add_self_eq_zero]

omit [Fintype V] [DecidableEq V] in
/-- A nonconstant label on a disconnected color makes each flow
read zero. Thus injectivity suffices for a common repair. -/
theorem connected_of_reads {D : I → E → 𝔽} (o : V)
    (hD : ∀ v, Binary.Flow G (D v)) (y : E → 𝔽)
    (h : ∀ p : V → 𝔽, p o = 0 → (∀ i ∈ H, Binary.diff G p i = 0) →
      (∀ v, (∑ i, D v i * y i * Binary.diff G p i) = 0) → p = 0) :
    ∀ b, Connected G (color (fun i => decide (y i = 1)) b ∪ H) := by
  intro b f hf
  let p (v) : 𝔽 := if f v = f o then 0 else 1
  have hp (i) (hi : i ∈ color (fun i => decide (y i = 1)) b ∪ H) :
      Binary.diff G p i = 0 := by simp [Binary.diff,p,hf i hi]
  have he : p = 0 := by
    apply h p (by simp [p]) (fun i hi => hp i (mem_union_right _ hi))
    intro v
    cases b
    · refine Eq.trans (b := ∑ i, D v i * Binary.diff G p i) (sum_congr rfl ?_) (hD v p)
      intro i _
      by_cases hi : y i = 1
      · simp [hi]
      simp [hp i (by simp [color,hi])]
    apply sum_eq_zero
    intro i _
    by_cases hi : y i = 1
    · rw [hp i (by simp [color,hi]),mul_zero]
    rw [show y i = 0 from (show ∀ a : 𝔽, a ≠ 1 → a = 0 by decide) _ hi,mul_zero,zero_mul]
  have hh (i) : f i = f o := by simpa [p] using congrFun he i
  exact fun i j => (hh i).trans (hh j).symm

/-- The dimension of labels constant on a repair and zero at the
origin equals the number of repair components less one. -/
theorem repair_labels (G : E → V × V) (H : Finset E) (o : V) :
    ∃ L : Submodule 𝔽 (V → 𝔽), finrank 𝔽 L + 1 = (clusters G H univ).parts.card ∧
      ∀ p, p ∈ L ↔ p o = 0 ∧ ∀ i ∈ H, Binary.diff G p i = 0 := by
  obtain ⟨U,hd,hm,_⟩ := component_spaces G
  let L := U H ⊓ LinearMap.ker (LinearMap.proj o : (V → 𝔽) →ₗ[𝔽] 𝔽)
  have hl (p) : p ∈ L ↔ p o = 0 ∧ ∀ i ∈ H, Binary.diff G p i = 0 := by
    simp [L,hm,LinearMap.mem_ker,and_comm]
  refine ⟨L,?_,hl⟩
  let c : (V → 𝔽) := fun _ => 1
  let C := Submodule.span 𝔽 {c}
  have hc : finrank 𝔽 C = 1 := finrank_span_singleton (by
    intro hn
    exact one_ne_zero (congrFun hn o))
  have he : L ⊔ C = U H := by
    apply le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr ((hm _ _).mpr (by simp [c,Binary.diff])))))
    intro p hp
    refine Submodule.mem_sup.mpr ⟨p - p o • c,(hl _).mpr ⟨by simp [c],?_⟩,p o • c,
      C.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)),sub_add_cancel ..⟩
    intro i hi
    simp [Binary.diff,c,sub_eq_zero.mp ((hm _ _).mp hp i hi)]
  have hi : L ⊓ C = ⊥ := by
    apply eq_bot_iff.mpr
    intro p h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h.2
    have ha : a = 0 := by simpa [c] using ((hl _).mp h.1).1
    simp [ha]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq L C
  rw [he,hi] at hh
  simpa [hd,hc] using hh.symm

omit [Fintype E] [DecidableEq E] in
/-- Color reversal is addition in the binary field. -/
theorem xor_binary_change (y : E → Bool) (h : E → 𝔽) :
    (fun e => y e ^^ decide (h e = 1)) =
      fun e => decide (((fun e => ((y e).toNat : 𝔽)) + h) e = 1) := by
  funext e
  exact (show ∀ a : Bool, ∀ z : 𝔽, (a ^^ decide (z = 1)) =
    decide ((a.toNat : 𝔽) + z = 1) by decide) _ _

/-- In any space of changes, at most the number of parts of H
less one is lost from the dimension bound. The selected tests can
take each assignment while H still connects each color. -/
theorem free_repair_tests [Fintype I] (hx : ∀ b, Connected G (color x b ∪ H)) (o : V)
    (K : Submodule 𝔽 (E → 𝔽)) (a : I → Module.Dual 𝔽 (E → 𝔽))
    (hs : ∀ h ∈ K, (∀ i, a i h = 0) → h = 0) :
    ∃ S : Finset I, finrank 𝔽 K + 1 ≤ (clusters G H univ).parts.card + S.card ∧
      (∃ p : V → 𝔽, p o = 0 ∧ (∀ i ∈ H, Binary.diff G p i = 0) ∧
        ∀ h ∈ K, (∀ i ∈ S, a i h = 0) →
          (∃ z, ∀ j, h j * Binary.diff G p j = Binary.diff G z j) → h = 0) ∧
      ∀ b : I → 𝔽, ∃ h ∈ K, (∀ i ∈ S, a i h = b i) ∧
        ∀ c, Connected G (color (fun i => x i ^^ decide (h i = 1)) c ∪ H) := by
  obtain ⟨L,hd,hm⟩ := repair_labels G H o
  obtain ⟨D,hD,hxD⟩ := repair_flow_rows hx o
  obtain ⟨R,hR⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let M (h : K) (p : L) (v : V) :=
    ∑ i, D v i * ((x i).toNat + h.val i : 𝔽) * Binary.diff G p.val i
  let A (h : K) (p : L) := R (M h p)
  have hadd (h p q) : A h (p+q) = A h p + A h q := by
    unfold A
    rw [← map_add]
    congr 1
    ext v
    simp only [M,Submodule.coe_add,Pi.add_apply,Binary.diff,add_sub_add_comm,mul_add,
      sum_add_distrib]
  have ha (h k p) : A (h+k) p = A h p + A k p - A 0 p := by
    unfold A
    rw [← map_add,← map_sub]
    congr 1
    ext v
    simp only [M,Submodule.coe_add,Pi.add_apply,Pi.sub_apply,Submodule.coe_zero,Pi.zero_apply,
      ← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h0 (p) : A 0 p = p := by
    have he : M 0 p = p.val := by
      ext v
      obtain ⟨hp,hp'⟩ := (hm _).mp p.property
      refine Eq.trans (sum_congr rfl ?_) (hxD v _ hp hp')
      intro i _
      cases h : x i <;> simp
    exact (congrArg R he).trans (LinearMap.congr_fun hR p)
  have hi : Function.Injective (A 0) := fun p q h => (h0 p).symm.trans (h.trans (h0 q))
  obtain ⟨S,hS,⟨p,hp⟩,hb⟩ := Binary.free_tests A hadd ha hi (fun i h => a i h.val)
    (fun i h k => map_add (a i) h.val k.val) (fun h hh => Subtype.ext (hs h.val h.property hh))
  refine ⟨S,?_,?_,fun b => ?_⟩
  · rw [Module.card_eq_pow_finrank (K := 𝔽),Module.card_eq_pow_finrank (K := 𝔽) (V := L),
      ZMod.card,← pow_add] at hS
    have := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hS
    omega
  · obtain ⟨ho,hpH⟩ := (hm p.val).mp p.property
    refine ⟨p.val,ho,hpH,?_⟩
    rintro h hk hh ⟨z,hz⟩
    let q : K := ⟨h,hk⟩
    have he : M q p = M 0 p := by
      ext v
      rw [← sub_eq_zero]
      refine Eq.trans ?_ (hD v z)
      unfold M
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [q,Submodule.coe_zero,Pi.zero_apply,← hz]
      ring
    have ha : A q p = A 0 p := congrArg R he
    have hq : q = 0 := hp (Prod.ext (congrArg (· - A 0 p) ha) (funext fun i =>
      (hh i i.property).trans (map_zero (a i)).symm))
    exact congrArg Subtype.val hq
  obtain ⟨h,hA,he⟩ := hb b
  refine ⟨h.val,h.property,he,?_⟩
  rw [xor_binary_change]
  apply connected_of_reads o hD
  intro p hp he' hz
  let q : L := ⟨p,(hm p).mpr ⟨hp,he'⟩⟩
  have hq : M h q = 0 := funext hz
  have hq' : A h q = A h 0 := by
    have hh : A h 0 = 0 := by simpa using (hadd h 0 0).symm
    rw [hh,show A h q = R (M h q) from rfl,hq,map_zero]
  exact congrArg Subtype.val (hA hq')

#print axioms free_repair_tests
end
end RailBridge.Paired
