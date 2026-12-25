import RepairIngleton
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The change in repair rank is local to the turns

Use a binary label for each component of each color. At each vertex
add its two labels. If this sum is zero at all turns of a reversal,
an exchange of the two labels transports the sum to the new coloring.
-/

namespace RailBridge.Paired
open Finset Uniform Module
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {T : Finset V} {P : Finset E} {x y : E → Bool}

private theorem color_labels (hall : Connected G univ) (P : Finset E) :
    ∃ L : (E → Bool) → Submodule (ZMod 2) (V → ZMod 2),
      (∀ x f, f ∈ L x ↔ ∃ a : Bool → V → ZMod 2, f = a false + a true ∧
        ∀ e b, e ∉ P ∨ x e = b → a b (G e).1 = a b (G e).2) ∧
      ∀ x, finrank (ZMod 2) (L x) = (∑ b, repairRank G (color x b) P) + 1 := by
  obtain ⟨U,hd,hm,hu⟩ := component_spaces G
  let A (x : E → Bool) (b) := U (color x b ∪ Pᶜ)
  have he (x b f) : f ∈ A x b ↔ ∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2 := by
    simp [A,hm,Binary.diff,color,sub_eq_zero,or_comm]
  refine ⟨fun x => A x false ⊔ A x true,fun x f => ?_, fun x => ?_⟩
  · rw [Submodule.mem_sup]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      refine ⟨fun i => if i then b else a,rfl,fun e i hi => ?_⟩
      cases i
      · exact (he ..).mp ha e hi
      exact (he ..).mp hb e hi
    rintro ⟨a,rfl,ha⟩
    exact ⟨_,(he ..).mpr (fun e => ha e false),_,(he ..).mpr (fun e => ha e true),rfl⟩
  have ha (b) : finrank (ZMod 2) (A x b) = repairRank G (color x b) P + 1 :=
    (hd _).trans (parts_repair hall _ _)
  have hi : A x false ⊓ A x true = U (univ ∪ Pᶜ) := by
    unfold A
    rw [← hu]
    congr 1
    ext e
    cases h : x e <;> simp [color,h]
  have hi' : finrank (ZMod 2) ↥(A x false ⊓ A x true) = 1 := by
    rw [hi,hd,parts_repair hall,(repairRank_eq_zero_iff hall _ _).mpr
      (connected_mono hall subset_union_left)]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A x false) (A x true)
  rw [hi',ha,ha] at h
  rw [Fintype.sum_bool]
  dsimp only
  omega

omit [Fintype V] [Nonempty V] [DecidableEq E] in
private theorem swap_labels {a : Bool → V → ZMod 2} {σ : V → Bool}
    (ha : ∀ e b, e ∉ P ∨ x e = b → a b (G e).1 = a b (G e).2)
    (ht : ∀ v ∈ T, (a false + a true) v = 0)
    (hs : ∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) :
    ∃ a' : Bool → V → ZMod 2, a false + a true = a' false + a' true ∧
      ∀ e b, e ∉ P ∨ y e = b → a' b (G e).1 = a' b (G e).2 := by
  let a' (b v) := a (b != σ v) v
  have hsame {v} (h : v ∈ T) (b c : Bool) : a b v = a c v := by
    have hv : a false v + a true v = 0 := ht v h
    have he : a false v = a true v :=
      add_right_cancel (hv.trans (CharTwo.add_self_eq_zero (a true v)).symm)
    cases b <;> cases c <;> simp [he]
  refine ⟨a',?_,fun e b hb => ?_⟩
  · ext v
    cases h : σ v <;> simp [a',h,add_comm]
  by_cases he : (G e).1 = (G e).2
  · rw [he]
  let c := (b != (y e != x e))
  have hc : e ∉ P ∨ x e = c := hb.imp_right (by
    intro h
    unfold c
    rw [← h]
    cases y e <;> cases x e <;> rfl)
  have hl (v) (hv : e ∈ star G v) : a' b v = a c v := by
    by_cases h : v ∈ T
    · exact hsame h _ _
    have h' := hs v h e hv
    unfold a' c
    rw [h']
    cases x e <;> cases σ v <;> rfl
  rw [hl _ (by simp [star,Ne.symm he]),hl (G e).2 (by simp [star,he])]
  exact ha e c hc


omit [Nonempty V] in
private theorem label_dual (A : Submodule (ZMod 2) (V → ZMod 2)) :
    ∃ U : Submodule (ZMod 2) (V → ZMod 2),
      (∀ z, z ∈ U ↔ ∀ f ∈ A, ∑ v, z v * f v = 0) ∧
      finrank (ZMod 2) A + finrank (ZMod 2) U = Fintype.card V := by
  let B := Pi.basisFun (ZMod 2) V
  let e := B.toDualEquiv
  have he (z f : V → ZMod 2) : e z f = ∑ v, z v * f v := by
    conv_lhs => rw [← B.sum_repr f]
    rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rw [show e z (B v) = B.repr z v from B.toDual_apply_left z v]
    simp only [B,Pi.basisFun_repr]
  refine ⟨A.dualAnnihilator.map e.symm.toLinearMap,fun z => ?_,?_⟩
  · rw [Submodule.mem_map]
    constructor
    · rintro ⟨l,hl,rfl⟩ f hf
      rw [← he,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      exact (Submodule.mem_dualAnnihilator _).mp hl f hf
    intro hz
    exact ⟨e z,(Submodule.mem_dualAnnihilator _).mpr (fun f hf => (he z f).trans (hz f hf)),
      e.symm_apply_apply z⟩
  rw [LinearEquiv.finrank_map_eq,Subspace.finrank_add_finrank_dualAnnihilator_eq,finrank_pi]

/-- Fix a set T of possible turns. The allowed binary sets in T
have even size in each component of each color with the free edges.
Their dimension plus the repair deficit is invariant under reversals
that turn only at vertices in T. -/
theorem turn_rank (hall : Connected G univ) (P : Finset E) (T : Finset V) :
    ∃ U : (E → Bool) → Submodule (ZMod 2) (V → ZMod 2),
      (∀ x z, z ∈ U x ↔ (∀ v ∉ T, z v = 0) ∧
        ∀ b (f : V → ZMod 2), (∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2) →
          ∑ v, z v * f v = 0) ∧
      (T = univ → ∀ x, (∑ b, repairRank G (color x b) P) + finrank (ZMod 2) (U x) + 1 =
        Fintype.card V) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) →
        (∑ b, repairRank G (color x b) P) + finrank (ZMod 2) (U x) =
        (∑ b, repairRank G (color y b) P) + finrank (ZMod 2) (U y) := by
  obtain ⟨L,hm,hd⟩ := color_labels hall P
  let K := LinearMap.ker (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun v : T => v.val))
  have hk (f) : f ∈ K ↔ ∀ v ∈ T, f v = 0 := by
    unfold K
    rw [LinearMap.mem_ker]
    exact ⟨fun h v hv => congrFun h ⟨v,hv⟩,fun h => funext fun v => h v v.property⟩
  choose U hu hn using fun x => label_dual (L x ⊔ K)
  refine ⟨U,fun x z => ?_,fun hT x => ?_,fun x y σ hs => ?_⟩
  · rw [hu]
    constructor
    · intro h
      constructor
      · intro v hv
        have hv' : (Pi.single v 1 : V → ZMod 2) ∈ K := (hk _).mpr (fun w hw => by
          simp [Pi.single_apply,show w ≠ v from fun h' => hv (h' ▸ hw)])
        simpa [Pi.single_apply] using h _ ((le_sup_right : K ≤ L x ⊔ K) hv')
      intro b f hf
      apply h
      apply (le_sup_left : L x ≤ L x ⊔ K)
      apply (hm x f).mpr
      refine ⟨fun a => if a = b then f else 0,?_,fun e a he => ?_⟩
      · cases b <;> simp
      by_cases hab : a = b
      · subst a
        simpa using hf e he
      simp [hab]
    rintro ⟨hz,hf⟩ f h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl,he⟩ := (hm x _).mp ha
    simp only [Pi.add_apply,mul_add,sum_add_distrib,
      hf false (a false) (fun e => he e false),hf true (a true) (fun e => he e true),zero_add]
    apply sum_eq_zero
    intro v _
    by_cases hv : v ∈ T
    · rw [(hk b).mp hb v hv,mul_zero]
    rw [hz v hv,zero_mul]
  · have hK : K = ⊥ := by
      apply bot_unique
      intro f hf
      exact (Submodule.mem_bot _).mpr (funext fun v => (hk _).mp hf v (by simp [hT]))
    have hh := hn x
    rw [hK,sup_bot_eq,hd] at hh
    omega
  have hl (x y : E → Bool) (h : ∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) :
      L x ⊓ K ≤ L y ⊓ K := by
    intro f hf
    obtain ⟨ha,hk'⟩ := Submodule.mem_inf.mp hf
    obtain ⟨a,rfl,ha'⟩ := (hm x f).mp ha
    exact Submodule.mem_inf.mpr ⟨(hm y _).mpr (swap_labels ha' ((hk _).mp hk') h),hk'⟩
  have heq : L x ⊓ K = L y ⊓ K := by
    refine le_antisymm (hl x y hs) (hl y x (fun v hv e he => ?_))
    rw [hs v hv e he]
    cases x e <;> cases σ v <;> rfl
  have hx := Submodule.finrank_sup_add_finrank_inf_eq (L x) K
  have hy := Submodule.finrank_sup_add_finrank_inf_eq (L y) K
  rw [heq,hd] at hx
  rw [hd] at hy
  have := hn x
  have := hn y
  omega

#print axioms turn_rank
end
end RailBridge.Paired
