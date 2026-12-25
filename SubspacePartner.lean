import RepairParity

/-!
# A change beyond a specified subspace

Consider a space of permissible flows. First require the initial
boundaries on these flows to distinguish the repair components.
Exclude a subspace of codimension at least the number of components
less one. A change outside that subspace keeps the repair.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E : Type}

private theorem avoid_two [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (A B : Submodule 𝔽 V) (n : ℕ) (ha : finrank 𝔽 A + n ≤ finrank 𝔽 V)
    (hb : finrank 𝔽 B + n ≤ finrank 𝔽 V) :
    ∃ U : Submodule 𝔽 V, finrank 𝔽 U = n ∧ Disjoint A U ∧ Disjoint B U := by
  induction n with
  | zero => exact ⟨⊥,finrank_bot _ _,disjoint_bot_right,disjoint_bot_right⟩
  | succ n ih =>
    obtain ⟨U,hu,hau,hbu⟩ := ih (by omega) (by omega)
    have htop (S : Submodule 𝔽 V) (hs : finrank 𝔽 S + (n+1) ≤ finrank 𝔽 V) :
        ∃ x, x ∉ S ⊔ U := by
      apply not_forall.mp
      rw [← Submodule.eq_top_iff']
      intro h
      have hm := Submodule.finrank_add_le_finrank_add_finrank S U
      rw [h,finrank_top] at hm
      omega
    obtain ⟨x,hx⟩ := htop A ha
    obtain ⟨y,hy⟩ := htop B hb
    obtain ⟨z,hz,hz'⟩ : ∃ z, z ∉ A ⊔ U ∧ z ∉ B ⊔ U := by
      by_cases hx' : x ∈ B ⊔ U
      · by_cases hy' : y ∈ A ⊔ U
        · refine ⟨x+y,fun h => hx ?_,fun h => hy ?_⟩
          · simpa using Submodule.sub_mem (A ⊔ U) h hy'
          simpa using Submodule.sub_mem (B ⊔ U) h hx'
        exact ⟨y,hy',hy⟩
      exact ⟨x,hx,hx'⟩
    let D := Submodule.span 𝔽 {z}
    have hd : Disjoint (A ⊔ U) D := Submodule.disjoint_span_singleton_of_not_mem hz
    have hd' : Disjoint (B ⊔ U) D := Submodule.disjoint_span_singleton_of_not_mem hz'
    refine ⟨U ⊔ D,?_,hau.disjoint_sup_right_of_disjoint_sup_left hd,
      hbu.disjoint_sup_right_of_disjoint_sup_left hd'⟩
    have hh := Submodule.finrank_sup_add_finrank_inf_eq U D
    have h0 : z ≠ 0 := fun he => hz (he.symm ▸ (A ⊔ U).zero_mem)
    rw [(hd.mono_left le_sup_right).eq_bot,finrank_bot,add_zero,hu,
      show finrank 𝔽 D = 1 from finrank_span_singleton h0] at hh
    exact hh

/-- A successful parameter can avoid an arbitrary subspace of
sufficient codimension. Its elements need not belong to the kernel. -/
theorem partner_outside [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (B : V →ₗ[𝔽] V →ₗ[𝔽] W) (halt : ∀ h, B h h = 0)
    (T : V →ₗ[𝔽] W) (hT : Function.Surjective T) (N : Submodule 𝔽 V)
    (hn : N ≠ ⊤) (hd : finrank 𝔽 N + finrank 𝔽 W ≤ finrank 𝔽 V) :
    ∃ x ∉ N, Function.Surjective (T + B x) := by
  by_cases hw : 0 < finrank 𝔽 W
  · have ht := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hT,finrank_top] at ht
    obtain ⟨U,hu,hd',hd''⟩ := avoid_two N (LinearMap.ker T) _ hd (by omega)
    letI : Nontrivial U := finrank_pos_iff.mp (hu.symm ▸ hw)
    let C : U →ₗ[𝔽] U →ₗ[𝔽] W :=
      { toFun := fun x => (B x.val).comp U.subtype
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    have hi : Function.Injective (T.comp U.subtype) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
      exact Submodule.disjoint_def.mp hd'' x.val (LinearMap.mem_ker.mpr hx) x.property
    obtain ⟨x,hx,hc⟩ := Binary.alternating_partner C (fun x => halt x.val) _ hi
    refine ⟨x.val,fun h => hx (Subtype.ext (Submodule.disjoint_def.mp hd' _ h x.property)),?_⟩
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hu).mp hc
    intro w
    obtain ⟨u,he⟩ := hs w
    exact ⟨u.val,he⟩
  rw [ne_eq,Submodule.eq_top_iff'] at hn
  obtain ⟨x,hx⟩ := not_forall.mp hn
  refine ⟨x,hx,fun w => ⟨0,?_⟩⟩
  rw [finrank_pos_iff] at hw
  letI := not_nontrivial_iff_subsingleton.mp hw
  exact Subsingleton.elim _ _

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {G : E → V × V} {K : Submodule 𝔽 (E → 𝔽)} {H : Finset E}

/-- With full initial range, each proper subspace of codimension
at least the label dimension omits some change that keeps H. -/
theorem repair_outside (hk : ∀ h ∈ K, Binary.Flow G h)
    (o : V) (y : E → 𝔽) (N : Submodule 𝔽 K) (hn : N ≠ ⊤)
    (hd : finrank 𝔽 N + (clusters G H univ).parts.card ≤ finrank 𝔽 K + 1)
    (ht : ∀ p : V → 𝔽, p o = 0 → (∀ i ∈ H, Binary.diff G p i = 0) →
      (∀ h ∈ K, (∑ e, h e * y e * Binary.diff G p e) = 0) → p = 0) :
    ∃ h : K, h ∉ N ∧ ∀ b, Connected G (color (fun e => decide ((y+h.val) e = 1)) b ∪ H) := by
  obtain ⟨L,hl,hm⟩ := repair_labels G H o
  obtain ⟨A,_,hq,hs⟩ := flow_readings hk L
  have hT : Function.Surjective (A y) :=
    (hs _).mpr fun p hp => ht _ ((hm _).mp hp).1 ((hm _).mp hp).2
  have hd' : finrank 𝔽 N + finrank 𝔽 (Dual 𝔽 L) ≤ finrank 𝔽 K := by
    rw [Subspace.dual_finrank_eq]
    omega
  obtain ⟨h,hh,ha⟩ := partner_outside (A.comp K.subtype) hq (A y) hT N hn hd'
  have hi : Function.Surjective (A (y+h.val)) := by rw [map_add]; exact ha
  refine ⟨h,hh,repair_of_readings hk o _ fun p hp hf => ?_⟩
  exact (hs _).mp hi p ((hm _).mpr ⟨hp,hf⟩)

#print axioms repair_outside
end
end RailBridge.Paired
