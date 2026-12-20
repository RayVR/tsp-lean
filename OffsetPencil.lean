import CircuitOffsets

/-!
# Dimension limit for isotropic vectors

A symmetric pairing `B` on `P` has radical `Q`.
The isotropic vectors `x` give a linear map from `P` to `J → K`.
The kernel of this map contains `Q` and the span of `x` with zero intersection.
-/

namespace RailBridge.Chords
open Module
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem orthogonal_count {J : Type} [Fintype J]
    (P Q : Submodule K W) (B : W →ₗ[K] (W → K))
    (x : J → W) (hx : ∀ i, x i ∈ P)
    (hs : ∀ u v, B u v = B v u)
    (hr : ∀ u, u ∈ Q ↔ u ∈ P ∧ ∀ v ∈ P, B u v = 0)
    (hi : LinearIndependent K (fun i => fun v : P => B (x i) v.1))
    (ho : ∀ i j, B (x i) (x j) = 0) :
    finrank K Q + 2 * Fintype.card J ≤ finrank K P := by
  let φ : P →ₗ[K] (J → K) :=
    { toFun := fun v i => B (x i) v.1
      map_add' := fun u v => by
        funext i
        simp only [Pi.add_apply, Submodule.coe_add, hs (x i), map_add]
      map_smul' := fun c v => by
        funext i
        simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, hs (x i), map_smul] }
  let E : (J → K) →ₗ[K] Dual K (LinearMap.range φ) :=
    { toFun := fun c =>
        { toFun := fun y => ∑ i, c i * y.1 i
          map_add' := fun y z => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y => by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring }
      map_add' := fun c d => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hE : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    funext i
    apply Fintype.linearIndependent_iff.mp hi c
    funext v
    have hv := LinearMap.congr_fun (LinearMap.mem_ker.mp hc) ⟨φ v, v, rfl⟩
    simpa [E, φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv
  have hrange : Fintype.card J ≤ finrank K (LinearMap.range φ) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hE
    rwa [finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq] at hle
  let ψ : Q × (J → K) →ₗ[K] LinearMap.ker φ :=
    { toFun := fun p =>
        ⟨⟨p.1.1 + ∑ i, p.2 i • x i,
          P.add_mem ((hr p.1.1).mp p.1.2).1 (P.sum_mem fun i _ => P.smul_mem _ (hx i))⟩, by
          rw [LinearMap.mem_ker]
          funext j
          change B (x j) (p.1.1 + ∑ i, p.2 i • x i) = 0
          rw [hs, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
            ((hr p.1.1).mp p.1.2).2 _ (hx j), zero_add]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, Pi.smul_apply, ho i j, smul_zero]⟩
      map_add' := fun p q => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun a p => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_add,
          Finset.smul_sum, smul_smul, RingHom.id_apply, smul_eq_mul] }
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨q, c⟩ hqc
    have hsum : q.1 + ∑ i, c i • x i = 0 :=
      congrArg (fun v : LinearMap.ker φ => v.1.1) (LinearMap.mem_ker.mp hqc)
    have hc : c = 0 := by
      funext i
      apply Fintype.linearIndependent_iff.mp hi c
      funext v
      have h0 : B (q.1 + ∑ j, c j • x j) v.1 = 0 := by
        rw [hsum, map_zero]
        rfl
      rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply,
        ((hr q.1).mp q.2).2 v.1 v.2, zero_add] at h0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul] using h0
    have hq : q = 0 := by
      apply Subtype.ext
      simpa [hc] using hsum
    exact Prod.ext hq hc
  have hker : finrank K Q + Fintype.card J ≤ finrank K (LinearMap.ker φ) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hψ
    rwa [finrank_prod, finrank_fintype_fun_eq_card] at hle
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  omega

#print axioms orthogonal_count

end RailBridge.Chords

/-!
# Linear pencil selection

Use the restriction of `A` to the radical of `B`.
If its kernel has property `G`, at most `rank B` scalars give a violation on the larger space.
For alternating `B`, the bound is half the rank.
-/

namespace RailBridge.Chords
open Module
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem choose_pencil (P Q : Submodule K W) (A B : W →ₗ[K] (W → K))
    (G : W → Prop) (S : Finset K)
    (hr : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∀ y ∈ P, B x y = 0)
    (hs : ∀ x y, B x y = B y x)
    (hA : ∀ x ∈ P, ∀ y ∈ P, A x y = A y x)
    (hg : ∀ x ∈ P, G x → ∀ y ∈ P, A x y = 0)
    (hQ : ∀ x ∈ Q, (∀ y ∈ Q, A x y = 0) → G x)
    (hcard : finrank K P < finrank K Q + S.card ∨
      ((∀ x ∈ P, B x x = 0) ∧ finrank K P < finrank K Q + 2 * S.card)) :
    ∃ t ∈ S, ∀ x ∈ P, (∀ y ∈ P, A x y + t * B x y = 0) → G x := by
  classical
  by_contra h
  push_neg at h
  choose x hxP hxEq hxG using fun t : S => h t.1 t.2
  have hQP : Q ≤ P := fun v hv => ((hr v).mp hv).1
  let b : P →ₗ[K] (P → K) :=
    { toFun := fun p y => B p.1 y.1
      map_add' := fun p q => by ext y; exact congrFun (B.map_add p.1 q.1) y.1
      map_smul' := fun c p => by ext y; exact congrFun (B.map_smul c p.1) y.1 }
  have hmem_ker : ∀ p : P, p ∈ LinearMap.ker b ↔ p.1 ∈ Q := by
    intro p
    rw [LinearMap.mem_ker, funext_iff, hr]
    exact ⟨fun h0 => ⟨p.2, fun y hy => h0 ⟨y, hy⟩⟩, fun ⟨_, h0⟩ y => h0 y.1 y.2⟩
  let eKer : LinearMap.ker b ≃ₗ[K] Q :=
    { toFun := fun p => ⟨p.1.1, (hmem_ker p.1).mp p.2⟩
      invFun := fun q => ⟨⟨q.1, hQP q.2⟩, (hmem_ker ⟨q.1, hQP q.2⟩).mpr q.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hAxQ : ∀ t : S, ∀ y ∈ Q, A (x t) y = 0 := by
    intro t y hy
    have h1 := hxEq t y (hQP hy)
    rw [hs (x t) y, ((hr y).mp hy).2 (x t) (hxP t), mul_zero, add_zero] at h1
    exact h1
  have hne : ∀ t : S, b ⟨x t, hxP t⟩ ≠ 0 := by
    intro t hb0
    have hxtQ : x t ∈ Q := (hmem_ker ⟨x t, hxP t⟩).mp (LinearMap.mem_ker.mpr hb0)
    exact hxG t (hQ (x t) hxtQ (hAxQ t))
  let H : Submodule K P :=
    { carrier := {u | ∀ y ∈ Q, A u.1 y = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv y hy => by
        simp only [Submodule.coe_add, map_add, Pi.add_apply, hu y hy, hv y hy, add_zero]
      smul_mem' := fun c u hu y hy => by
        simp only [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, hu y hy, smul_zero] }
  let D := b.domRestrict H
  let C : H →ₗ[K] (P → K) :=
    { toFun := fun u v => -A u.1.1 v.1
      map_add' := fun u v => by ext; simp [add_comm]
      map_smul' := fun c u => by ext; simp }
  have hker : LinearMap.ker D ≤ LinearMap.ker C := by
    intro u hu
    have hq := (hmem_ker u.1).mp hu
    apply LinearMap.mem_ker.mpr
    ext y
    exact neg_eq_zero.mpr (hg _ u.1.2 (hQ _ hq u.2) _ y.2)
  let T := ((LinearMap.ker D).liftQ C hker).comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨F, hF⟩ := T.exists_extend
  have heq (u : H) : F (D u) = C u := by
    have he := LinearMap.congr_fun hF (⟨D u, LinearMap.mem_range_self D u⟩ : LinearMap.range D)
    change F (D u) = (LinearMap.ker D).liftQ C hker (D.quotKerEquivRange.symm ⟨D u, _⟩) at he
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
    exact he
  have hev (t : S) : Module.End.HasEigenvector F t.1 (b ⟨x t, hxP t⟩) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne t⟩
    apply (heq ⟨⟨x t, hxP t⟩, hAxQ t⟩).trans
    ext y
    exact (eq_neg_of_add_eq_zero_right (hxEq t y.1 y.2)).symm
  have hli := Module.End.eigenvectors_linearIndependent' F (fun t : S => t.1) Subtype.val_injective _ hev
  have hli_range : LinearIndependent K (fun t : S => LinearMap.rangeRestrict b ⟨x t, hxP t⟩) :=
    hli.of_comp (LinearMap.range b).subtype
  have hle : S.card ≤ finrank K (LinearMap.range b) := by
    simpa [Fintype.card_coe] using hli_range.fintype_card_le_finrank
  have hrk : finrank K (LinearMap.range b) + finrank K Q = finrank K P := by
    rw [← eKer.finrank_eq]
    exact LinearMap.finrank_range_add_finrank_ker b
  rcases hcard with hcard | ⟨halt, hcard⟩
  · omega
  have ho : ∀ t u : S, B (x t) (x u) = 0 := by
    intro t u
    by_cases htu : t = u
    · subst u
      exact halt _ (hxP t)
    have hne' : t.val - u.val ≠ 0 := sub_ne_zero.mpr (fun he => htu (Subtype.ext he))
    have e1 := hxEq t (x u) (hxP u)
    have e2 := hxEq u (x t) (hxP t)
    rw [hs (x u) (x t), hA (x u) (hxP u) (x t) (hxP t)] at e2
    apply (mul_eq_zero.mp (show (t.val - u.val) * B (x t) (x u) = 0 by
      linear_combination e1 - e2)).resolve_left hne'
  have hn := orthogonal_count P Q B x hxP hs hr hli ho
  rw [Fintype.card_coe] at hn
  omega

#print axioms choose_pencil

end RailBridge.Chords
