import AlternatingTests
import RepairFreedom

/-!
# Parity of changes that keep a repair

A flow and a coloring give a boundary functional on the labels
constant on the repair. A family of flows suffices for the repair
if these functionals distinguish the labels. A space of flows of
dimension equal to the label dimension gives a linear test for
the possibility of either value at a specified comparison.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {G : E → V × V} {K : Submodule 𝔽 (E → 𝔽)} {H : Finset E}

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
/-- A flow gives zero on the diagonal. The full range condition
means that the restricted boundaries distinguish all labels. -/
theorem flow_readings (hk : ∀ h ∈ K, Binary.Flow G h) (L : Submodule 𝔽 (V → 𝔽)) :
    ∃ A : (E → 𝔽) →ₗ[𝔽] K →ₗ[𝔽] Dual 𝔽 L,
      (∀ y h p, A y h p = ∑ e, h.val e * y e * Binary.diff G p.val e) ∧
      (∀ h : K, A h.val h = 0) ∧
      ∀ y, Function.Surjective (A y) ↔ ∀ p ∈ L,
        (∀ h ∈ K, (∑ e, h e * y e * Binary.diff G p e) = 0) → p = 0 := by
  let f (v : V) : Dual 𝔽 (V → 𝔽) := LinearMap.proj v
  let d (e : E) : Dual 𝔽 L := (f (G e).1 - f (G e).2).comp L.subtype
  let b (e : E) : K →ₗ[𝔽] Dual 𝔽 L :=
    ((LinearMap.proj e).comp K.subtype).smulRight (d e)
  let A : (E → 𝔽) →ₗ[𝔽] K →ₗ[𝔽] Dual 𝔽 L :=
    ∑ e, (LinearMap.proj e).smulRight (b e)
  have he (y h p) : A y h p = ∑ e, h.val e * y e * Binary.diff G p.val e := by
    simp only [A,b,d,f,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,LinearMap.sub_apply,Submodule.subtype_apply,LinearMap.smul_apply,
      smul_eq_mul,Binary.diff]
    apply sum_congr rfl
    intros
    ring
  refine ⟨A,he,?_,fun y => ?_⟩
  · intro h
    apply LinearMap.ext
    intro p
    rw [he]
    simp only [show ∀ c : 𝔽, c*c = c by decide]
    exact hk _ h.property p.val
  rw [← LinearMap.flip_injective_iff₁,injective_iff_map_eq_zero]
  constructor
  · intro hi p hp hz
    have hh : (A y).flip ⟨p,hp⟩ = 0 := by
      exact LinearMap.ext fun h => (he y h ⟨p,hp⟩).trans (hz _ h.property)
    exact congrArg Subtype.val (hi _ hh)
  intro hi p hp
  apply Subtype.ext
  exact hi p.val p.property fun h hh =>
    (he y ⟨h,hh⟩ p).symm.trans (LinearMap.congr_fun hp ⟨h,hh⟩)

omit [Fintype V] [DecidableEq V] in
/-- Label separation by the flows is enough for the same repair. -/
theorem repair_of_readings (hk : ∀ h ∈ K, Binary.Flow G h) (o : V) (x : E → 𝔽)
    (hd : ∀ p : V → 𝔽, p o = 0 → (∀ e ∈ H, Binary.diff G p e = 0) →
      (∀ h ∈ K, (∑ e, h e * x e * Binary.diff G p e) = 0) → p = 0) :
    ∀ b, Connected G (color (fun e => decide (x e = 1)) b ∪ H) := by
  apply connected_of_reads o (D := fun h : K => h.val) (fun h => hk _ h.property)
  exact fun p hp hh hz => hd p hp hh fun h he => hz ⟨h,he⟩

/-- A single linear map applies to all colorings and comparisons.
A nonzero test value permits each assignment. With full initial
range, a nonzero change attains the test value even if it is zero. -/
theorem repair_parity (hk : ∀ h ∈ K, Binary.Flow G h) (o : V)
    (hk' : 0 < finrank 𝔽 K) (hr : finrank 𝔽 K + 1 = (clusters G H univ).parts.card) :
    ∃ Z : (E → 𝔽) →ₗ[𝔽] (E → 𝔽), (∀ y, Z y ∈ K) ∧ (∀ h ∈ K, Z h = 0) ∧
      (∀ y, (∀ h ∈ K, ∀ p : V → 𝔽, (∀ i ∈ H, Binary.diff G p i = 0) →
        (∑ e, h e * y e * Binary.diff G p e) = 0) → Z y = 0) ∧
      (∀ y, Z y = ∑ h : K,
        if ∀ p : V → 𝔽, p o = 0 → (∀ i ∈ H, Binary.diff G p i = 0) →
            (∀ z ∈ K, (∑ e, z e * (y+h.val) e * Binary.diff G p e) = 0) → p = 0
        then h.val else 0) ∧
      ∀ y (a : Dual 𝔽 (E → 𝔽)),
        (a (Z y) ≠ 0 → ∀ b, ∃ h ∈ K, a h = b ∧
          ∀ c, Connected G (color (fun e => decide ((y+h) e = 1)) c ∪ H)) ∧
        ((∀ p : V → 𝔽, p o = 0 → (∀ i ∈ H, Binary.diff G p i = 0) →
          (∀ h ∈ K, (∑ e, h e * y e * Binary.diff G p e) = 0) → p = 0) →
          ∃ h ∈ K, h ≠ 0 ∧ a h = a (Z y) ∧
            ∀ c, Connected G (color (fun e => decide ((y+h) e = 1)) c ∪ H)) := by
  obtain ⟨L,hl,hm⟩ := repair_labels G H o
  obtain ⟨A,he,hq,hs⟩ := flow_readings hk L
  let B := A.comp K.subtype
  letI : Nontrivial K := finrank_pos_iff.mp hk'
  have hd : finrank 𝔽 K = finrank 𝔽 (Dual 𝔽 L) := by
    rw [Subspace.dual_finrank_eq]
    omega
  let e := LinearEquiv.ofFinrankEq K (Dual 𝔽 L) hd
  letI : Fintype (Dual 𝔽 L) := Fintype.ofEquiv _ e.toEquiv
  have hc := Fintype.card_congr e.toEquiv
  obtain ⟨Z,hz,hZ⟩ := Binary.alternating_sum B hq hc
  have hi (y) := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := A y)
  have hh (y) (h : K) (hp : Function.Injective (A y + B h)) :
      ∀ c, Connected G (color (fun e => decide ((y+h.val) e = 1)) c ∪ H) := by
    have hy : Function.Injective (A (y+h.val)) := by rw [map_add]; exact hp
    apply repair_of_readings hk o
    intro p hp' ht
    exact (hs _).mp ((hi _).mp hy) p ((hm _).mpr ⟨hp',ht⟩)
  refine ⟨K.subtype.comp (Z.comp A),fun y => (Z (A y)).property,
    fun h hh' => congrArg Subtype.val (hz ⟨h,hh'⟩),?_,?_,fun y a => ?_⟩
  · intro y hy
    have ha : A y = 0 := by
      refine LinearMap.ext fun h => LinearMap.ext fun p => ?_
      exact (he y h p).trans (hy _ h.property _ ((hm _).mp p.property).2)
    simp [ha]
  · intro y
    change K.subtype (Z (A y)) = _
    rw [hZ,map_sum]
    refine sum_congr rfl fun h _ => ?_
    have hs' : Function.Injective (A y + B h) ↔ ∀ p : V → 𝔽, p o = 0 →
        (∀ i ∈ H, Binary.diff G p i = 0) →
        (∀ z ∈ K, (∑ e, z e * (y+h.val) e * Binary.diff G p e) = 0) → p = 0 := by
      change Function.Injective (A y + A h.val) ↔ _
      rw [← map_add,hi,hs]
      simp only [hm,and_imp]
    by_cases hj : Function.Injective (A y + B h)
    · rw [if_pos hj,if_pos (hs'.mp hj)]
      rfl
    rw [if_neg hj,if_neg (mt hs'.mpr hj),map_zero]
  let b := a.comp K.subtype
  have ht := Binary.alternating_choice B hq (A y) b
  rw [← hZ] at ht
  constructor
  · intro hn v
    obtain ⟨h,hi',hb⟩ := ht.1 hn v
    exact ⟨h.val,h.property,hb,hh y h hi'⟩
  intro hy
  have h0 : Function.Injective (A y) := by
    refine (hi _).mpr ((hs _).mpr fun p hp => ?_)
    exact hy _ ((hm _).mp hp).1 ((hm _).mp hp).2
  obtain ⟨h,hn,hi',hb⟩ := ht.2 h0
  exact ⟨h.val,h.property,fun h0 => hn (Subtype.ext h0),hb,hh y h hi'⟩

#print axioms repair_parity
end
end RailBridge.Paired
