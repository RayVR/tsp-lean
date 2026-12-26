import CubicSigns

/-!
# Number of translations for each even sign pattern

One equation follows from the others. Each nonempty fiber is a translate
of the kernel, so the count is independent of the support of the signs.
-/

namespace RailBridge.CubicSigns
open Finset Module Paired
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E W : Type} [AddCommGroup W] [Module 𝔽 W] [Finite W]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
    {g : E → V × V} {f : E → Dual 𝔽 W}

theorem sign_count
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3)
    (hn : ∀ e, f e ≠ 0) (hs : ∀ v, ∑ e ∈ star g v, f e = 0)
    {b : E → 𝔽} (hb : ∑ e, b e = 0) :
    Nat.card {t // signs g f t = b} =
      2 ^ (Fintype.card V * finrank 𝔽 W + 1 - Fintype.card E) := by
  classical
  letI := Fintype.ofFinite W
  let D := signs g f
  let L : (E → 𝔽) →ₗ[𝔽] 𝔽 := ∑ e, LinearMap.proj e
  have hL (x : E → 𝔽) : L x = ∑ e, x e := by simp [L, LinearMap.sum_apply]
  have hr : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨e⟩ := ‹Nonempty E›
    exact ⟨Pi.single e x, by simp [hL, Pi.single_apply]⟩
  have hD : LinearMap.range D = LinearMap.ker L := by
    ext b
    rw [LinearMap.mem_ker,hL]
    exact signs_iff hg hc hd hn hs b
  have hrL := L.finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self,finrank_pi] at hrL
  have hrD := D.finrank_range_add_finrank_ker
  rw [hD,finrank_pi_fintype, sum_const,card_univ,smul_eq_mul] at hrD
  obtain ⟨t,rfl⟩ := (signs_iff hg hc hd hn hs b).mpr hb
  have he : Nat.card {s // D s = D t} = Nat.card (LinearMap.ker D) :=
    Nat.card_congr (D.toAddMonoidHom.fiberEquivKer t)
  rw [he, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]
  congr 1
  omega

#print axioms sign_count
end
end RailBridge.CubicSigns
