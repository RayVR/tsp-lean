import RootPartners

/-!
# A relation between the prescribed tests and one interior cut

Impose zero change on some tests. In the space left, ask for a
nonzero change on a second list. If this list has sufficient rank
and no such change keeps the repair, a nonempty combination of the
first tests equals the intersection of a color with a cut on flows.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E J W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [AddCommGroup W] [Module 𝔽 W] {g : E → V × V} {u : V}
    {K : Submodule 𝔽 (E → 𝔽)} {x : E → Bool} {H : Finset E}

/-- The cut avoids the repair. Its intersection with one color
gives a nonzero functional on the full space of root-free changes.
Only the tests that define K occur on the right. -/
theorem repair_relation (o : Rest u) (hx : ∀ b, Away g u (color x b ∪ H))
    (a : J → Dual 𝔽 (E → 𝔽))
    (hk : ∀ h, h ∈ K ↔ h ∈ rootCycles (rootGraph u g) ∧ ∀ j, a j h = 0)
    (R : K →ₗ[𝔽] W) (hr : 0 < finrank 𝔽 (LinearMap.range R))
    (hd : (clusters (interior (rootGraph u g) o) H univ).parts.card ≤
      finrank 𝔽 (LinearMap.range R) + 1)
    (hb : ∀ h : K, R h ≠ 0 →
      ¬ ∀ b, Away g u (color (fun e => x e ^^ decide (h.val e = 1)) b ∪ H)) :
    let G := interior (rootGraph u g) o
    ∃ (p : Rest u → 𝔽) (t : J → 𝔽), p o = 0 ∧ p ≠ 0 ∧
      (∀ e ∈ H, Binary.diff G p e = 0) ∧
      (∃ h ∈ rootCycles (rootGraph u g), (∑ j, t j * a j h) ≠ 0) ∧
      ∀ h ∈ rootCycles (rootGraph u g),
        (∑ e, h e * (x e).toNat * Binary.diff G p e) = ∑ j, t j * a j h := by
  intro G
  let C := rootCycles (rootGraph u g)
  have ht := R.finrank_range_add_finrank_ker
  have hn : LinearMap.ker R ≠ ⊤ := by
    intro h
    rw [h,finrank_top] at ht
    omega
  have hf (h) (hh : h ∈ K) : Binary.Flow G h := by
    have he := ((hk _).mp hh).1
    exact (interior_flow o h he.2).mpr he.1
  obtain ⟨p,hp,hh,hz,hp'⟩ : ∃ p : Rest u → 𝔽, p o = 0 ∧
      (∀ e ∈ H, Binary.diff G p e = 0) ∧
      (∀ h ∈ K, (∑ e, h e * (x e).toNat * Binary.diff G p e) = 0) ∧ p ≠ 0 := by
    by_contra! hz
    change (clusters G H univ).parts.card ≤ _ at hd
    obtain ⟨h,hN,ha⟩ := repair_outside hf o (fun e => (x e).toNat) _ hn (H := H)
      (by omega) hz
    apply hb h (mt LinearMap.mem_ker.mpr hN)
    intro b
    rw [xor_binary_change]
    exact rootGraph_away.mp (away_of_interior (ha b))
  let φ : Dual 𝔽 C := ∑ e, ((x e).toNat * Binary.diff G p e) •
    ((LinearMap.proj e : Dual 𝔽 (E → 𝔽)).comp C.subtype)
  have he (h : C) : φ h = ∑ e, h.val e * (x e).toNat * Binary.diff G p e := by
    simp only [φ,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,LinearMap.proj_apply,smul_eq_mul]
    apply sum_congr rfl
    intros
    ring
  obtain ⟨t,ht⟩ := Trail.exists_coeff (fun j => (a j).comp C.subtype) φ
    (fun h hj => (he h).trans (hz _ ((hk _).mpr ⟨h.property,hj⟩)))
  have hm (h) (hc : h ∈ C) := (he ⟨h,hc⟩).symm.trans (ht ⟨h,hc⟩)
  refine ⟨p,t,hp,hp',hh,?_,hm⟩
  apply Classical.byContradiction
  intro hn'
  apply hp'
  apply root_reads o (fun b => (rootGraph_away.mpr (hx b)).interior o) p hp hh
  exact fun h hc => (hm h hc).trans (not_ne_iff.mp (fun ht => hn' ⟨h,hc,ht⟩))

#print axioms repair_relation
end
end RailBridge.Paired
