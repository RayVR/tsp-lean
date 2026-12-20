import GraphBoundary

/-!
# Dense sides and split incidence cuts

An active vertex on one color side gives a dense subset on that side.
Each active vertex has two ports in `T`. No edge of `T` crosses the cut.
This result gives the incidence cut bound from the dense weight `1 / W` and the regular weight `1 / |K|`.
-/

namespace RailBridge

open Finset

/-- A color side with a nonempty subset `X` that has a minimum of `X.card` internal edges. -/
def DenseSide {V E : Type} [DecidableEq V] [Fintype E] (d : E → V × V)
    (f : V → Bool) (b : Bool) : Prop :=
  ∃ X : Finset V, X.Nonempty ∧ (∀ v ∈ X, f v = b) ∧
    X.card ≤ (univ.filter fun e => (d e).1 ∈ X ∧ (d e).2 ∈ X).card

/-- An active vertex on color side `c` makes side `c` dense. -/
theorem dense_active {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K]
    (d : E → V × V) (κ : (V × K) ≃ (E × Bool))
    (hd : ∀ e, d e = ((κ.symm (e,false)).1,(κ.symm (e,true)).1))
    (a b : V → K) (T : Finset E)
    (hT : ∀ z k, (κ (z,k)).1 ∈ T ↔ a z ≠ b z ∧ (k = a z ∨ k = b z))
    (f : V → Bool) (hc : ∀ e ∈ T, f (d e).1 = f (d e).2) (c : Bool)
    (h : ∃ v, a v ≠ b v ∧ f v = c) : DenseSide d f c := by
  let X : Finset V := univ.filter fun v => a v ≠ b v ∧ f v = c
  let S : Finset E := univ.filter fun e => (d e).1 ∈ X ∧ (d e).2 ∈ X
  refine ⟨X, ?_, fun v hv => (mem_filter.mp hv).2.2, ?_⟩
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
  · let φ : V × Bool → E × Bool := fun p => κ (p.1, if p.2 then b p.1 else a p.1)
    have hcard : (X ×ˢ (univ : Finset Bool)).card ≤ (S ×ˢ (univ : Finset Bool)).card := by
      refine card_le_card_of_injOn φ ?_ ?_
      · rintro ⟨v, t⟩ hvt
        have ⟨hne, hfv⟩ := (mem_filter.mp (mem_product.mp hvt).1).2
        let k := if t then b v else a v
        have hk : k = a v ∨ k = b v := by cases t <;> simp [k]
        have heT : (κ (v, k)).1 ∈ T := (hT v k).mpr ⟨hne, hk⟩
        set p := κ (v, k) with hp
        have hsymm : κ.symm p = (v, k) := by rw [hp, Equiv.symm_apply_apply]
        have hend_act : ∀ s : Bool, a (κ.symm (p.1, s)).1 ≠ b (κ.symm (p.1, s)).1 := by
          intro s
          rcases hq : κ.symm (p.1, s) with ⟨z, k'⟩
          have hqz : (κ (z, k')).1 ∈ T := by
            have hinv : κ (z, k') = (p.1, s) := by rw [← hq, Equiv.apply_symm_apply]
            simpa [hinv] using heT
          exact ((hT z k').mp hqz).1
        have hfe : f (d p.1).1 = f (d p.1).2 := hc p.1 heT
        have hf12 : f (d p.1).1 = c ∧ f (d p.1).2 = c := by
          rcases p with ⟨e, s⟩
          cases s
          · have h1 : (d e).1 = v := by
              rw [hd e]
              exact congrArg Prod.fst hsymm
            exact ⟨h1 ▸ hfv, hfe.symm.trans (h1 ▸ hfv)⟩
          · have h2 : (d e).2 = v := by
              rw [hd e]
              exact congrArg Prod.fst hsymm
            exact ⟨hfe.trans (h2 ▸ hfv), h2 ▸ hfv⟩
        have hmemS : p.1 ∈ S := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_univ _, ?_, hf12.1⟩
            rw [hd p.1]
            exact hend_act false
          · refine mem_filter.mpr ⟨mem_univ _, ?_, hf12.2⟩
            rw [hd p.1]
            exact hend_act true
        exact mem_product.mpr ⟨hmemS, mem_univ _⟩
      · rintro ⟨v₁, t₁⟩ h₁ ⟨v₂, t₂⟩ h₂ heq
        have hpair : (v₁, if t₁ then b v₁ else a v₁) = (v₂, if t₂ then b v₂ else a v₂) :=
          κ.injective heq
        have hv : v₁ = v₂ := congrArg Prod.fst hpair
        subst hv
        have hk : (if t₁ then b v₁ else a v₁) = (if t₂ then b v₁ else a v₁) :=
          congrArg Prod.snd hpair
        have hne : a v₁ ≠ b v₁ := (mem_filter.mp (mem_product.mp h₁).1).2.1
        cases t₁ <;> cases t₂ <;> simp_all
    simp only [card_product, card_univ, Fintype.card_bool] at hcard
    exact Nat.le_of_mul_le_mul_right hcard (by decide)

private lemma cut_lb {V E : Type} [Fintype E] (d : E → V × V) (f : V → Bool)
    (w : V → ℝ) (M : ℝ) (hM : 0 < M) (hMb : M ≤ (boundary d f : ℝ))
    (hw : ∀ v, f v = true → 1 / M ≤ w v) :
    1 ≤ ∑ e, ((if f (d e).1 = true ∧ f (d e).2 = false then w (d e).1 else 0) +
      (if f (d e).2 = true ∧ f (d e).1 = false then w (d e).2 else 0)) := by
  have hterm : ∀ e : E, (jump (f (d e).1) (f (d e).2) : ℝ) * (1 / M) ≤
      (if f (d e).1 = true ∧ f (d e).2 = false then w (d e).1 else 0) +
      (if f (d e).2 = true ∧ f (d e).1 = false then w (d e).2 else 0) := by
    intro e
    cases h1 : f (d e).1 <;> cases h2 : f (d e).2 <;> simp [jump]
    · simpa [one_div] using hw _ h2
    · simpa [one_div] using hw _ h1
  calc
    (1 : ℝ) = M * (1 / M) := (mul_one_div_cancel hM.ne').symm
    _ ≤ (boundary d f : ℝ) * (1 / M) :=
      mul_le_mul_of_nonneg_right hMb (one_div_nonneg.mpr hM.le)
    _ = ∑ e, (jump (f (d e).1) (f (d e).2) : ℝ) * (1 / M) := by
      rw [boundary, Nat.cast_sum, sum_mul]
    _ ≤ _ := sum_le_sum fun e _ => hterm e

/-- A root vertex exists with weighted incidence sum `≥ 1` for each nonconstant cut that is
constant on `T`. -/
theorem split_incidence_cut {V E K : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] (d : E → V × V) (κ : (V × K) ≃ (E × Bool))
    (hd : ∀ e, d e = ((κ.symm (e,false)).1,(κ.symm (e,true)).1))
    (a b : V → K) (T : Finset E)
    (hT : ∀ z k, (κ (z,k)).1 ∈ T ↔ a z ≠ b z ∧ (k = a z ∨ k = b z))
    (W : ℝ) (hk : 0 < Fintype.card K) (hW : (Fintype.card K : ℝ) ≤ W)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → Fintype.card K ≤ boundary d f)
    (hdense : ∀ f : V → Bool, DenseSide d f false → DenseSide d f true → W ≤ boundary d f) :
    let w := fun v => if a v = b v then 1 / (Fintype.card K : ℝ) else 1 / W
    ∃ r : V, ∀ f : V → Bool, f r = false → PathSubtour.Nonconstant f →
      (∀ e ∈ T, f (d e).1 = f (d e).2) →
      1 ≤ ∑ e, ((if f (d e).1 = true ∧ f (d e).2 = false then w (d e).1 else 0) +
        (if f (d e).2 = true ∧ f (d e).1 = false then w (d e).2 else 0)) := by
  intro w
  have hkpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast hk
  have hWpos : 0 < W := lt_of_lt_of_le hkpos hW
  have hinv : 1 / W ≤ 1 / (Fintype.card K : ℝ) := one_div_le_one_div_of_le hkpos hW
  have hwW : ∀ v, 1 / W ≤ w v := by
    intro v
    dsimp [w]
    split_ifs
    · exact hinv
    · exact le_rfl
  by_cases hex : ∃ v : V, a v ≠ b v
  · obtain ⟨r, hr⟩ := hex
    refine ⟨r, fun f hfr hnc hc => ?_⟩
    by_cases ht : ∃ v : V, a v ≠ b v ∧ f v = true
    · exact cut_lb d f w W hWpos
        (hdense f (dense_active d κ hd a b T hT f hc false ⟨r, hr, hfr⟩)
          (dense_active d κ hd a b T hT f hc true ht))
        fun v _ => hwW v
    · refine cut_lb d f w (Fintype.card K : ℝ) hkpos (by exact_mod_cast hcut f hnc) ?_
      intro v hfv
      have hab : a v = b v := by
        by_contra hne
        exact ht ⟨v, hne, hfv⟩
      simp [w, hab]
  · obtain ⟨r⟩ := ‹Nonempty V›
    refine ⟨r, fun f _ hnc _ => ?_⟩
    refine cut_lb d f w (Fintype.card K : ℝ) hkpos (by exact_mod_cast hcut f hnc) ?_
    intro v _
    have hab : a v = b v := by
      by_contra hne
      exact hex ⟨v, hne⟩
    simp [w, hab]

#print axioms dense_active
#print axioms split_incidence_cut

end RailBridge
