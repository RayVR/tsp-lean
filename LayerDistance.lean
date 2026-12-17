import LayerPrice

/-!
Two different layer sets of equal size each contain a layer that the other set does not contain.
A Boolean cut has mass one or more on the empty set and mass less than one on one set.
Then the cut has mass two or more on the other set.
-/

namespace DirectedGap
open Finset

private lemma pi_invariant_iff_zero {E : Type} {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (S : Finset (Fin L)) (x : E × Fin L → Bool)
    (hinv : ∀ v, x (layered σ π S v) = x v) :
    ∀ k : ℕ, k < L →
      ((∀ e, x (π e, (k : Fin L)) = x (e, (k : Fin L))) ↔
        (∀ e, x (π e, 0) = x (e, 0))) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_lt : k < L := by omega
    have hcast : ((k : Fin L) + 1) = ((k + 1 : ℕ) : Fin L) := by
      simp [Nat.cast_add]
    have hnowrap : (k : Fin L) + 1 ≠ 0 := by
      rw [hcast, ne_eq, Fin.ext_iff, Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hk]
      omega
    let p : Equiv.Perm E := if (k : Fin L) ∈ S then π else 1
    have hp (e : E) : x (p e, ((k + 1 : ℕ) : Fin L)) = x (e, (k : Fin L)) := by
      have h1 := hinv (e, (k : Fin L))
      simp only [layered, hnowrap, ↓reduceIte, Equiv.Perm.one_apply] at h1
      rw [hcast] at h1
      exact h1
    have hcomm (e : E) : p (π e) = π (p e) := by
      by_cases hmem : (k : Fin L) ∈ S <;> simp [p, hmem]
    have hstep :
        (∀ e, x (π e, ((k + 1 : ℕ) : Fin L)) = x (e, ((k + 1 : ℕ) : Fin L))) ↔
          (∀ e, x (π e, (k : Fin L)) = x (e, (k : Fin L))) := by
      constructor
      · intro h e
        rw [← hp (π e), hcomm e, h (p e), hp e]
      · intro h e
        calc
          x (π e, ((k + 1 : ℕ) : Fin L))
              = x (π (p (p⁻¹ e)), ((k + 1 : ℕ) : Fin L)) := by simp
          _ = x (p (π (p⁻¹ e)), ((k + 1 : ℕ) : Fin L)) := by rw [← hcomm]
          _ = x (π (p⁻¹ e), (k : Fin L)) := hp _
          _ = x (p⁻¹ e, (k : Fin L)) := h _
          _ = x (p (p⁻¹ e), ((k + 1 : ℕ) : Fin L)) := (hp _).symm
          _ = x (e, ((k + 1 : ℕ) : Fin L)) := by simp
    exact hstep.trans (ih hk_lt)

private lemma not_pi_invariant {E : Type} [Fintype E] [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (x : E × Fin L → Bool)
    (h0 : 1 ≤ outMass x (hit (layered σ π ∅)))
    (S : Finset (Fin L)) (hinv : ∀ v, x (layered σ π S v) = x v)
    (j : Fin L) : ¬ (∀ e, x (π e, j) = x (e, j)) := by
  intro hπj
  have hπ0 : ∀ e, x (π e, 0) = x (e, 0) := by
    have hj := (pi_invariant_iff_zero σ π S x hinv j.val j.isLt).mp
    simpa [Fin.cast_val_eq_self] using hj (by simpa [Fin.cast_val_eq_self] using hπj)
  have hπall (i : Fin L) : ∀ e, x (π e, i) = x (e, i) := by
    have hi := (pi_invariant_iff_zero σ π S x hinv i.val i.isLt).mpr hπ0
    simpa [Fin.cast_val_eq_self] using hi
  have hinv0 (v : E × Fin L) : x (layered σ π ∅ v) = x v := by
    rcases v with ⟨e, i⟩
    by_cases hi : i ∈ S
    · have hEq : layered σ π ∅ (e, i) = layered σ π S (π⁻¹ e, i) := by
        simp [layered, hi]
      rw [hEq, hinv]
      simpa using (hπall i (π⁻¹ e)).symm
    · have hEq : layered σ π ∅ (e, i) = layered σ π S (e, i) := by
        simp [layered, hi]
      rw [hEq, hinv]
  have hzero : outMass x (hit (layered σ π ∅)) = 0 := by
    rw [outMass_hit]
    refine sum_eq_zero fun u _ => ?_
    rw [hinv0 u]
    cases x u <;> simp
  linarith

private lemma exists_out_arc {E : Type} [Fintype E] [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (x : E × Fin L → Bool)
    (h0 : 1 ≤ outMass x (hit (layered σ π ∅)))
    (S : Finset (Fin L)) (hinv : ∀ v, x (layered σ π S v) = x v)
    (T : Finset (Fin L)) (j : Fin L)
    (hdiff : (j ∈ T ∧ j ∉ S) ∨ (j ∈ S ∧ j ∉ T)) :
    ∃ e : E, x (e, j) = true ∧ x (layered σ π T (e, j)) = false := by
  by_contra! hno
  rcases hdiff with ⟨hjT, hjS⟩ | ⟨hjS, hjT⟩
  · have hstep (e : E) : x (layered σ π T (e, j)) = x (π e, j) := by
      have hEq : layered σ π T (e, j) = layered σ π S (π e, j) := by
        simp [layered, hjT, hjS]
      rw [hEq, hinv]
    have hlt : outMass (fun e => x (e, j)) (hit (π : E → E)) < 1 := by
      rw [outMass_hit]
      have hz : (∑ e : E, if x (e, j) = true ∧ x (π e, j) = false then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        have he := hno e
        rw [hstep e] at he
        by_cases hxe : x (e, j) = true
        · simp [hxe, he hxe]
        · simp [hxe]
      rw [hz]
      norm_num
    have hπj := invariant_of_lt (π : E → E) π.bijective (fun e => x (e, j)) hlt
    exact not_pi_invariant σ π x h0 S hinv j hπj
  · have hstep (e : E) : x (layered σ π T (e, j)) = x (π⁻¹ e, j) := by
      have hEq : layered σ π T (e, j) = layered σ π S (π⁻¹ e, j) := by
        simp [layered, hjT, hjS]
      rw [hEq, hinv]
    have hlt : outMass (fun e => x (e, j)) (hit ⇑(π⁻¹)) < 1 := by
      rw [outMass_hit]
      have hz :
          (∑ e : E, if x (e, j) = true ∧ x (π⁻¹ e, j) = false then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        have he := hno e
        rw [hstep e] at he
        by_cases hxe : x (e, j) = true
        · simp [hxe, he hxe]
        · simp [hxe]
      rw [hz]
      norm_num
    have hinvj := invariant_of_lt ⇑(π⁻¹) π⁻¹.bijective (fun e => x (e, j)) hlt
    have hπj (e : E) : x (π e, j) = x (e, j) := by
      simpa using (hinvj (π e)).symm
    exact not_pi_invariant σ π x h0 S hinv j hπj

/--
A cut `x` has mass one or more on `∅` and mass less than one on `S`.
Then `x` has mass two or more on each different set `T` of equal size.
-/
theorem layer_distance {E : Type} [Fintype E] [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (x : E × Fin L → Bool)
    (h0 : 1 ≤ outMass x (hit (layered σ π ∅)))
    (S : Finset (Fin L)) (hS : outMass x (hit (layered σ π S)) < 1)
    (T : Finset (Fin L)) (hT : T.card = S.card) (hne : T ≠ S) :
    2 ≤ outMass x (hit (layered σ π T)) := by
  have hinv := invariant_of_lt (layered σ π S) (layered_bijective σ π S) x hS
  have hnot_sub₁ : ¬ T ⊆ S := fun hsub => hne (eq_of_subset_of_card_le hsub hT.ge)
  obtain ⟨j₁, hj₁T, hj₁S⟩ := not_subset.mp hnot_sub₁
  have hnot_sub₂ : ¬ S ⊆ T := fun hsub => hne.symm (eq_of_subset_of_card_le hsub hT.le)
  obtain ⟨j₂, hj₂S, hj₂T⟩ := not_subset.mp hnot_sub₂
  have hjne : j₁ ≠ j₂ := fun h => hj₂T (h ▸ hj₁T)
  obtain ⟨e₁, he₁⟩ := exists_out_arc σ π x h0 S hinv T j₁ (Or.inl ⟨hj₁T, hj₁S⟩)
  obtain ⟨e₂, he₂⟩ := exists_out_arc σ π x h0 S hinv T j₂ (Or.inr ⟨hj₂S, hj₂T⟩)
  have hpair : (e₁, j₁) ≠ (e₂, j₂) := fun h => hjne (congrArg Prod.snd h)
  rw [outMass_hit]
  let f : E × Fin L → ℝ := fun u =>
    if x u = true ∧ x (layered σ π T u) = false then (1 : ℝ) else 0
  have hle : ∑ u ∈ ({(e₁, j₁), (e₂, j₂)} : Finset (E × Fin L)), f u ≤ ∑ u, f u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
      dsimp [f]
      split <;> norm_num
  have htwo : ∑ u ∈ ({(e₁, j₁), (e₂, j₂)} : Finset (E × Fin L)), f u = 2 := by
    rw [sum_pair hpair]
    simp [f, he₁, he₂]
    norm_num
  exact htwo ▸ hle

#print axioms layer_distance

end DirectedGap
