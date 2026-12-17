import DirectedBase
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
This module proves a directed Euler theorem for a balanced graph with positive cut variation.
Equal in-degree and out-degree at each vertex give a local successor permutation on the arcs.
A transposition of two arcs with the same target combines two orbits until one cycle contains all arcs.
-/

namespace DirectedGap

/-- Each vertex has equal in-degree and out-degree when the flux is zero for all cuts. -/
private lemma card_in_eq_out {E V : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (hflux : ∀ x : V → Bool, flux g (fun _ => 1) x = 0) (v : V) :
    Fintype.card {e : E // (g e).2 = v} = Fintype.card {e : E // (g e).1 = v} := by
  have hv := hflux (fun u => decide (u = v))
  simp only [flux, Nat.cast_one, one_mul, decide_eq_true_eq, Finset.sum_sub_distrib,
    Finset.sum_boole] at hv
  rw [Fintype.card_subtype, Fintype.card_subtype]
  omega

/-- Zero flux for all cuts gives a successor permutation on the arcs. -/
private lemma exists_valid_perm {E V : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (hflux : ∀ x : V → Bool, flux g (fun _ => 1) x = 0) :
    ∃ τ : Equiv.Perm E, ∀ e, (g (τ e)).1 = (g e).2 := by
  let φ : ∀ v : V, {e : E // (g e).2 = v} ≃ {e : E // (g e).1 = v} :=
    fun v => Fintype.equivOfCardEq (card_in_eq_out g hflux v)
  let eIn : E ≃ Σ v : V, {e : E // (g e).2 = v} :=
    { toFun := fun e => ⟨(g e).2, ⟨e, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  let eOut : E ≃ Σ v : V, {e : E // (g e).1 = v} :=
    { toFun := fun e => ⟨(g e).1, ⟨e, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  refine ⟨(eIn.trans (Equiv.sigmaCongrRight φ)).trans eOut.symm, fun e => ?_⟩
  exact (φ (g e).2 ⟨e, rfl⟩).2

/-- A transposition of two arcs with the same target keeps the successor property. -/
private lemma valid_mul_swap {E V : Type} [DecidableEq E]
    (g : E → V × V) (τ : Equiv.Perm E) (hτ : ∀ e, (g (τ e)).1 = (g e).2)
    {e₁ e₂ : E} (htgt : (g e₁).2 = (g e₂).2) :
    ∀ e, (g ((τ * Equiv.swap e₁ e₂) e)).1 = (g e).2 := by
  intro e
  rw [Equiv.Perm.mul_apply, hτ]
  by_cases h1 : e = e₁
  · subst h1
    rw [Equiv.swap_apply_left, htgt.symm]
  · by_cases h2 : e = e₂
    · subst h2
      rw [Equiv.swap_apply_right, htgt]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Powers of `τ * Equiv.swap e₁ e₂` are equal to powers of `τ` until the first visit to `e₁` or `e₂`. -/
private lemma pow_mul_swap_eq {E : Type} [DecidableEq E]
    (τ : Equiv.Perm E) (e₁ e₂ a : E) :
    ∀ k : ℕ, (∀ j < k, (τ ^ j) a ≠ e₁ ∧ (τ ^ j) a ≠ e₂) →
      ((τ * Equiv.swap e₁ e₂) ^ k) a = (τ ^ k) a
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := pow_mul_swap_eq τ e₁ e₂ a k (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    have hne := hk k (Nat.lt_succ_self k)
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, pow_succ', Equiv.Perm.mul_apply]

/-- A transposition of two arcs from different cycles puts them in the same cycle. -/
private lemma sameCycle_mul_swap_right {E : Type} [Fintype E] [DecidableEq E]
    (τ : Equiv.Perm E) {e₁ e₂ : E} (hne : ¬ τ.SameCycle e₁ e₂) :
    (τ * Equiv.swap e₁ e₂).SameCycle e₁ e₂ := by
  classical
  have hsc : τ.SameCycle (τ e₂) e₂ := Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have hex : ∃ n : ℕ, (τ ^ n) (τ e₂) = e₂ := hsc.exists_nat_pow_eq
  let m := Nat.find hex
  have hm : (τ ^ m) (τ e₂) = e₂ := Nat.find_spec hex
  have hpow : ((τ * Equiv.swap e₁ e₂) ^ m) (τ e₂) = (τ ^ m) (τ e₂) := by
    refine pow_mul_swap_eq τ e₁ e₂ (τ e₂) m fun j hj => ⟨?_, Nat.find_min hex hj⟩
    intro heq
    apply hne
    have h21 : τ.SameCycle e₂ e₁ := by
      rw [← heq]
      exact Equiv.Perm.sameCycle_pow_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    exact h21.symm
  refine ⟨(m + 1 : ℕ), ?_⟩
  rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, hpow, hm]

/-- A transposition of two arcs from different cycles keeps the cycle of `e₁` in the new cycle. -/
private lemma sameCycle_mul_swap_of_sameCycle {E : Type} [Fintype E] [DecidableEq E]
    (τ : Equiv.Perm E) {e₁ e₂ e : E} (hne : ¬ τ.SameCycle e₁ e₂)
    (he : τ.SameCycle e₁ e) :
    (τ * Equiv.swap e₁ e₂).SameCycle e₁ e := by
  classical
  have hsc : τ.SameCycle (τ e₁) e := Equiv.Perm.sameCycle_apply_left.mpr he
  have hex : ∃ n : ℕ, (τ ^ n) (τ e₁) = e := hsc.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (τ ^ k) (τ e₁) = e := Nat.find_spec hex
  have hpow : ((τ * Equiv.swap e₁ e₂) ^ k) (τ e₁) = (τ ^ k) (τ e₁) := by
    refine pow_mul_swap_eq τ e₁ e₂ (τ e₁) k fun j hj => ⟨?_, ?_⟩
    · intro hj1
      have hmin : (τ ^ (k - (j + 1))) (τ e₁) ≠ e := Nat.find_min hex (by omega)
      apply hmin
      have hfix : (τ ^ (j + 1)) (τ e₁) = τ e₁ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hj1]
      calc (τ ^ (k - (j + 1))) (τ e₁)
          = (τ ^ (k - (j + 1))) ((τ ^ (j + 1)) (τ e₁)) := by rw [hfix]
        _ = (τ ^ (k - (j + 1) + (j + 1))) (τ e₁) := by rw [← Equiv.Perm.mul_apply, ← pow_add]
        _ = (τ ^ k) (τ e₁) := by rw [Nat.sub_add_cancel (by omega)]
        _ = e := hk
    · intro hj2
      apply hne
      rw [← hj2]
      exact Equiv.Perm.sameCycle_pow_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
  have h2e : (τ * Equiv.swap e₁ e₂).SameCycle e₂ e := by
    refine ⟨(k + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, hpow, hk]
  exact (sameCycle_mul_swap_right τ hne).trans h2e

/-- If one cycle does not contain all arcs, two arcs from different cycles have the same target vertex. -/
private lemma exists_shared_target_of_not_sameCycle {E V : Type} [Fintype E]
    (g : E → V × V) (hcut : ∀ x : V → Bool, (∃ u v, x u ≠ x v) → 2 ≤ variation g (fun _ => 1) x)
    (τ : Equiv.Perm E) (hτ : ∀ e, (g (τ e)).1 = (g e).2)
    {e₀ f : E} (hf : ¬ τ.SameCycle e₀ f) :
    ∃ e₁ e₂ : E, τ.SameCycle e₀ e₁ ∧ ¬ τ.SameCycle e₀ e₂ ∧ (g e₁).2 = (g e₂).2 := by
  classical
  by_contra hnone
  push_neg at hnone
  let x : V → Bool := fun v => decide (∃ e : E, τ.SameCycle e₀ e ∧ (g e).2 = v)
  have hx_in : ∀ e : E, τ.SameCycle e₀ e → x (g e).2 = true := fun e he => by
    simp only [x, decide_eq_true_eq]
    exact ⟨e, he, rfl⟩
  have hx_out : ∀ e : E, ¬ τ.SameCycle e₀ e → x (g e).2 = false := fun e he => by
    simp only [x, decide_eq_false_iff_not, not_exists, not_and]
    intro e₁ he₁
    exact hnone e₁ e he₁ he
  have hnonconst : ∃ u v, x u ≠ x v := by
    refine ⟨(g e₀).2, (g f).2, ?_⟩
    rw [hx_in e₀ Equiv.Perm.SameCycle.rfl, hx_out f hf]
    decide
  have hvar : variation g (fun _ => 1) x = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hsrc : (g e).1 = (g (τ⁻¹ e)).2 := by
      have := hτ (τ⁻¹ e)
      simpa using this
    have heq : x (g e).1 = x (g e).2 := by
      rw [hsrc]
      by_cases he : τ.SameCycle e₀ e
      · rw [hx_in (τ⁻¹ e) (Equiv.Perm.sameCycle_inv_apply_right.mpr he), hx_in e he]
      · rw [hx_out (τ⁻¹ e) (fun h => he (Equiv.Perm.sameCycle_inv_apply_right.mp h)), hx_out e he]
    simp [heq]
  have h2 := hcut x hnonconst
  omega

/-- Transpositions give a valid successor permutation with one cycle. -/
private lemma exists_single_cycle_valid_perm {E V : Type} [Fintype E]
    (g : E → V × V) (hcut : ∀ x : V → Bool, (∃ u v, x u ≠ x v) → 2 ≤ variation g (fun _ => 1) x)
    (e₀ : E) :
    ∀ n : ℕ, ∀ τ : Equiv.Perm E, (∀ e, (g (τ e)).1 = (g e).2) →
      (letI := Classical.decPred (τ.SameCycle e₀)
       Fintype.card E - (Finset.univ.filter (τ.SameCycle e₀)).card ≤ n) →
      ∃ σ : Equiv.Perm E, (∀ e, (g (σ e)).1 = (g e).2) ∧ ∀ e, σ.SameCycle e₀ e := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro τ hτ hrem
    classical
    by_cases hall : ∀ e, τ.SameCycle e₀ e
    · exact ⟨τ, hτ, hall⟩
    · push_neg at hall
      obtain ⟨f, hf⟩ := hall
      obtain ⟨e₁, e₂, he₁, he₂, htgt⟩ :=
        exists_shared_target_of_not_sameCycle g hcut τ hτ hf
      have hne : ¬ τ.SameCycle e₁ e₂ := fun h => he₂ (he₁.trans h)
      let τ' := τ * Equiv.swap e₁ e₂
      have hτ' : ∀ e, (g (τ' e)).1 = (g e).2 := valid_mul_swap g τ hτ htgt
      have he₁0 : τ'.SameCycle e₁ e₀ := sameCycle_mul_swap_of_sameCycle τ hne he₁.symm
      have hsub :
          Finset.univ.filter (τ.SameCycle e₀) ⊂ Finset.univ.filter (τ'.SameCycle e₀) := by
        refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact he₁0.symm.trans (sameCycle_mul_swap_of_sameCycle τ hne (he₁.symm.trans he))
        · refine ⟨e₂, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact he₁0.symm.trans (sameCycle_mul_swap_right τ hne)
          · simp [he₂]
      have hlt :
          (Finset.univ.filter (τ.SameCycle e₀)).card <
            (Finset.univ.filter (τ'.SameCycle e₀)).card := Finset.card_lt_card hsub
      have hle : (Finset.univ.filter (τ'.SameCycle e₀)).card ≤ Fintype.card E :=
        Finset.card_le_univ _
      have hrem' : Fintype.card E - (Finset.univ.filter (τ.SameCycle e₀)).card ≤ n := by
        convert hrem
      exact ih (Fintype.card E - (Finset.univ.filter (τ'.SameCycle e₀)).card) (by omega)
        τ' hτ' (by convert le_rfl)

/-- A spanning directed graph with unit weights has an Euler successor permutation with one cycle. -/
theorem directed_euler {E V : Type} [Fintype E] [Fintype V] [Nonempty E]
    (g : E → V × V) (h : Spanning g (fun _ => 1)) :
    ∃ τ : Equiv.Perm E, (∀ e, (g (τ e)).1 = (g e).2) ∧
      ∀ x : E → Bool, (∀ e, x (τ e) = x e) → ∀ e f, x e = x f := by
  classical
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨τ₀, hτ₀⟩ := exists_valid_perm g h.1
  obtain ⟨τ, hτ, hcyc⟩ :=
    exists_single_cycle_valid_perm g h.2 e₀ (Fintype.card E) τ₀ hτ₀ (Nat.sub_le _ _)
  refine ⟨τ, hτ, fun x hx => ?_⟩
  have hpow : ∀ n : ℕ, x ((τ ^ n) e₀) = x e₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hx, ih]
  have hconst : ∀ e : E, x e = x e₀ := fun e => by
    obtain ⟨n, hn⟩ := (hcyc e).exists_nat_pow_eq
    rw [← hn, hpow n]
  intro e f
  rw [hconst e, hconst f]

#print axioms directed_euler

end DirectedGap
