import LegStates

/-!
# Port weights and path prices on a tight leg

A subtour point has tight suffix cuts along an injective leg `p : W → V`.
The external weight at `⊥` is equal to `1`.
The sum of the external weights on `W \ {⊥}` is equal to `1`.
The path distribution keeps the internal cost and the external weights.
For each positive endpoint, select a cheapest path to that endpoint.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- Give the total weight of edges from `p w` to vertices in the complement of the image of `p`. -/
def exterior {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (x : V → V → ℝ) (p : W → V) (w : W) : ℝ :=
  ∑ q ∈ (Finset.univ.image p)ᶜ, x (p w) q

/-- Show that a tight leg with two or more vertices has external weight `1` at `⊥`.
The sum of the external weights on the other vertices is equal to `1`. -/
theorem port_exterior {W V : Type} [Fintype W] [LinearOrder W] [OrderTop W] [OrderBot W]
    [Nontrivial W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2) :
    exterior x p ⊥ = 1 ∧ (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 1 := by
  let S : Finset V := Finset.univ.image p
  have hrow (w : W) : exterior x p w + ∑ u : W, x (p w) (p u) = 2 := by
    have hsplit := Finset.sum_add_sum_compl S (fun q => x (p w) q)
    rw [hx.row_sum (p w), Finset.sum_image (fun _ _ _ _ h => hp h)] at hsplit
    simpa [exterior, S, add_comm] using hsplit
  have hbt : (⊥ : W) ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne W
    have ha : a = ⊥ := le_antisymm (le_top.trans_eq h.symm) bot_le
    have hb : b = ⊥ := le_antisymm (le_top.trans_eq h.symm) bot_le
    exact hab (ha.trans hb.symm)
  have hbot_in : ∑ v : W, x (p ⊥) (p v) = 1 := by
    rw [← leg_outgoing hx p hp ht ⊥ hbt]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = ⊥
    · subst hv
      simp [hx.diag_zero]
    · simp [lt_of_le_of_ne bot_le (Ne.symm hv)]
  have hbot : exterior x p ⊥ = 1 := by
    linarith [hrow ⊥, hbot_in]
  have hfilt : (Finset.univ.filter fun t : W => (⊥ : W) ≤ t) = Finset.univ := by
    ext t
    simp
  have hcut : FractionalCuts.cutWeight x S = 2 := by
    simpa [S, hfilt] using ht ⊥
  have hsum : ∑ w : W, exterior x p w = 2 := by
    rw [← hcut]
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight exterior
    rw [Finset.sum_image (fun _ _ _ _ h => hp h)]
  have hrest : (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 1 := by
    have hsplit :=
      Finset.add_sum_erase Finset.univ (fun w => exterior x p w) (Finset.mem_univ (⊥ : W))
    linarith
  exact ⟨hbot, hrest⟩

/-- Give port prices `d` with `d ⊥ = 0` for a tight leg with two or more vertices.
Each vertex `w ≠ ⊥` with external weight more than `0` gets one connected parity path from `⊥` to `w`.
The cost of that path is not more than `d w`.
The weighted sum of `d` on `W \ {⊥}` is not more than the internal fractional cost. -/
theorem port_path_price {W V : Type} [Fintype W] [LinearOrder W] [OrderTop W] [OrderBot W]
    [Nontrivial W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2)
    {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0) :
    exterior x p ⊥ = 1 ∧
    (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w) = 1 ∧
    ∃ (d : W → ℝ) (σ : W → Equiv.Perm (Option W)),
      d ⊥ = 0 ∧
      (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w * d w) ≤
        (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) ∧
      ∀ w : W, w ≠ ⊥ → 0 < exterior x p w →
        (∀ f : W → ZMod 2, (∑ u : W, (f u + f (legStep (σ w) u))) = f ⊥ + f w) ∧
        (∀ f : W → Bool, (∀ u : W, f u = f (legStep (σ w) u)) → ∀ a b : W, f a = f b) ∧
        (∑ u : W, c (p u) (p (legStep (σ w) u))) ≤ d w := by
  classical
  obtain ⟨hbot, hrest⟩ := port_exterior hx p hp ht
  have hext_nonneg (w : W) : 0 ≤ exterior x p w :=
    Finset.sum_nonneg fun _ _ => hx.nonneg _ _
  let l : W → ℝ := fun v => if v = ⊥ then 1 else 0
  let r : W → ℝ := fun v => if v = ⊥ then 0 else exterior x p v
  have hl : ∀ v, 0 ≤ l v := by
    intro v
    dsimp only [l]
    split_ifs <;> norm_num
  have hr : ∀ v, 0 ≤ r v := by
    intro v
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact hext_nonneg v
  have hl1 : ∑ v : W, l v = 1 := by
    simp [l]
  have hr1 : ∑ v : W, r v = 1 := by
    rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ (⊥ : W))]
    simp only [r, ↓reduceIte, zero_add]
    rw [← hrest]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp [(Finset.mem_erase.mp hw).1]
  have hext : ∀ v : W, l v + r v + (∑ u : W, x (p v) (p u)) = 2 := by
    intro v
    have hlr : l v + r v = exterior x p v := by
      by_cases hv : v = ⊥
      · subst hv
        simp [l, r, hbot]
      · simp [l, r, hv]
    rw [hlr]
    have hsplit := Finset.sum_add_sum_compl (Finset.univ.image p) (fun q => x (p v) q)
    rw [hx.row_sum (p v), Finset.sum_image (fun _ _ _ _ h => hp h)] at hsplit
    simpa [exterior, add_comm] using hsplit
  obtain ⟨μ, hμ0, -, hμinc, hμl, -, hμcost, hμr⟩ :=
    leg_states (Y := Unit) hx p hp ht l r hl hr hl1 hr1 hext
      (fun u _ => r u) (fun u _ => hr u) (fun _ => by simp)
  let ν : Equiv.Perm (Option W) → ℝ := fun τ => μ (τ, ())
  let R : Equiv.Perm (Option W) → W := fun τ => (τ (some ⊤)).getD ⊤
  let cost : Equiv.Perm (Option W) → ℝ := fun τ => ∑ u : W, c (p u) (p (legStep τ u))
  have hν0 (τ : Equiv.Perm (Option W)) : 0 ≤ ν τ := hμ0 (τ, ())
  have hνinc (τ : Equiv.Perm (Option W)) (hτ : 0 < ν τ) :
      ∀ u : W, u ≠ ⊤ → u < (τ (some u)).getD ⊤ := hμinc (τ, ()) hτ
  have hνl (v : W) :
      (∑ τ : Equiv.Perm (Option W), if (τ none).getD ⊤ = v then ν τ else 0) = l v := by
    simpa [ν, Fintype.sum_prod_type] using hμl v
  have hνbot (τ : Equiv.Perm (Option W)) (hτ : 0 < ν τ) : (τ none).getD ⊤ = ⊥ := by
    by_contra hne
    have hzero :
        (∑ π : Equiv.Perm (Option W),
          if (π none).getD ⊤ = (τ none).getD ⊤ then ν π else 0) = 0 := by
      rw [hνl ((τ none).getD ⊤)]
      simp [l, hne]
    have hle :
        ν τ ≤ ∑ π : Equiv.Perm (Option W),
          if (π none).getD ⊤ = (τ none).getD ⊤ then ν π else 0 := by
      simpa using Finset.single_le_sum
        (f := fun π : Equiv.Perm (Option W) =>
          if (π none).getD ⊤ = (τ none).getD ⊤ then ν π else 0)
        (fun π _ => by dsimp only; split_ifs <;> [exact hν0 π; exact le_rfl])
        (Finset.mem_univ τ)
    linarith
  have hνr (w : W) :
      (∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ) = r w := by
    have h1 := hμr (fun u _ => if u = w then (1 : ℝ) else 0)
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero] at h1
    simpa [ν, R, Finset.sum_filter] using h1
  have hνcost :
      (∑ τ : Equiv.Perm (Option W), ν τ * cost τ) =
        (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) := by
    have h1 := hμcost (fun u v => c (p u) (p v)) (fun u v => hc (p u) (p v)) (fun u => h0 (p u))
    simpa [ν, cost, Fintype.sum_prod_type] using h1
  let F : W → Finset (Equiv.Perm (Option W)) := fun w =>
    Finset.univ.filter (fun τ => 0 < ν τ ∧ R τ = w)
  have hFne (w : W) (hw : w ≠ ⊥) (hpos : 0 < exterior x p w) : (F w).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : (∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hnot : ¬ (0 < ν τ) := fun hlt => by
        have hmem : τ ∈ F w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hlt, (Finset.mem_filter.mp hτ).2⟩
        rw [hemp] at hmem
        exact Finset.not_mem_empty τ hmem
      exact le_antisymm (not_lt.mp hnot) (hν0 τ)
    rw [hνr w] at hzero
    simp [r, hw] at hzero
    linarith
  let σ : W → Equiv.Perm (Option W) := fun w =>
    if h : w ≠ ⊥ ∧ 0 < exterior x p w then
      Classical.choose (Finset.exists_min_image (F w) cost (hFne w h.1 h.2))
    else 1
  let d : W → ℝ := fun w =>
    if w ≠ ⊥ ∧ 0 < exterior x p w then cost (σ w) else 0
  have hσ_spec (w : W) (hw : w ≠ ⊥) (hpos : 0 < exterior x p w) :
      σ w ∈ F w ∧ ∀ τ ∈ F w, cost (σ w) ≤ cost τ := by
    have h : w ≠ ⊥ ∧ 0 < exterior x p w := ⟨hw, hpos⟩
    simpa [σ, h] using Classical.choose_spec (Finset.exists_min_image (F w) cost (hFne w hw hpos))
  refine ⟨hbot, hrest, d, σ, ?_, ?_, ?_⟩
  · simp [d]
  · have hfiber (w : W) :
        (if w = ⊥ then 0 else exterior x p w * d w) ≤
          ∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ * cost τ := by
      by_cases hw : w = ⊥
      · subst hw
        have hzero : ∀ τ ∈ Finset.univ.filter (fun τ => R τ = ⊥), ν τ = 0 := by
          have hsum0 : (∑ τ ∈ Finset.univ.filter (fun τ => R τ = ⊥), ν τ) = 0 := by
            simpa [r] using hνr ⊥
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hν0 τ)).mp hsum0
        rw [if_pos rfl, Finset.sum_eq_zero fun τ hτ => by rw [hzero τ hτ, zero_mul]]
      · by_cases hpos : 0 < exterior x p w
        · rw [if_neg hw]
          have hdw : d w = cost (σ w) := by simp [d, hw, hpos]
          have hmin := (hσ_spec w hw hpos).2
          calc
            exterior x p w * d w = r w * d w := by simp [r, hw]
            _ = (∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ) * d w := by rw [hνr w]
            _ = ∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ * d w := Finset.sum_mul _ _ _
            _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ * cost τ := by
              refine Finset.sum_le_sum fun τ hτ => ?_
              by_cases hτpos : 0 < ν τ
              · have hmem : τ ∈ F w :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτpos, (Finset.mem_filter.mp hτ).2⟩
                rw [hdw]
                exact mul_le_mul_of_nonneg_left (hmin τ hmem) (hν0 τ)
              · have hτ0 : ν τ = 0 := le_antisymm (not_lt.mp hτpos) (hν0 τ)
                simp [hτ0]
        · have he0 : exterior x p w = 0 := le_antisymm (not_lt.mp hpos) (hext_nonneg w)
          have hzero : ∀ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ = 0 := by
            have hsum0 : (∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ) = 0 := by
              simpa [r, hw, he0] using hνr w
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hν0 τ)).mp hsum0
          rw [if_neg hw, he0, zero_mul,
            Finset.sum_eq_zero fun τ hτ => by rw [hzero τ hτ, zero_mul]]
    calc
      (∑ w ∈ Finset.univ.erase (⊥ : W), exterior x p w * d w) =
          ∑ w : W, if w = ⊥ then 0 else exterior x p w * d w := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun w => if w = ⊥ then 0 else exterior x p w * d w) (Finset.mem_univ (⊥ : W))]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [(Finset.mem_erase.mp hw).1]
      _ ≤ ∑ w : W, ∑ τ ∈ Finset.univ.filter (fun τ => R τ = w), ν τ * cost τ :=
        Finset.sum_le_sum fun w _ => hfiber w
      _ = ∑ τ : Equiv.Perm (Option W), ν τ * cost τ :=
        Finset.sum_fiberwise Finset.univ R (fun τ => ν τ * cost τ)
      _ = (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, c (p u) (p v) * x (p u) (p v) := hνcost
  · intro w hw hpos
    have hmem : σ w ∈ F w := (hσ_spec w hw hpos).1
    obtain ⟨hνpos, hRw⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨?_, ?_, ?_⟩
    · intro f
      dsimp only [R] at hRw
      rw [leg_parity (σ w) f, hνbot (σ w) hνpos, hRw]
    · exact leg_connected (σ w) (hνinc (σ w) hνpos)
    · simp [d, hw, hpos, cost]

#print axioms port_exterior
#print axioms port_path_price

end TightChain
