import PortPathPrice

/-!
# Rational weight change on a tight leg

A subtour point has tight suffix cuts along an injective leg `p : W → V`.
A signed function `r'` has sum `2` and equals `exterior x p` at `⊥`.
Also, `r'` is `0` at each vertex where `exterior x p` is `0`.
If `W` has one vertex, the zero matrix gives the result.

If `W` has two or more vertices, subtract one unit at `⊥`.
For each right endpoint with positive weight, select one supported permutation and give the new weight to it.
The upper triangle of this assignment gives a symmetric matrix `y`.
If `q * r'` has integer values, then `q * y` has integer values.
-/

namespace TightChain

open Finset FractionalCuts
open scoped BigOperators

section LegRetune

/-- Change the right marginal of a leg flow to a signed function `r'` with sum `1`.
The left marginal `l` is at one vertex `a`, and `r' v = 0` where `r v = 0`.
Then an upper flow `y` keeps the zeros of `x` and keeps each upper row sum equal to `1`.
At each vertex `v`, `l v + r' v` plus the upper column sum of `y` is `2` if `v = ⊤` and `1` if `v ≠ ⊤`.
For each natural number `q`, if `q * r'` has integer values, then `q * y` has integer values. -/
theorem leg_retune {W : Type} [Fintype W] [LinearOrder W] [OrderTop W]
    (l r : W → ℝ) (x : W → W → ℝ)
    (hl : ∀ v, 0 ≤ l v) (hr : ∀ v, 0 ≤ r v) (hx : ∀ u v, 0 ≤ x u v)
    (hl1 : ∑ v, l v = 1) (hr1 : ∑ v, r v = 1)
    (hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x u v else 0) = 1)
    (hin : ∀ v : W, l v + r v + (∑ u, if u < v then x u v else 0) = if v = ⊤ then 2 else 1)
    (a : W) (hlA : ∀ v, l v = if v = a then 1 else 0)
    (r' : W → ℝ) (hr'1 : ∑ v, r' v = 1) (hr'supp : ∀ v, r v = 0 → r' v = 0) :
    ∃ y : W → W → ℝ,
      (∀ u v, x u v = 0 → y u v = 0) ∧
      (∀ u : W, u ≠ ⊤ → (∑ v, if u < v then y u v else 0) = 1) ∧
      (∀ v : W, l v + r' v + (∑ u, if u < v then y u v else 0) = if v = ⊤ then 2 else 1) ∧
      (∀ q : ℕ, (∀ v, ∃ n : ℤ, (q : ℝ) * r' v = n) → ∀ u v, ∃ n : ℤ, (q : ℝ) * y u v = n) := by
  classical
  obtain ⟨μ, hμ0, _hμ1, hμinc, hμl, hμr, hμedge⟩ :=
    leg_assignment l r x hl hr hx hl1 hr1 hout hin
  let R : Equiv.Perm (Option W) → W := fun σ => (σ (some ⊤)).getD ⊤
  have hex (w : W) (hw : r w ≠ 0) : ∃ τ : Equiv.Perm (Option W), R τ = w ∧ 0 < μ τ := by
    have hsum : (∑ τ : Equiv.Perm (Option W), if R τ = w then μ τ else 0) ≠ 0 := by
      rw [hμr w]
      exact hw
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    by_cases hR : R τ = w
    · simp only [hR, ↓reduceIte] at hτ
      exact ⟨τ, hR, lt_of_le_of_ne (hμ0 τ) (Ne.symm hτ)⟩
    · simp [hR] at hτ
  let π : W → Equiv.Perm (Option W) := fun w =>
    if hw : r w ≠ 0 then Classical.choose (hex w hw) else Equiv.refl (Option W)
  have hπR (w : W) (hw : r w ≠ 0) : R (π w) = w := by
    dsimp only [π]
    rw [dif_pos hw]
    exact (Classical.choose_spec (hex w hw)).1
  have hπpos (w : W) (hw : r w ≠ 0) : 0 < μ (π w) := by
    dsimp only [π]
    rw [dif_pos hw]
    exact (Classical.choose_spec (hex w hw)).2
  let μ' : Equiv.Perm (Option W) → ℝ := fun σ =>
    if r (R σ) ≠ 0 ∧ σ = π (R σ) then r' (R σ) else 0
  have hμ'_zero (σ : Equiv.Perm (Option W)) (h0 : μ σ = 0) : μ' σ = 0 := by
    by_cases h : r (R σ) ≠ 0 ∧ σ = π (R σ)
    · have hpos : 0 < μ σ := h.2 ▸ hπpos (R σ) h.1
      linarith
    · simp [μ', h]
  let y : W → W → ℝ := fun u v =>
    if u < v then ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 else 0
  have hμ'r (v : W) :
      (∑ σ : Equiv.Perm (Option W), if R σ = v then μ' σ else 0) = r' v := by
    by_cases hrv : r v = 0
    · rw [hr'supp v hrv]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hR : R σ = v
      · simp [μ', hR, hrv]
      · simp [hR]
    · calc
        (∑ σ : Equiv.Perm (Option W), if R σ = v then μ' σ else 0) =
            ∑ σ : Equiv.Perm (Option W), if σ = π v then r' v else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : σ = π v
          · subst hσ
            simp [μ', hπR v hrv, hrv]
          · by_cases hR : R σ = v
            · simp [μ', hR, hσ]
            · simp [hR, hσ]
        _ = r' v := by simp
  have hμ'1 : ∑ σ : Equiv.Perm (Option W), μ' σ = 1 := by
    rw [← Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Option W))) R μ']
    calc
      ∑ v : W, ∑ σ ∈ univ.filter (fun σ => R σ = v), μ' σ = ∑ v : W, r' v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]
        exact hμ'r v
      _ = 1 := hr'1
  have hμnone (σ : Equiv.Perm (Option W)) (h : (σ none).getD ⊤ ≠ a) : μ σ = 0 := by
    have hle : μ σ ≤ l ((σ none).getD ⊤) := by
      rw [← hμl ((σ none).getD ⊤)]
      simpa using Finset.single_le_sum
        (f := fun τ : Equiv.Perm (Option W) =>
          if (τ none).getD ⊤ = (σ none).getD ⊤ then μ τ else 0)
        (fun τ _ => by dsimp only; split_ifs <;> [exact hμ0 τ; exact le_rfl])
        (Finset.mem_univ σ)
    have hl0 : l ((σ none).getD ⊤) = 0 := by simp [hlA, h]
    linarith [hμ0 σ]
  have hμ'l (v : W) :
      (∑ σ : Equiv.Perm (Option W), if (σ none).getD ⊤ = v then μ' σ else 0) = l v := by
    rw [hlA v]
    by_cases hva : v = a
    · subst hva
      simp only [↓reduceIte]
      calc
        (∑ σ : Equiv.Perm (Option W), if (σ none).getD ⊤ = v then μ' σ else 0) =
            ∑ σ : Equiv.Perm (Option W), μ' σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : (σ none).getD ⊤ = v
          · simp [hσ]
          · simp [hσ, hμ'_zero σ (hμnone σ hσ)]
        _ = 1 := hμ'1
    · simp only [hva, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : (σ none).getD ⊤ = v
      · have hne : (σ none).getD ⊤ ≠ a := by rw [hσ]; exact hva
        simp [hσ, hμ'_zero σ (hμnone σ hne)]
      · simp [hσ]
  have hy_eq (u v : W) (hu : u ≠ ⊤) :
      (if u < v then y u v else 0) =
        ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
    by_cases huv : u < v
    · simp [y, huv]
    · simp only [huv, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : (σ (some u)).getD ⊤ = v
      · have hμzero : μ σ = 0 := by
          rcases eq_or_lt_of_le (hμ0 σ) with h0 | hpos
          · exact h0.symm
          · exact False.elim (huv (hσ ▸ hμinc σ hpos u hu))
        simp [hσ, hμ'_zero σ hμzero]
      · simp [hσ]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro u v hzero
    by_cases huv : u < v
    · have hu : u ≠ ⊤ := ne_of_lt (lt_of_lt_of_le huv le_top)
      simp only [y, huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : (σ (some u)).getD ⊤ = v
      · have hle : μ σ ≤ x u v := by
          have hsum := hμedge u v hu
          simp only [huv, ↓reduceIte] at hsum
          rw [← hsum]
          simpa [hσ] using Finset.single_le_sum
            (f := fun τ : Equiv.Perm (Option W) =>
              if (τ (some u)).getD ⊤ = v then μ τ else 0)
            (fun τ _ => by dsimp only; split_ifs <;> [exact hμ0 τ; exact le_rfl])
            (Finset.mem_univ σ)
        have hμzero : μ σ = 0 := by linarith [hμ0 σ]
        simp [hσ, hμ'_zero σ hμzero]
      · simp [hσ]
    · simp [y, huv]
  · intro u hu
    calc
      (∑ v : W, if u < v then y u v else 0) =
          ∑ v : W, ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
        refine Finset.sum_congr rfl fun v _ => hy_eq u v hu
      _ = ∑ σ : Equiv.Perm (Option W), ∑ v : W, if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm (Option W), μ' σ := by
        refine Finset.sum_congr rfl fun σ _ => by simp
      _ = 1 := hμ'1
  · intro v
    have hsome :
        r' v + (∑ u : W, if u < v then y u v else 0) =
          ∑ u : W, ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
      have hpoint (u : W) :
          (if u = ⊤ then r' v else 0) + (if u < v then y u v else 0) =
            ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
        by_cases hu : u = ⊤
        · subst hu
          simp [R, hμ'r v]
        · simp [hu, hy_eq u v hu]
      calc
        r' v + (∑ u : W, if u < v then y u v else 0) =
            (∑ u : W, if u = ⊤ then r' v else 0) + (∑ u : W, if u < v then y u v else 0) := by
          simp
        _ = ∑ u : W, ((if u = ⊤ then r' v else 0) + (if u < v then y u v else 0)) := by
          rw [Finset.sum_add_distrib]
        _ = ∑ u : W, ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
          refine Finset.sum_congr rfl fun u _ => hpoint u
    have hcol (σ : Equiv.Perm (Option W)) :
        (∑ b : Option W, if (σ b).getD ⊤ = v then μ' σ else 0) =
          (if v = ⊤ then (2 : ℝ) else 1) * μ' σ := by
      rw [Equiv.sum_comp σ (fun c : Option W => if c.getD ⊤ = v then μ' σ else 0)]
      rw [Fintype.sum_option]
      simp only [Option.getD_none, Option.getD_some, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      by_cases hv : v = ⊤
      · subst hv
        simp only [↓reduceIte]
        ring
      · simp [Ne.symm hv, hv]
    calc
      l v + r' v + (∑ u : W, if u < v then y u v else 0) =
          l v + (r' v + (∑ u : W, if u < v then y u v else 0)) := by ring
      _ = (∑ σ : Equiv.Perm (Option W), if (σ none).getD ⊤ = v then μ' σ else 0) +
            ∑ u : W, ∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then μ' σ else 0 := by
        rw [hμ'l v, hsome]
      _ = ∑ b : Option W, ∑ σ : Equiv.Perm (Option W), if (σ b).getD ⊤ = v then μ' σ else 0 := by
        rw [Fintype.sum_option]
      _ = ∑ σ : Equiv.Perm (Option W), ∑ b : Option W, if (σ b).getD ⊤ = v then μ' σ else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm (Option W), (if v = ⊤ then (2 : ℝ) else 1) * μ' σ := by
        refine Finset.sum_congr rfl fun σ _ => hcol σ
      _ = (if v = ⊤ then (2 : ℝ) else 1) * ∑ σ : Equiv.Perm (Option W), μ' σ := by
        rw [← Finset.mul_sum]
      _ = if v = ⊤ then 2 else 1 := by
        rw [hμ'1, mul_one]
  · intro q hq u v
    let c : W → ℤ := fun w => Classical.choose (hq w)
    have hc (w : W) : (q : ℝ) * r' w = c w := Classical.choose_spec (hq w)
    let m : Equiv.Perm (Option W) → ℤ := fun σ =>
      if r (R σ) ≠ 0 ∧ σ = π (R σ) then c (R σ) else 0
    have hm (σ : Equiv.Perm (Option W)) : (q : ℝ) * μ' σ = m σ := by
      dsimp only [μ', m]
      split_ifs
      · exact hc (R σ)
      · simp
    by_cases huv : u < v
    · refine ⟨∑ σ : Equiv.Perm (Option W), if (σ (some u)).getD ⊤ = v then m σ else 0, ?_⟩
      simp only [y, huv, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : (σ (some u)).getD ⊤ = v
      · simp [hσ, hm σ]
      · simp [hσ]
    · exact ⟨0, by simp [y, huv]⟩

end LegRetune

#print axioms leg_retune

section LegChange

/-- Change the external weights of a tight leg to a signed function `r'` with sum `2`.
The function `r'` equals `exterior x p` at `⊥` and is `0` where `exterior x p` is `0`.
Then a symmetric matrix `y` has zero diagonal and keeps the zeros of `x` along `p`.
Each non-top vertex has upper row sum `1`, and each vertex has row sum plus `r'` equal to `2`.
For each natural number `q`, if `q * r'` has integer values, then `q * y` has integer values. -/
theorem leg_change {W V : Type} [Fintype W] [LinearOrder W] [OrderBot W] [OrderTop W]
    [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, cutWeight x ((univ.filter fun t => w ≤ t).image p) = 2)
    (r' : W → ℝ) (hrsum : ∑ u, r' u = 2) (hrbot : r' ⊥ = exterior x p ⊥)
    (hrz : ∀ u, exterior x p u = 0 → r' u = 0) :
    ∃ y : W → W → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ u, y u u = 0) ∧
      (∀ u v, x (p u) (p v) = 0 → y u v = 0) ∧
      (∀ u, u ≠ ⊤ → (∑ v, if u < v then y u v else 0) = 1) ∧
      (∀ u, (∑ v, y u v) + r' u = 2) ∧
      (∀ q : ℕ, (∀ v, ∃ n : ℤ, (q : ℝ) * r' v = n) → ∀ u v, ∃ n : ℤ, (q : ℝ) * y u v = n) := by
  by_cases hnt : Nontrivial W
  · haveI : Nontrivial W := hnt
    obtain ⟨hbot, hrest⟩ := port_exterior hx p hp ht
    have hext_nonneg (w : W) : 0 ≤ exterior x p w :=
      Finset.sum_nonneg fun _ _ => hx.nonneg _ _
    have hext_sum : ∑ w : W, exterior x p w = 2 := by
      have hsplit :=
        Finset.add_sum_erase Finset.univ (fun w => exterior x p w) (Finset.mem_univ (⊥ : W))
      linarith
    let l : W → ℝ := fun v => if v = ⊥ then 1 else 0
    let r : W → ℝ := fun v => exterior x p v - l v
    let r'' : W → ℝ := fun v => r' v - l v
    have hl : ∀ v, 0 ≤ l v := by
      intro v
      dsimp only [l]
      split_ifs <;> norm_num
    have hr : ∀ v, 0 ≤ r v := by
      intro v
      by_cases hv : v = ⊥
      · subst hv
        simp [r, l, hbot]
      · simp [r, l, hv, hext_nonneg v]
    have hl1 : ∑ v : W, l v = 1 := by
      simp [l]
    have hr1 : ∑ v : W, r v = 1 := by
      calc
        ∑ v : W, r v = (∑ v : W, exterior x p v) - ∑ v : W, l v := Finset.sum_sub_distrib
        _ = 2 - 1 := by rw [hext_sum, hl1]
        _ = 1 := by norm_num
    have hext : ∀ v : W, l v + r v + (∑ u : W, x (p v) (p u)) = 2 := by
      intro v
      have hlr : l v + r v = exterior x p v := by
        dsimp only [r]
        ring
      rw [hlr]
      have hsplit := Finset.sum_add_sum_compl (Finset.univ.image p) (fun q => x (p v) q)
      rw [hx.row_sum (p v), Finset.sum_image (fun _ _ _ _ h => hp h)] at hsplit
      simpa [exterior, add_comm] using hsplit
    have hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x (p u) (p v) else 0) = 1 :=
      leg_outgoing hx p hp ht
    have hin :
        ∀ v : W, l v + r v + (∑ u, if u < v then x (p u) (p v) else 0) =
          if v = ⊤ then 2 else 1 :=
      leg_incoming hx p hp ht l r hext
    have hr''1 : ∑ v : W, r'' v = 1 := by
      calc
        ∑ v : W, r'' v = (∑ v : W, r' v) - ∑ v : W, l v := Finset.sum_sub_distrib
        _ = 2 - 1 := by rw [hrsum, hl1]
        _ = 1 := by norm_num
    have hr''supp : ∀ v : W, r v = 0 → r'' v = 0 := by
      intro v hrv
      by_cases hv : v = ⊥
      · subst hv
        simp [r'', l, hrbot, hbot]
      · have he0 : exterior x p v = 0 := by
          simpa [r, l, hv] using hrv
        simp [r'', l, hv, hrz v he0]
    obtain ⟨z, hz_zero, hz_out, hz_in, hz_int⟩ :=
      leg_retune l r (fun u v => x (p u) (p v)) hl hr (fun u v => hx.nonneg (p u) (p v))
        hl1 hr1 hout hin ⊥ (fun _ => rfl) r'' hr''1 hr''supp
    let y : W → W → ℝ := fun u v => if u < v then z u v else if v < u then z v u else 0
    refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simp [y, hlt, not_lt_of_gt hlt]
      · simp [y]
      · simp [y, hgt, not_lt_of_gt hgt]
    · intro u
      simp [y]
    · intro u v hzero
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simp [y, hlt, hz_zero u v hzero]
      · simp [y]
      · have hzero' : x (p v) (p u) = 0 := by
          rw [hx.symm]
          exact hzero
        simp [y, hgt, not_lt_of_gt hgt, hz_zero v u hzero']
    · intro u hu
      have hcongr :
          (∑ v : W, if u < v then y u v else 0) = ∑ v : W, if u < v then z u v else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u < v
        · simp [y, huv]
        · simp [huv]
      rw [hcongr]
      exact hz_out u hu
    · intro u
      have hsplit :
          (∑ v : W, y u v) =
            (∑ v : W, if v < u then z v u else 0) + (∑ v : W, if u < v then z u v else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · simp [y, hlt, not_lt_of_gt hlt]
        · simp [y]
        · simp [y, hgt, not_lt_of_gt hgt]
      have hin_u : r' u + (∑ v : W, if v < u then z v u else 0) = if u = ⊤ then 2 else 1 := by
        have hlr'' : l u + r'' u = r' u := by
          dsimp only [r'']
          ring
        simpa [hlr''] using hz_in u
      rw [hsplit]
      by_cases hu : u = ⊤
      · subst hu
        have hout_top : (∑ v : W, if (⊤ : W) < v then z ⊤ v else 0) = 0 := by
          simp
        simp only [↓reduceIte] at hin_u
        linarith
      · have hout_u := hz_out u hu
        simp only [hu, ↓reduceIte] at hin_u
        linarith
    · intro q hq u v
      have hq'' (w : W) : ∃ n : ℤ, (q : ℝ) * r'' w = n := by
        obtain ⟨n, hn⟩ := hq w
        by_cases hw : w = ⊥
        · subst hw
          refine ⟨n - (q : ℤ), ?_⟩
          simp only [r'', l, ↓reduceIte, mul_sub, mul_one, hn, Int.cast_sub, Int.cast_natCast]
        · refine ⟨n, ?_⟩
          simp [r'', l, hw, hn]
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simpa [y, hlt] using hz_int q hq'' u v
      · exact ⟨0, by simp [y]⟩
      · simpa [y, hgt, not_lt_of_gt hgt] using hz_int q hq'' v u
  · haveI : Subsingleton W := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro u hu
      exact False.elim (hu (Subsingleton.elim u ⊤))
    · intro u
      have huniv : (Finset.univ : Finset W) = {u} := by
        ext v
        simp [Subsingleton.elim v u]
      have hr'u : r' u = 2 := by
        simpa [huniv] using hrsum
      simp [hr'u]
    · intro q _hq u v
      exact ⟨0, by simp⟩

end LegChange

#print axioms leg_change

end TightChain
