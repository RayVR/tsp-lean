import ChainVariance
import ChainTransport
import ChainSwaps
import ChainExpansion
import ChainSplit
import ChainDegree
import ChainInvariant

/-!
# Large-side cut bound for chain moments

This proof uses the swap, transport, expansion, and split bounds.
-/

namespace TerminalChains

open Finset

noncomputable section

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]

/-- For a large color class, the cut weight is two times the weighted empty moment or more. -/
theorem large_side_cut {τ : V → V} (hτ : Function.Involutive τ)
    (htips : (tips τ univ).card = 3) (p d : ℕ)
    (hV : Fintype.card V = 2 * p + 3) (hp : 4 * d + 2 ≤ p)
    (R : T → Finset (V × V)) (y : T → ℝ) (hR : ∀ i, (R i).card ≤ d)
    (hpsd : Localizing.PSD (d + 1) (sideMoment τ p))
    (hH_nonneg : ∀ u v : V, 0 ≤ weighted R y (sideMoment τ p) {(u,v)})
    (hH_symm : ∀ u v : V,
      weighted R y (sideMoment τ p) {(u,v)} =
        weighted R y (sideMoment τ p) {(v,u)})
    (hH_row : ∀ u : V, ∑ v : V, weighted R y (sideMoment τ p) {(u,v)} =
      weighted R y (sideMoment τ p) ∅)
    (hH_empty : 0 ≤ weighted R y (sideMoment τ p) ∅)
    (f : V → Bool) (b : Bool)
    (hmis : (univ.filter (fun v => f v ≠ f (τ v))).card ≤ 3)
    (hbal : (univ.filter (fun v => f v = b)).card ≤
      (univ.filter (fun v => f v = b))ᶜ.card)
    (hlarge : 96 * d + 22 ≤ (univ.filter (fun v => f v = b)).card) :
    2 * weighted R y (sideMoment τ p) ∅ ≤
      ∑ u ∈ univ.filter (fun v => f v = b),
        ∑ v ∈ (univ.filter (fun v => f v = b))ᶜ,
          weighted R y (sideMoment τ p) {(u,v)} := by
  let A : Finset V := univ.filter (fun v => f v = b)
  let m : Finset (V × V) → ℝ := sideMoment τ p
  let H : Finset (V × V) → ℝ := weighted R y m
  obtain ⟨U,B,hUA,hBA,hUτ,hBτ,hUfix,hBfix,hVB,hBpos,hUcard⟩ :=
    exists_closed_split hτ htips hbal hlarge (by omega :
      (univ.filter (fun v => f v ≠ f (τ v))).card < 4)
  have hUB : Disjoint U B := by
    rw [disjoint_left]
    intro x hxU hxB
    exact (mem_compl.mp (hBA hxB)) (hUA hxU)
  obtain ⟨σ,hσsym,hσinv,hσmap,hσfix,hσbad⟩ :=
    exists_swap_family hτ U B hUB hUfix hBfix hUτ hBτ
  let E : ↥U × ↥B → ℝ := fun j =>
    H ∅ - ∑ i : T, ∑ l : T, y i * y l *
      m ((R i).image ((σ j).prodCongr (σ j)) ∪ R l)
  have hmrow : ∀ S : Finset (V × V), S.card ≤ 2 * d → ∀ u : V,
      ∑ v : V, m (insert (u,v) S) = m S := by
    intro S hS u
    exact sideMoment_degree hτ htips hV (by omega) u
  have hE : ∑ j : ↥U × ↥B, E j ≤
      2 * ((4 * d * Fintype.card V : ℕ) : ℝ) * H ∅ := by
    exact weighted_swap_variance m (Localizing.psd_mono (Nat.le_succ d) hpsd)
      σ hσinv (fun j S => sideMoment_image (hσsym j) p S)
      (hσbad d) R y hR
  have hstep : ∀ j : ↥U × ↥B,
      ∑ u ∈ A, H {(j.1.val,u)} ≤
        2 * ∑ u ∈ A, H {(j.2.val,u)} + 4 * E j := by
    intro j
    have hk_not : j.2.val ∉ A := fun hk => (mem_compl.mp (hBA j.2.property)) hk
    have hτkB : τ j.2.val ∈ B := hBτ j.2.val j.2.property
    have hτk_not : τ j.2.val ∉ A := fun hk => (mem_compl.mp (hBA hτkB)) hk
    have hmap : ∀ x ∈ A,
        σ j x ∈ A ∨ σ j x = j.2.val ∨ σ j x = τ j.2.val := by
      intro x hx
      by_cases hxu : x = j.1.val
      · subst x
        exact Or.inr (Or.inl (hσmap j))
      by_cases hxτu : x = τ j.1.val
      · subst x
        exact Or.inr (Or.inr (by rw [hσsym j, hσmap j]))
      have hxk : x ≠ j.2.val := fun e => hk_not (e ▸ hx)
      have hxτk : x ≠ τ j.2.val := fun e => hτk_not (e ▸ hx)
      exact Or.inl (by rw [hσfix j x hxu hxτu hxk hxτk]; exact hx)
    exact weighted_transport R y m A hpsd hR hmrow
      (fun S _ u => sideMoment_diag τ p S u)
      (fun S _ u => sideMoment_tau hτ p S u)
      (hσinv j) (hσmap j) (fun S => sideMoment_image (hσsym j) p S) hmap
  change 2 * H ∅ ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, H {(u,v)}
  exact cut_sum_ge_two_mul d A U B hUA hBA hVB hBpos hUcard
    (fun u v => H {(u,v)}) (H ∅) hH_empty hH_nonneg hH_symm hH_row E hE hstep

#print axioms large_side_cut

end

end TerminalChains
