import PartialCycles
import AtomicPrices

/-!
# Metric tours from cycles on atomic optima

Each tight cut of an atomic optimum has a side of size one.
For a distribution on support cycles with equal visit probabilities `a`, the tour factor is `2 - a`.
If the support graph is vertex-transitive, a single cycle of length `m` gives `a = m / n`.
-/

namespace PooledRounding

open Finset FractionalCuts TSPRealTours

section AtomicCycles

variable {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    {x c : V → V → ℝ} {p : I → ℝ} {σ : I → Equiv.Perm V} {a : ℝ}

/-- On an atomic optimum, all support cycles can have unequal edge probabilities. -/
theorem tour_of_atomic_cycles (r : V) (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle)
    (hsupp : ∀ s i, σ s i ≠ i → x i (σ s i) ≠ 0)
    (hcov : ∀ i : V, (∑ s, if i ∈ (σ s).support then p s else 0) = a)
    (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hatomic : ∀ S, IsTightCut x S → S.card = 1 ∨ Sᶜ.card = 1) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (2 - a) * objective c x := by
  have ha : a ≤ 1 := by
    rw [← hcov r, ← hp1]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact le_rfl
    · exact hp s
  have hmarg : ∀ i j, i ≠ j → x i j = 0 → factorMarginal p σ i j = 0 := by
    intro i j hij hxij
    unfold factorMarginal
    refine sum_eq_zero fun s _ => ?_
    have h1 : σ s i ≠ j := fun h =>
      hsupp s i (by rw [h]; exact hij.symm) (by rwa [h])
    have h2 : σ s j ≠ i := fun h =>
      hsupp s j (by rw [h]; exact hij) (by rw [h, hx.symm]; exact hxij)
    simp [h1, h2]
  have hcut : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → cutWeight (factorMarginal p σ) A ≤ 2 * a := by
    intro A hA hAuniv hAx
    have hdeg : ∀ v : V, cutWeight (factorMarginal p σ) {v} = 2 * a := by
      intro v
      change degree (factorMarginal p σ) v = 2 * a
      rw [marginal_support, hcov v]
    rcases hatomic A ⟨hA, hAuniv, hAx⟩ with h1 | h2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      exact (hdeg v).le
    · obtain ⟨v, hv⟩ := card_eq_one.mp h2
      rw [← cutWeight_compl (factorMarginal_symm p σ) A, hv]
      exact (hdeg v).le
  obtain ⟨l, hl, hcost⟩ := tour_of_tight_cycles r hx hp hp1 hσ ha
    (fun i => (hcov i).ge) hc h0 ht hmin hmarg hcut
  exact ⟨l, hl, by linarith⟩

end AtomicCycles

section VertexTransitive

variable {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    {x c : V → V → ℝ}

/-- A transitive subgroup `G` keeps the support of an atomic subtour optimum `x`.
One support cycle `τ` then gives a tour of cost `(2 - τ.support.card / Fintype.card V) * objective c x` or less. -/
theorem tour_of_atomic_transitive_cycle (r : V) (hx : SubtourFeasible x)
    (G : Subgroup (Equiv.Perm V))
    (htrans : ∀ i j : V, ∃ g ∈ G, g i = j)
    (hpres : ∀ g ∈ G, ∀ i j, x i j ≠ 0 → x (g i) (g j) ≠ 0)
    (τ : Equiv.Perm V) (hτ : τ.IsCycle)
    (hτsupp : ∀ i, τ i ≠ i → x i (τ i) ≠ 0)
    (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hatomic : ∀ S, IsTightCut x S → S.card = 1 ∨ Sᶜ.card = 1) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤ (2 - (τ.support.card : ℝ) / (Fintype.card V : ℝ)) * objective c x := by
  classical
  let p : G → ℝ := fun _ => (Fintype.card G : ℝ)⁻¹
  let σ : G → Equiv.Perm V := fun g => g.1 * τ * g.1⁻¹
  have hGpos : (0 : ℝ) < Fintype.card G := by
    haveI : Nonempty G := ⟨⟨1, G.one_mem⟩⟩
    exact_mod_cast Fintype.card_pos (α := G)
  have hp : ∀ g : G, 0 ≤ p g := fun _ => inv_nonneg.mpr hGpos.le
  have hp1 : ∑ g : G, p g = 1 := by
    simp [p, hGpos.ne']
  have hσ : ∀ g : G, (σ g).IsCycle := fun _ => hτ.conj
  have hsupp : ∀ g : G, ∀ i : V, σ g i ≠ i → x i (σ g i) ≠ 0 := by
    intro g i hne
    let u := g.1⁻¹ i
    have hgu : g.1 u = i := by simp [u]
    have hstep : σ g i = g.1 (τ u) := by simp [σ, u]
    have hτu : τ u ≠ u := by
      intro heq
      apply hne
      rw [hstep, heq, hgu]
    rw [hstep, ← hgu]
    exact hpres g.1 g.2 u (τ u) (hτsupp u hτu)
  have hmem : ∀ (g : G) (i : V), i ∈ (σ g).support ↔ g.1⁻¹ i ∈ τ.support := by
    intro g i
    simp only [Equiv.Perm.mem_support, σ, Equiv.Perm.mul_apply]
    constructor
    · intro h heq
      apply h
      rw [heq, Equiv.Perm.apply_inv_self]
    · intro h heq
      apply h
      exact g.1.injective (by simpa using heq)
  let q : V → ℝ := fun i => ∑ g : G, if i ∈ (σ g).support then p g else 0
  have hq_eq : ∀ i j : V, q i = q j := by
    intro i j
    obtain ⟨h, hh, hij⟩ := htrans i j
    let hG : G := ⟨h, hh⟩
    change (∑ g : G, if i ∈ (σ g).support then p g else 0) =
      ∑ g : G, if j ∈ (σ g).support then p g else 0
    rw [← Fintype.sum_equiv (Equiv.mulLeft hG)
      (fun g : G => if i ∈ (σ g).support then p g else 0)
      (fun g : G => if j ∈ (σ g).support then p g else 0)]
    intro g
    have hiff : i ∈ (σ g).support ↔ j ∈ (σ (hG * g)).support := by
      rw [hmem g i, hmem (hG * g) j]
      have hinv : (hG * g).1⁻¹ j = g.1⁻¹ i := by
        change (h * g.1)⁻¹ j = g.1⁻¹ i
        rw [mul_inv_rev, Equiv.Perm.mul_apply, ← hij, Equiv.Perm.inv_apply_self]
      rw [hinv]
    simp [p, hiff]
  have hsum : ∑ i : V, q i = (τ.support.card : ℝ) := by
    calc
      ∑ i : V, q i = ∑ g : G, ∑ i : V, if i ∈ (σ g).support then p g else 0 := sum_comm
      _ = ∑ g : G, ((σ g).support.card : ℝ) * p g := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ = ∑ g : G, (τ.support.card : ℝ) * p g := by
        refine sum_congr rfl fun g _ => ?_
        have hcard : (σ g).support.card = τ.support.card := by
          refine Finset.card_bij (fun i _ => g.1⁻¹ i) ?_ ?_ ?_
          · intro i hi
            exact (hmem g i).mp hi
          · intro i _ j _ hij
            exact g.1⁻¹.injective hij
          · intro u hu
            exact ⟨g.1 u, (hmem g (g.1 u)).mpr (by simpa using hu), by simp⟩
        rw [hcard]
      _ = (τ.support.card : ℝ) * ∑ g : G, p g := by rw [← mul_sum]
      _ = (τ.support.card : ℝ) := by rw [hp1, mul_one]
  have hVpos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hcov : ∀ i : V, (∑ g : G, if i ∈ (σ g).support then p g else 0) =
      (τ.support.card : ℝ) / (Fintype.card V : ℝ) := by
    intro i
    have hconst : (∑ j : V, q j) = (Fintype.card V : ℝ) * q i := by
      calc
        ∑ j : V, q j = ∑ _ : V, q i := sum_congr rfl fun j _ => hq_eq j i
        _ = (Fintype.card V : ℝ) * q i := by simp
    have hmul : (Fintype.card V : ℝ) * q i = (τ.support.card : ℝ) := by
      linarith
    exact eq_div_of_mul_eq hVpos.ne' (by linarith)
  exact tour_of_atomic_cycles r hx hp hp1 hσ hsupp hcov hc h0 ht hmin hatomic

end VertexTransitive

#print axioms tour_of_atomic_cycles
#print axioms tour_of_atomic_transitive_cycle

end PooledRounding
