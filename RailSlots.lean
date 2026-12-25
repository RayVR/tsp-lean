import RailMultiplicity

/-!
# How to place omissions on a path

A positive multiplicity uses each step. A zero multiplicity permits one omitted step.
All other steps in that member have multiplicity two.
Place the same number of omissions on each step, with different members for different steps.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

/-- Assign the omissions of one rail to distinct rows with zero base count. -/
theorem fill_path {m l budget : ℕ} (a : Fin m → ℕ)
    (h : ∃ t, l * t ≤ (univ.filter fun j => a j = 0).card ∧
      (∑ j, if a j = 0 then 2 else a j) ≤ budget + 2 * t) :
    ∃ d : Fin m → Fin l → ℕ,
      (∀ s, (∑ j, d j s) ≤ budget) ∧
      (∀ j s, (d j s : ZMod 2) = (a j : ZMod 2)) ∧
      (∀ j s, 0 < a j → 0 < d j s) ∧
      ∀ j s u, d j s = 0 → d j u = 0 → s = u := by
  obtain ⟨t, ht, ha⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l × Fin t)
    (β := {j // a j = 0}) (by simpa only [Fintype.card_prod, Fintype.card_fin,
      Fintype.card_subtype] using ht)
  let omitAt (s : Fin l) := univ.image fun b : Fin t => (f (s, b)).val
  have hz {j s} (hj : j ∈ omitAt s) : a j = 0 := by
    obtain ⟨b, _, rfl⟩ := mem_image.mp hj
    exact (f (s, b)).property
  let full j := if a j = 0 then 2 else a j
  let d j s := if j ∈ omitAt s then 0 else full j
  have hd {j s} (hjs : d j s = 0) : j ∈ omitAt s := by
    by_contra hn
    simp only [d, if_neg hn, full] at hjs
    split at hjs <;> omega
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro s
    have hcard : (omitAt s).card = t := by
      unfold omitAt
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro b c he
      exact (Prod.mk.inj (f.injective (Subtype.ext he))).2
    have hsum : (∑ j, d j s) + t * 2 = ∑ j, full j := by
      have hc : (∑ j, if j ∈ omitAt s then 2 else 0 : ℕ) = t * 2 := by
        rw [sum_ite_mem, univ_inter, sum_const, hcard, smul_eq_mul]
      rw [← hc, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ omitAt s
      · simp [d, hj, full, hz hj]
      simp [d, hj]
    change (∑ j, full j) ≤ budget + 2 * t at ha
    omega
  · intro j s
    have he : ((2 : ℕ) : ZMod 2) = 0 := ZMod.eq_zero_iff_even.mpr (by decide)
    by_cases hj : j ∈ omitAt s
    · simp [d, hj, hz hj]
    by_cases h0 : a j = 0
    · simp only [d, if_neg hj, full, if_true, he, h0, Nat.cast_zero]
    simp [d, hj, full, h0]
  · intro j s hj
    exact Nat.pos_of_ne_zero fun hjs => hj.ne' (hz (hd hjs))
  intro j s u hjs hju
  obtain ⟨b, _, hb⟩ := mem_image.mp (hd hjs)
  obtain ⟨c, _, hc⟩ := mem_image.mp (hd hju)
  exact (Prod.mk.inj (f.injective (Subtype.ext (hb.trans hc.symm)))).1

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {R : Equiv.Perm (I × Bool)} {k : ℕ}

/-- A zero entry permits a break on that path. Each break saves two copies of one step.
The last condition tests connectivity on the ports before any path receives its steps. -/
def PortBudget (length : I → ℕ) (R : Equiv.Perm (I × Bool)) (k : ℕ) : Prop :=
  ∃ (a : Fin (3 * k) → I → ℕ) (b : Fin (3 * k) → I × Bool → ℕ),
    (∀ i, ∃ t, length i * t ≤ (univ.filter fun j => a j i = 0).card ∧
      (∑ j, if a j i = 0 then 2 else a j i) ≤ 4 * k + 2 * t) ∧
    (∀ p, (∑ j, b j p) ≤ 2 * k) ∧
    (∀ j p, Even (a j p.1 + b j p + b j (R.symm p))) ∧
    (∀ j (g : I × Bool → Bool),
      (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
      (∀ p, 0 < b j p → g p = g (R p)) → ∀ p q, g p = g q)

theorem PortBudget.expand {L : I → List V} {r : V} {x : V → V → ℝ}
    (h : PortBudget (fun i => (L i).length - 1) R k)
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    WalkBudget x k := by
  obtain ⟨a, b, ha, hb, he, hc⟩ := h
  choose d hd using fun i => fill_path (fun j => a j i) (ha i)
  apply (walk_budget_scale x k).mpr
  refine walk_budget_of_steps hcover hL hx hv a b (fun j e => d e.1 j e.2)
    (fun e => by rw [show 2 * (2 * k) = 4 * k by omega]; exact (hd e.1).1 e.2)
    hb he (fun j e => (hd e.1).2.1 j e.2)
    (fun j e => (hd e.1).2.2.1 j e.2) ?_ hc
  rintro j ⟨i,s⟩ ⟨u,t⟩ hi hs ht
  change i = u at hi
  subst u
  exact congrArg (Sigma.mk i) ((hd i).2.2.2 j s t hs ht)

#print axioms PortBudget.expand

end RailBridge.Subdivision
