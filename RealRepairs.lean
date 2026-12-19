import FactorExtraction
import FractionalCuts
import JointFee
import ParityBudget
import RealTourExchange

/-!
# Metric tours from one two-factor and real cut bounds

Use one copy of each undirected edge of the two-factor.
Use two copies of each repair edge. A metric shortcut gives a tour.
-/

namespace RealRepairs

open Finset FractionalCuts FactorGadget RailBridge TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each edge of `y` gives two ordered pairs. -/
def factorPairs (y : V → V → ℝ) : Finset (V × V) :=
  univ.filter fun e : V × V => y e.1 e.2 = 1

/-- One undirected copy of a two-factor and two copies of a repair set give a metric tour. -/
theorem tour_of_twoFactor_and_repair [Nontrivial V] (r : V)
    {y : V → V → ℝ} (hy : TwoFactor y)
    {F : Finset (V × V)} (hconn : Connected id (factorPairs y ∪ F)) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤ objective c y + 2 * ∑ e ∈ F, c e.1 e.2 := by
  obtain ⟨eV⟩ := Fintype.truncEquivFin V
  let S : Finset (V × V) := univ.filter fun e : V × V => eV e.1 < eV e.2 ∧ y e.1 e.2 = 1
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [disjoint_left]
    intro e he1 he2
    obtain ⟨_, hlt1, _⟩ := mem_filter.mp he1
    obtain ⟨e', he', rfl⟩ := mem_image.mp he2
    obtain ⟨_, hlt2, _⟩ := mem_filter.mp he'
    exact lt_asymm hlt1 hlt2
  have hunion : S ∪ S.image Prod.swap = factorPairs y := by
    ext ⟨i, j⟩
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, S, factorPairs]
    constructor
    · rintro (⟨_, hyij⟩ | ⟨a, b, ⟨_, hyab⟩, rfl, rfl⟩)
      · exact hyij
      · rw [hy.symm]; exact hyab
    · intro hyij
      have hij : i ≠ j := by
        intro hEq
        subst hEq
        have := hy.diag i
        linarith
      rcases lt_or_gt_of_ne (eV.injective.ne hij) with hlt | hgt
      · exact Or.inl ⟨hlt, hyij⟩
      · exact Or.inr ⟨j, i, ⟨hgt, by rw [hy.symm]; exact hyij⟩, rfl, rfl⟩
  have hEven : EvenState id S := by
    intro f
    have hswap : (∑ e ∈ S, f e.2) = ∑ e ∈ S.image Prod.swap, f e.1 := by
      rw [sum_image (fun a _ b _ h => Prod.swap_injective h)]
      rfl
    have hsplit : (∑ e ∈ S, (f e.1 + f e.2)) = ∑ e ∈ factorPairs y, f e.1 := by
      rw [sum_add_distrib, hswap, ← sum_union hdisj, hunion]
    change (∑ e ∈ S, (f e.1 + f e.2)) = 0
    rw [hsplit]
    have hgroup : (∑ e ∈ factorPairs y, f e.1) =
        ∑ i : V, ∑ _j ∈ univ.filter (fun j : V => y i j = 1), f i := by
      unfold factorPairs
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter]
    rw [hgroup]
    apply sum_eq_zero
    intro i _
    rw [sum_const, nsmul_eq_mul]
    have hcardR : ((univ.filter fun j : V => y i j = 1).card : ℝ) = 2 := by
      rw [card_filter, Nat.cast_sum]
      calc
        (∑ j : V, ((if y i j = 1 then 1 else 0 : ℕ) : ℝ)) = ∑ j : V, y i j := by
          refine sum_congr rfl fun j _ => ?_
          rcases hy.entries i j with h0 | h1
          · simp [h0]
          · simp [h1]
        _ = 2 := hy.row i
    have hcard : (univ.filter fun j : V => y i j = 1).card = 2 := by exact_mod_cast hcardR
    have htwo : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hcard, htwo, zero_mul]
  have hConnS : Connected id (S ∪ F) := by
    intro f hf
    apply hconn f
    intro e he
    rcases mem_union.mp he with heY | heF
    · rw [← hunion] at heY
      rcases mem_union.mp heY with heS | heSw
      · exact hf e (mem_union_left _ heS)
      · obtain ⟨e', he', rfl⟩ := mem_image.mp heSw
        exact (hf e' (mem_union_left _ he')).symm
    · exact hf e (mem_union_right _ heF)
  obtain ⟨l, hl, hcost⟩ := parity_completion_tour (g := id) r hEven hConnS
  refine ⟨l, hl, fun c hc h0 htri => ?_⟩
  have hScost : (∑ e ∈ S, c e.1 e.2) = objective c y := by
    have hswap : (∑ e ∈ S.image Prod.swap, c e.1 e.2) = ∑ e ∈ S, c e.1 e.2 := by
      rw [sum_image (fun a _ b _ h => Prod.swap_injective h)]
      exact sum_congr rfl fun e _ => hc e.2 e.1
    have htwo : 2 * (∑ e ∈ S, c e.1 e.2) = ∑ e ∈ factorPairs y, c e.1 e.2 := by
      rw [← hunion, sum_union hdisj, hswap]
      ring
    have hsumY : (∑ e ∈ factorPairs y, c e.1 e.2) = ∑ i : V, ∑ j : V, c i j * y i j := by
      unfold factorPairs
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases hy.entries i j with h0' | h1'
      · simp [h0']
      · simp [h1']
    unfold objective
    linarith
  have hle := hcost c hc h0 htri
  simpa only [id_eq, hScost] using hle

#print axioms tour_of_twoFactor_and_repair

end
end RealRepairs
