import MetricSplit

open scoped BigOperators

/-!
# Cut reduction for vertex contractions

This file contracts edge weight tables along a map `f : W → V`.
Each cut in the contracted table has the same weight as the preimage cut in the initial table.
For a surjective map, metric edge splits give a subtour point with no larger metric cost.
The theorem applies to pairs in `V × Bool`.
-/

namespace PairMeanCost

open Finset FractionalCuts

/-- Contract a weight table `x` along a map `f : W → V` with zero diagonal. -/
def contract {W V : Type*} [Fintype W] [DecidableEq V]
    (f : W → V) (x : W → W → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else
    ∑ u ∈ univ.filter (fun u => f u = i),
      ∑ v ∈ univ.filter (fun v => f v = j), x u v

/-- If `x` is symmetric, then `contract f x` is symmetric. -/
theorem contract_symm {W V : Type*} [Fintype W] [DecidableEq V]
    (f : W → V) {x : W → W → ℝ} (hsym : ∀ u v, x u v = x v u) (i j : V) :
    contract f x i j = contract f x j i := by
  by_cases h : i = j
  · simp [contract, h]
  · simp only [contract, h, Ne.symm h, ↓reduceIte]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hsym u v

/-- Each diagonal entry of `contract f x` is zero. -/
theorem contract_diag {W V : Type*} [Fintype W] [DecidableEq V]
    (f : W → V) (x : W → W → ℝ) (i : V) :
    contract f x i i = 0 := by
  simp [contract]

/-- If `x` is nonnegative, then `contract f x` is nonnegative. -/
theorem contract_nonneg {W V : Type*} [Fintype W] [DecidableEq V]
    (f : W → V) {x : W → W → ℝ} (hnn : ∀ u v, 0 ≤ x u v) (i j : V) :
    0 ≤ contract f x i j := by
  unfold contract
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v

/-- Each cut weight of `contract f x` is equal to the preimage cut weight of `x`. -/
theorem cutWeight_contract {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    (f : W → V) (x : W → W → ℝ) (S : Finset V) :
    cutWeight (contract f x) S = cutWeight x (univ.filter fun u => f u ∈ S) := by
  have hcompl :
      (univ.filter fun u : W => f u ∈ S)ᶜ = univ.filter fun u => f u ∈ Sᶜ := by
    ext u
    simp
  unfold cutWeight crossWeight
  rw [hcompl]
  calc
    ∑ i ∈ S, ∑ j ∈ Sᶜ, contract f x i j =
        ∑ i ∈ S, ∑ j ∈ Sᶜ,
          ∑ u ∈ univ.filter (fun u => f u = i),
            ∑ v ∈ univ.filter (fun v => f v = j), x u v :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        have hij : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
        rw [contract, if_neg hij]
    _ = ∑ i ∈ S, ∑ u ∈ univ.filter (fun u => f u = i),
          ∑ j ∈ Sᶜ, ∑ v ∈ univ.filter (fun v => f v = j), x u v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ S, ∑ u ∈ univ.filter (fun u => f u = i),
          ∑ v ∈ univ.filter (fun v => f v ∈ Sᶜ), x u v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun u _ =>
        sum_fiberwise_eq_sum_filter univ Sᶜ f (x u)
    _ = ∑ u ∈ univ.filter (fun u => f u ∈ S),
          ∑ v ∈ univ.filter (fun v => f v ∈ Sᶜ), x u v :=
      sum_fiberwise_eq_sum_filter univ S f _

/-- A surjective map keeps the minimum cut weight of `2` on all proper cuts. -/
theorem contract_cut_ge {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Surjective f) {x : W → W → ℝ}
    (hcut : ∀ T : Finset W, T.Nonempty → T ≠ univ → 2 ≤ cutWeight x T)
    (U : Finset V) (hUne : U.Nonempty) (hUuniv : U ≠ univ) :
    2 ≤ cutWeight (contract f x) U := by
  rw [cutWeight_contract]
  refine hcut (univ.filter fun u => f u ∈ U) ?_ ?_
  · obtain ⟨i, hi⟩ := hUne
    obtain ⟨u, rfl⟩ := hf i
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, hi⟩⟩
  · intro h
    apply hUuniv
    ext i
    obtain ⟨u, rfl⟩ := hf i
    have hu : u ∈ univ.filter fun u => f u ∈ U := h.symm ▸ mem_univ u
    simpa using hu

/-- A cut-feasible symmetric table contracts along a surjective map to a subtour point.
The subtour point has no larger entry sum and no larger metric cost. -/
theorem exists_contracted_of_surjective {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {f : W → V} (hf : Function.Surjective f) {x : W → W → ℝ}
    (hsym : ∀ u v, x u v = x v u) (hnn : ∀ u v, 0 ≤ x u v)
    (hcut : ∀ T : Finset W, T.Nonempty → T ≠ univ → 2 ≤ cutWeight x T) :
    ∃ z : V → V → ℝ, FractionalCuts.SubtourFeasible z ∧
      (∑ i, ∑ j, z i j) ≤ ∑ i, ∑ j, contract f x i j ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i j k, c i k ≤ c i j + c j k) →
        FractionalCuts.objective c z ≤ FractionalCuts.objective c (contract f x) :=
  exists_subtourFeasible_of_cuts
    (contract_symm f hsym) (contract_diag f x) (contract_nonneg f hnn)
    (contract_cut_ge hf hcut)

private lemma filter_fst_eq_product {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (univ.filter fun u : V × Bool => u.1 ∈ S) = S ×ˢ (univ : Finset Bool) := by
  ext ⟨i, a⟩
  simp

/-- Contraction along `Prod.fst` sums each pair block on off-diagonal entries. -/
theorem contract_fst {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × Bool → V × Bool → ℝ) :
    contract Prod.fst x =
      fun i j : V => if i = j then 0 else ∑ a : Bool, ∑ b : Bool, x (i, a) (j, b) := by
  funext i j
  unfold contract
  split_ifs
  · rfl
  · have hfib (k : V) :
        (univ.filter fun u : V × Bool => u.1 = k) = ({k} : Finset V) ×ˢ (univ : Finset Bool) := by
      simpa only [mem_singleton] using filter_fst_eq_product {k}
    simp [hfib, sum_product]

/-- Each cut weight of the pair-contracted matrix is equal to the product cut weight of `x`. -/
theorem cutWeight_pair {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × Bool → V × Bool → ℝ) (S : Finset V) :
    cutWeight (fun i j : V => if i = j then 0 else ∑ a : Bool, ∑ b : Bool, x (i, a) (j, b)) S =
      cutWeight x (S ×ˢ (univ : Finset Bool)) := by
  rw [← contract_fst, cutWeight_contract, filter_fst_eq_product]

/-- A subtour point on `V × Bool` gives a subtour point on `V` with no larger metric cost
than the pair-contracted matrix. -/
theorem exists_contracted {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V × Bool → V × Bool → ℝ} (hx : FractionalCuts.SubtourFeasible x) :
    ∃ z : V → V → ℝ, FractionalCuts.SubtourFeasible z ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i j k, c i k ≤ c i j + c j k) →
        FractionalCuts.objective c z ≤
          FractionalCuts.objective c
            (fun i j : V => if i = j then 0 else ∑ a : Bool, ∑ b : Bool, x (i, a) (j, b)) := by
  obtain ⟨z, hz, _, hcost⟩ :=
    exists_contracted_of_surjective (f := Prod.fst) (fun i => ⟨(i, false), rfl⟩)
      hx.symm hx.nonneg hx.subtour
  rw [contract_fst] at hcost
  exact ⟨z, hz, hcost⟩

/-- If each rung has weight `1`, the pair-contracted matrix is subtour feasible. -/
theorem contracted_feasible {V : Type} [Fintype V] [DecidableEq V]
    {x : V × Bool → V × Bool → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (hr : ∀ i, x (i, false) (i, true) = 1) :
    FractionalCuts.SubtourFeasible
      (fun i j : V => if i = j then 0 else ∑ a : Bool, ∑ b : Bool, x (i, a) (j, b)) := by
  rw [← contract_fst]
  refine ⟨contract_symm Prod.fst hx.symm, contract_diag Prod.fst x,
    contract_nonneg Prod.fst hx.nonneg, ?_,
    contract_cut_ge (f := Prod.fst) (fun i => ⟨(i, false), rfl⟩) hx.subtour⟩
  intro i
  rw [degree, cutWeight_contract, filter_fst_eq_product,
    cutWeight_eq_two_mul_card_sub hx.row_sum]
  simp only [crossWeight, card_product, card_singleton, card_univ, Fintype.card_bool,
    sum_product, sum_singleton, Fintype.sum_bool, hx.diag_zero,
    hx.symm (i, true) (i, false), hr i]
  norm_num

#print axioms exists_contracted_of_surjective
#print axioms exists_contracted
#print axioms contracted_feasible

end PairMeanCost
