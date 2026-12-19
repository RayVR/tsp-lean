import ParityTour

/-!
# Signed costs on a chain of tight cuts

Each matched source precedes its destination. The edges give an even connected graph.
A constant shift on all off-diagonal costs extends the metric tour bound to all symmetric
real costs.
-/

namespace TightChain

open Finset TSPRealTours

noncomputable section

/-- A permutation gives two paths from the minimum to the maximum vertex.
For each symmetric real cost function, the tour cost is not more than the sum of the edge costs. -/
theorem prefix_parity_tour {V : Type} [Fintype V] [DecidableEq V]
    [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V]
    (σ : Equiv.Perm V)
    (hσ : ∀ i : V, (if i = ⊤ then (⊥ : V) else i) < (if σ i = ⊥ then (⊤ : V) else σ i))
    (r : V) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      pathCost c r l r ≤
        ∑ i : V, c (if i = ⊤ then ⊥ else i) (if σ i = ⊥ then ⊤ else σ i) := by
  let e : V → V × V := fun i =>
    ((if i = ⊤ then ⊥ else i), (if σ i = ⊥ then ⊤ else σ i))
  have heven (f : V → ZMod 2) : ∑ i : V, (f (e i).1 + f (e i).2) = 0 := by
    have hshift (a b : V) :
        (∑ i : V, f (if i = a then b else i)) = f b - f a + ∑ i : V, f i := by
      have h1 : (∑ i : V, f (if i = a then b else i)) =
          f b + ∑ i ∈ univ.erase a, f i := by
        rw [← add_sum_erase _ _ (mem_univ a)]
        simp only [if_pos rfl]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [if_neg (mem_erase.mp hi).1]
      have h2 : (∑ i : V, f i) = f a + ∑ i ∈ univ.erase a, f i :=
        (add_sum_erase univ f (mem_univ a)).symm
      rw [h1, h2]
      abel
    have hre : (∑ i : V, f (if σ i = ⊥ then ⊤ else σ i)) =
        ∑ i : V, f (if i = ⊥ then ⊤ else i) :=
      Equiv.sum_comp σ (fun i => f (if i = ⊥ then ⊤ else i))
    rw [sum_add_distrib]
    change (∑ i : V, f (if i = ⊤ then ⊥ else i)) +
        (∑ i : V, f (if σ i = ⊥ then ⊤ else σ i)) = 0
    rw [hre, hshift ⊤ ⊥, hshift ⊥ ⊤]
    have htwo : (2 : ZMod 2) = 0 := rfl
    calc
      (f ⊥ - f ⊤ + ∑ i : V, f i) + (f ⊤ - f ⊥ + ∑ i : V, f i) =
          2 * ∑ i : V, f i := by ring
      _ = 0 := by rw [htwo, zero_mul]
  have hconn (f : V → Bool) (hf : ∀ i : V, f (e i).1 = f (e i).2) :
      ∀ u v : V, f u = f v := by
    have htop (v : V) : f v = f ⊤ := by
      by_contra hv
      let S : Finset V := univ.filter fun x => f x ≠ f ⊤
      have hne : S.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
      let m : V := S.max' hne
      have hmS : m ∈ S := max'_mem S hne
      have hmne : f m ≠ f ⊤ := (mem_filter.mp hmS).2
      have hmtop : m ≠ ⊤ := fun h => hmne (by rw [h])
      have hsrc : (e m).1 = m := by simp [e, hmtop]
      have hlt : m < (e m).2 := by simpa [e, hmtop] using hσ m
      have hfm : f (e m).2 ≠ f ⊤ := by
        rw [← hf m, hsrc]
        exact hmne
      have hmem : (e m).2 ∈ S := mem_filter.mpr ⟨mem_univ _, hfm⟩
      exact (not_lt_of_ge (le_max' S _ hmem)) hlt
    intro u v
    rw [htop u, htop v]
  obtain ⟨l, hl, hmetric⟩ := RailBridge.parity_tour r e heven hconn
  refine ⟨l, hl, fun c hc => ?_⟩
  let B : ℝ := ∑ u : V, ∑ v : V, |c u v|
  let M : ℝ := 3 * B
  let d : V → V → ℝ := fun i j => if i = j then 0 else c i j + M
  have hB : 0 ≤ B :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => abs_nonneg (c u v)
  have hbound (u v : V) : |c u v| ≤ B := by
    have h1 : |c u v| ≤ ∑ w : V, |c u w| :=
      single_le_sum (fun w _ => abs_nonneg (c u w)) (mem_univ v)
    have h2 : (∑ w : V, |c u w|) ≤ B :=
      single_le_sum (fun x _ => sum_nonneg fun w _ => abs_nonneg (c x w)) (mem_univ u)
    exact h1.trans h2
  have hsym (i j : V) : d i j = d j i := by
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [d, hij, Ne.symm hij, hc i j]
  have hdiag (i : V) : d i i = 0 := by simp [d]
  have htri (i j k : V) : d i k ≤ d i j + d j k := by
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij; simp [d]
      · have hji : j ≠ i := Ne.symm hij
        have h1 := abs_le.mp (hbound i j)
        have h2 := abs_le.mp (hbound j i)
        simp only [d, if_pos rfl, if_neg hij, if_neg hji, M]
        linarith
    · by_cases hij : i = j
      · subst hij; simp [d]
      · by_cases hjk : j = k
        · subst hjk; simp [d]
        · have h1 := abs_le.mp (hbound i k)
          have h2 := abs_le.mp (hbound i j)
          have h3 := abs_le.mp (hbound j k)
          simp only [d, if_neg hik, if_neg hij, if_neg hjk, M]
          linarith
  have hd_le : pathCost d r l r ≤ ∑ i : V, d (e i).1 (e i).2 :=
    hmetric d hsym hdiag htri
  obtain ⟨b, hrb⟩ := exists_ne r
  have hdiff : pathCost d r l r - pathCost c r l r = ∑ _ : V, M := by
    have hpot := tourCost_of_potential (fun u v => d u v - c u v) (fun _ => M / 2)
      (fun u v huv => by simp only [d, if_neg huv]; ring) r b hrb.symm l hl
    rw [pathCost_sub] at hpot
    rw [hpot, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hrhs : (∑ i : V, d (e i).1 (e i).2) =
      (∑ i : V, c (e i).1 (e i).2) + ∑ _ : V, M := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hne : (e i).1 ≠ (e i).2 := ne_of_lt (hσ i)
    simp [d, hne]
  change pathCost c r l r ≤ ∑ i : V, c (e i).1 (e i).2
  linarith

#print axioms prefix_parity_tour

end
end TightChain
