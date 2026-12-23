import PriceRays

/-!
# Exact price range for two parallel edges

The sum and median tests give the smallest class of upper bounds
for this local operation. Each of the two types of pair price is necessary.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

def pairRay (i s : Fin 4) : ℝ := 2 - 3 * stateDiff s i

private theorem profile_bound {a b : ℝ} (hb : 0 ≤ b)
    {i k : Fin 4} (hi : i ≠ 0) (hk : k ≠ 0) :
    PriceBound (fun s => a * pairRay i s - b * pairRay k s) := by
  have hsum (j : Fin 4) (hj : j ≠ 0) : pairRay j 1 + pairRay j 2 + pairRay j 3 = 0 := by
    fin_cases j
    · exact (hj rfl).elim
    all_goals simp +decide [pairRay,stateDiff]; norm_num
  have hmed (s) (hs : s ≠ 0) (hn : s ≠ i) :
      a * pairRay i 0 - b * pairRay k 0 + 2 * (a * pairRay i s - b * pairRay k s) ≤ 0 := by
    simp only [pairRay,stateDiff,hs,hn,false_or,true_or,if_true,if_false]
    split <;> linarith
  constructor
  · dsimp only
    nlinarith only [mul_eq_zero_of_right a (hsum i hi),mul_eq_zero_of_right b (hsum k hk)]
  · intro u v hu hv huv
    rcases eq_or_ne u i with rfl|h
    · exact .inr (hmed v hv huv.symm)
    · exact .inl (hmed u hu h)

/-- The two price tests characterize the upper envelopes. -/
theorem price_bound_iff {z : Fin 4 → ℝ} :
    PriceBound z ↔ ∃ i k : Fin 4, i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ s, z s ≤ a * pairRay i s - b * pairRay k s := by
  constructor
  · intro h
    obtain ⟨i,k,hi,hk,hn,a,b,ha,hb,_,ht⟩ := h.rays
    refine ⟨i,k,hi,hk,hn,a,b,ha,hb,fun s => (ht s).trans_eq ?_⟩
    unfold pairRay
    ring
  rintro ⟨i,k,hi,hk,hn,a,b,ha,hb,ht⟩
  have h := profile_bound (a := a) hb hi hk
  constructor
  · exact (add_le_add (add_le_add (ht 1) (ht 2)) (ht 3)).trans h.1
  intro u v hu hv huv
  rcases h.2 u v hu hv huv with h1|h2
  · exact .inl ((add_le_add (ht 0) (by gcongr; exact ht u)).trans h1)
  · exact .inr ((add_le_add (ht 0) (by gcongr; exact ht v)).trans h2)

#print axioms price_bound_iff

/-- Two parallel edges have price `a/2` each.
The first pair of exterior edges has colors `x,y`. One edge of the other pair has color `z`.
The first internal edge has color `r`. Parity fixes the color of the second. -/
def parallelFee (a b : ℝ) (x y z r : Bool) : ℝ :=
  6 * (if r = ((r ^^ x) ^^ y) then a/2 else 0) - a +
    b * (2 - 3 * diff x r) + b * (2 - 3 * diff z r)

private theorem pair_diff (x : Fin 4 → Bool) (hx : Even (∑ j, (x j).toNat))
    (i : Fin 4) (hi : i ≠ 0) : 2 - 3 * diff (x 0) (x i) = pairRay i (cutState x) := by
  revert hi
  refine Fin.cases ?_ (fun j _ => ?_) i
  · simp
  simp only [pairRay,stateDiff,diff,state_same _ hx j]

/-- With the same first internal edge at the two vertices, the minimum realizes
the full two-parameter upper envelope. -/
theorem exact_parallel {x : Fin 4 → Bool} (hx : Even (∑ j, (x j).toNat))
    {i k : Fin 4} (hi : i ≠ 0) (hk : k ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsLeast (Set.range (parallelFee a b (x 0) (x i) (x k)))
      (a * pairRay i (cutState x) - b * pairRay k (cutState x)) := by
  rw [← pair_diff x hx i hi,← pair_diff x hx k hk]
  constructor
  · refine ⟨!(x 0),?_⟩
    generalize x 0 = u
    generalize x i = v
    generalize x k = z
    cases u <;> cases v <;> cases z <;> norm_num [parallelFee,diff] <;> ring
  · rintro _ ⟨r,rfl⟩
    generalize x 0 = u
    generalize x i = v
    generalize x k = z
    cases u <;> cases v <;> cases z <;> cases r <;> norm_num [parallelFee,diff] <;> linarith

#print axioms exact_parallel

/-- Each admissible price has an upper bound from two parallel edges.
The minimum for the two internal choices also satisfies the price test. -/
theorem price_bound_iff_transfer {z : Fin 4 → ℝ} :
    PriceBound z ↔ ∃ i k : Fin 4, i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ x : Fin 4 → Bool, Even (∑ j, (x j).toNat) → ∀ r : Bool,
        z (cutState x) ≤ parallelFee a b (x 0) (x i) (x k) r := by
  rw [price_bound_iff]
  constructor
  · rintro ⟨i,k,hi,hk,hn,a,b,ha,hb,hz⟩
    exact ⟨i,k,hi,hk,hn,a,b,ha,hb,fun x hx r =>
      (hz _).trans ((exact_parallel hx hi hk a hb).2 ⟨r,rfl⟩)⟩
  rintro ⟨i,k,hi,hk,hn,a,b,ha,hb,hz⟩
  refine ⟨i,k,hi,hk,hn,a,b,ha,hb,?_⟩
  intro s
  obtain ⟨r,hr⟩ := (exact_parallel (pattern_even s) hi hk a hb).1
  have h := hz _ (pattern_even s) r
  rwa [hr,pattern_state] at h

/-- In the complete graph on five vertices, pair the four nonroot vertices.
At each vertex, compare its edge to the root with its edge to the partner. -/
def partnerFee (x : Fin 4 → Bool) (u v : Bool) : ℝ :=
  (2 - 3 * diff (x 0) u) + (2 - 3 * diff (x 1) u) +
  (2 - 3 * diff (x 2) v) + (2 - 3 * diff (x 3) v)

/-- One positive pair price cannot bound the output, even on this simple graph.
States two and three each have price two for all colors of the two partner edges. -/
theorem partner_limit : ¬ ∃ i : Fin 4, ∃ a : ℝ, 0 ≤ a ∧
    ∀ s : Fin 4, ∃ u v, partnerFee (pattern s) u v ≤ a * pairRay i s := by
  rintro ⟨i,a,ha,h⟩
  have hf (s : Fin 4) (hs : s = 2 ∨ s = 3) : 2 ≤ a * pairRay i s := by
    obtain ⟨u,v,hv⟩ := h s
    have he : partnerFee (pattern s) u v = 2 := by
      rcases hs with rfl|rfl <;> cases u <;> cases v <;>
        simp +decide [partnerFee,diff,pattern] <;> norm_num
    rwa [he] at hv
  obtain ⟨s,hs,hi⟩ : ∃ s : Fin 4, (s = 2 ∨ s = 3) ∧ s ≠ i := by
    exact (show ∀ j : Fin 4, ∃ s : Fin 4, (s = 2 ∨ s = 3) ∧ s ≠ j by decide) i
  have ht := hf s hs
  have hz : s ≠ 0 := by rcases hs with rfl|rfl <;> decide
  simp [pairRay,stateDiff,hz,hi] at ht
  linarith

#print axioms price_bound_iff_transfer
#print axioms partner_limit
end
end RailBridge.Paired
