import FirstClosure

/-!
# Tests with an unbounded set of denominators

For a change from denominator k to denominator d,
use floor(d/k) copies of the tree. No price increases. For d more than
k times the size of the tree, the right side cannot decrease.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

private theorem scaled_ceiling {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (v : ℕ) : ((d/k)*v) ⌈/⌉ d ≤ v ⌈/⌉ k := by
  rw [ceilDiv_le_iff_le_mul hd]
  calc
    _ ≤ d / k * (k * (v ⌈/⌉ k)) :=
      Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul hk).mp le_rfl)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private theorem large_denominator {k d v : ℕ} (hk : 0 < k) (hd : k * v < d) :
    v ⌈/⌉ k ≤ ((d/k)*v) ⌈/⌉ d := by
  let c := ((d/k)*v) ⌈/⌉ d
  have hc : d/k * v ≤ d * c := (ceilDiv_le_iff_le_mul (by omega : 0 < d)).mp le_rfl
  have hr : d%k * v < d := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mod_lt d hk).le) hd
  rw [ceilDiv_le_iff_le_mul hk]
  by_contra! h
  have h1 := Nat.mul_le_mul_left k hc
  have h2 := Nat.mul_le_mul_left d (show k * c + 1 ≤ v from h)
  have he := congrArg (fun n => n*v) (Nat.div_add_mod d k)
  dsimp only at he
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem tree_transfer (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (M : Multiset (Finset V)) (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b))
    {k d : ℕ} (hk : 0 < k) (hd : k*M.card < d) (hc : Denominator d x) :
    ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  let N := (d/k) • M
  have hl (a b : V) : lengthSum N a b = d/k * lengthSum M a b := by
    simp [lengthSum,N,Multiset.map_nsmul,Multiset.sum_nsmul]
  have hp : 0 < d := by omega
  have hN : ∀ a b, Even (lengthSum N a b) := by
    intro a b
    rw [hl]
    exact (he a b).mul_left _
  have hb := tree_of_round hx hn hp hc N
    (fun S hS => hm S (Multiset.mem_of_mem_nsmul hS)) hN
  have hm' : N.card = d/k * M.card := Multiset.card_nsmul _ _
  refine le_trans ?_ (hb.trans (objective_mono hx ?_))
  · rw [hm']
    exact_mod_cast large_denominator hk hd
  intro a b
  have hf : halfDist N a b = d/k * halfDist M a b := by
    unfold halfDist
    rw [hl,Nat.mul_div_assoc _ (even_iff_two_dvd.mp (he a b))]
  change treePrice N d a b ≤ _
  unfold treePrice
  rw [hf]
  exact_mod_cast scaled_ceiling hk hp (halfDist M a b)

theorem cofinal_iff (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (K : Set ℕ) (hu : ∀ t, ∃ d ∈ K, t < d) :
    FirstClosure x ↔ ∀ d ∈ K, 0 < d → Denominator d x := by
  refine ⟨fun hc _ _ hd => hc.denominator hd,?_⟩
  intro h
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  apply (first_iff_trees hx hn r).mpr
  intro k hk M hm _ he
  obtain ⟨d,hd,ht⟩ := hu (k*M.card)
  exact tree_transfer hx hn M
    (fun S hs => ⟨(hm S hs).1,fun e => (hm S hs).2 (e.symm ▸ mem_univ _)⟩)
    he hk ht (h d hd (by omega))

theorem dyadic_iff (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    FirstClosure x ↔ ∀ t : ℕ, Denominator (2^t) x := by
  refine ⟨fun hc _ => hc.denominator (by positivity),fun h => ?_⟩
  apply (cofinal_iff hx hn (Set.range fun t : ℕ => 2^t)
    (fun t => ⟨2^t,⟨t,rfl⟩,Nat.lt_two_pow_self⟩)).mpr
  rintro _ ⟨t,rfl⟩ _
  exact h t

#print axioms cofinal_iff
#print axioms dyadic_iff
end
end HalfCuts
