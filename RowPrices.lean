import NodeRoles

/-!
# A tour price that counts incorrect equations

A direct shortcut in a selector block has a surcharge of at most one.
All other nonedges have a surcharge of 32. This covers the equations at the two endpoints.
-/

namespace XorTour
open XorExpansion TripleMetric TSPRealTours Finset
noncomputable section
open scoped Classical

variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool)

def charge (u v : City (Node n)) : ℕ :=
  if unit (Arc P b) u v then 0
  else if unit shortcut u v then 1 else 32

def price (u v : City (Node n)) : ℕ := if u = v then 0 else 32 + charge P b u v

theorem charge_le (u v : City (Node n)) : charge P b u v ≤ 32 := by
  unfold charge
  split_ifs <;> decide

theorem price_symm (u v : City (Node n)) : price P b u v = price P b v u := by
  unfold price charge
  simp only [unit_symm (x := u) (y := v),eq_comm (a := u)]

theorem price_ge {u v : City (Node n)} (h : u ≠ v) : 32 ≤ price P b u v := by
  simp [price,h]

theorem price_triangle (u v w : City (Node n)) :
    price P b u w ≤ price P b u v + price P b v w := by
  by_cases h : u = v
  · subst u
    simp [price]
  by_cases h' : v = w
  · subst w
    simp [price]
  have h₁ := price_ge P b h
  have h₂ := price_ge P b h'
  have h₃ : price P b u w ≤ 64 := by
    rw [price]
    have := charge_le P b u w
    split <;> omega
  omega

private theorem charge_ge {u v : City (Node n)} (h : ¬ unit (Arc P b) u v) :
    (nodeRows P u.1 ∪ nodeRows P v.1).card ≤ charge P b u v := by
  rw [charge,if_neg h]
  split
  · rename_i hs
    rcases hs with hi|⟨_,_,i,p,j,h₁,h₂⟩|⟨_,_,i,p,j,h₁,h₂⟩
    · exact (h (.inl hi)).elim
    · simp [h₁,h₂,nodeRows,blockRows]
    · simp [h₁,h₂,nodeRows,blockRows]
  · exact (card_union_le _ _).trans (Nat.add_le_add (nodeRows_card_le _ _) (nodeRows_card_le _ _))

private theorem covered (σ : Equiv.Perm (City (Node n))) :
    ((dirty (Arc P b) σ).biUnion (nodeRows P)).card ≤ ∑ u, charge P b u (σ u) := by
  let B := bad (Arc P b) σ
  let F := fun u : City (Node n) => nodeRows P u.1 ∪ nodeRows P (σ u).1
  have hs : (dirty (Arc P b) σ).biUnion (nodeRows P) ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hi
    rcases mem_union.mp hv with h₁|h₁
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
      exact mem_biUnion.mpr ⟨u,hu,mem_union_left _ h⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
      exact mem_biUnion.mpr ⟨u,hu,mem_union_right _ h⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    (∑ u ∈ B, (F u).card) ≤ ∑ u ∈ B, charge P b u (σ u) := by
      refine sum_le_sum fun u hu => charge_ge P b ?_
      exact ((cost_eq_two_iff _).mp (mem_filter.mp hu).2).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The tour cost includes a penalty for each incorrect equation. -/
theorem lower_price [NeZero n] {a : City (Node n)} {l : List (City (Node n))}
    (ht : IsTour a l) :
    ∃ ω, 32 * (Fintype.card (City (Node n)) : ℝ) +
      ((univ.filter fun i => parity P ω i ≠ b i).card : ℝ) ≤
        pathCost (fun u v => (price P b u v : ℝ)) a l a := by
  obtain ⟨σ,R,hc,hfix,ha,ho,hi,hne⟩ := tour_support _ (arc_loopless P b) node_size ht
  let ω := inputs (sense R)
  have hs : (univ.filter fun i => parity P ω i ≠ b i) ⊆
      (dirty (Arc P b) σ).biUnion (nodeRows P) := by
    intro i he
    by_contra hn
    exact (mem_filter.mp he).2 (clean_parity ha ho hi hne ((dirty_rows P b _).2 i hn))
  have h := (card_le_card hs).trans (covered P b σ)
  refine ⟨ω,?_⟩
  rw [hc]
  simp only [price,if_neg (hfix _),Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm (Fintype.card (City (Node n)) : ℝ)]
  exact add_le_add le_rfl (by exact_mod_cast h)

#print axioms price_triangle
#print axioms lower_price
end
end XorTour
