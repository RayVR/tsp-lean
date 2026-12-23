import TerminalSearch.TierCount

/-!
# The edge price test for connected levels
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


/-- Twice the contribution at x. An edge to a higher level must pay the full price at x. -/
def tierEnd (l p : V → ℝ) (a : Prop) (x y : V) : ℝ :=
  if a ∧ l y ≤ l x then p x else 2 * p x

/-- Twice the allowance for the two ends of the edge. -/
def tierPrice (l p : V → ℝ) (a : Prop) (x y : V) : ℝ :=
  tierEnd l p a x y + tierEnd l p a y x

/-- Each end counts at half price only if the other end has at most its level. -/
theorem tier_incidence (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (P : Finset E) (l p : V → ℝ) :
    (∑ v, (8 - (earlierDegree g P l v : ℝ)) * p v) =
      ∑ e, tierPrice l p (e ∈ P) (g e).1 (g e).2 := by
  let Q (v : V) := P ∩ inside g (univ.filter fun u => l u ≤ l v)
  let f (v : V) (e : E) := 2*p v - (if e ∈ Q v then p v else 0)
  have hlocal (v : V) :
      (8 - (earlierDegree g P l v : ℝ)) * p v =
        ∑ e ∈ star g v, f v e := by
    unfold f
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,hg.degree]
    change (8 - ((star g v ∩ Q v).card : ℝ)) * p v = _
    push_cast
    ring
  rw [sum_congr rfl (fun v _ => hlocal v)]
  calc
    _ = ∑ e, ∑ v, if e ∈ star g v then f v e else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      apply sum_congr rfl
      intro e _
      have hset : (univ.filter fun v => e ∈ star g v) = {(g e).1, (g e).2} := by
        ext v
        simp only [mem_filter,mem_univ,true_and,star_ends,mem_insert,mem_singleton]
        rw [and_iff_right (hl e)]
        exact or_congr eq_comm eq_comm
      rw [← sum_filter,hset,sum_pair (hl e)]
      unfold f Q tierPrice tierEnd
      simp only [mem_inter,mem_inside,mem_filter,mem_univ,true_and,le_refl,and_true]
      split_ifs <;> ring

#print axioms tier_incidence



omit [Fintype V] [DecidableEq V] in
/-- On equal levels the charge is the common price.
On different levels it is half the higher price plus the lower price. -/
theorem tier_active (l p : V → ℝ) (x y : V)
    (hm : ∀ u v, l u ≤ l v → p u ≤ p v)
    (hd : ∀ u v, l u < l v → 2 * p u ≤ p v) :
    tierPrice l p True x y ≤ 2 * max (p x) (p y) := by
  unfold tierPrice tierEnd
  rcases lt_trichotomy (l x) (l y) with h|h|h
  · rw [if_neg (fun t => not_le_of_gt h t.2),if_pos ⟨trivial,h.le⟩,max_eq_right (hm _ _ h.le)]
    linarith only [hd _ _ h]
  · rw [if_pos ⟨trivial,h.ge⟩,if_pos ⟨trivial,h.le⟩,max_eq_right (hm _ _ h.le)]
    linarith only [hm _ _ h.le]
  rw [if_pos ⟨trivial,h.le⟩,if_neg (fun t => not_le_of_gt h t.2),max_eq_left (hm _ _ h.le)]
  linarith only [hd _ _ h]

theorem tier_total (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (P : Finset E) (l p : V → ℝ) (r : V) (hp : 0 ≤ p r) :
    (∑ v ∈ univ.erase r, (8 - (earlierDegree g P l v : ℝ)) * p v) + 4*p r ≤
      ∑ e, tierPrice l p (e ∈ P) (g e).1 (g e).2 := by
  have hd : (earlierDegree g P l r : ℝ) ≤ 4 := by
    have h : earlierDegree g P l r ≤ 4 :=
      (card_le_card inter_subset_left).trans_eq (hg.degree r)
    exact_mod_cast h
  rw [← tier_incidence hg hl,← sum_erase_add _ _ (mem_univ r)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hd]) hp)

#print axioms tier_active
#print axioms tier_total

end
end RailBridge.Paired
