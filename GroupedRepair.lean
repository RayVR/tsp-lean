import RankRounding
import ThreeLinkRank

/-!
# Two links from each triple

A free graph and three links across each of its cuts suffice.
The proof keeps two links in each specified triple.
It also bounds the cost for arbitrary signed link prices.
-/

namespace RailBridge
open Finset

theorem grouped_repair {V E R : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    (g : E → V × V) (S : Finset E)
    (hcut : ∀ f : V → Bool, (∃ i j, f i ≠ f j) →
      (∀ e ∈ S, f (g e).1 = f (g e).2) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (c : E → Option R)
    (hsize : ∀ r, (univ.filter fun e => c e = some r).card = 3)
    (hfree : ∀ e, c e = none ↔ e ∈ S) (w : E → ℝ) :
    ∃ F : Finset E, Connected g (S ∪ F) ∧
      (∀ r, (F.filter fun e => c e = some r).card = 2) ∧
      (∑ e ∈ F, w e) ≤ 2/3 * ∑ e ∈ Sᶜ, w e := by
  obtain ⟨hall, hbound⟩ := three_link_rank g S hcut
  let m : Option R → ℕ | none => 0 | some _ => 2
  let x (e : E) : ℝ := if e ∈ S then 0 else 2/3
  have hx : x ∈ rankSection (repairRank g S) c m := by
    refine ⟨fun i => ?_, ?_, hbound⟩
    · unfold x
      split <;> norm_num
    rintro (_ | r)
    · simp only [m, Nat.cast_zero]
      exact sum_eq_zero fun e he => if_pos ((hfree e).mp (mem_filter.mp he).2)
    have hp (e) (he : e ∈ univ.filter fun e => c e = some r) : x e = 2/3 := by
      refine if_neg fun h => ?_
      have hc := (hfree e).mpr h
      rw [(mem_filter.mp he).2] at hc
      contradiction
    rw [sum_congr rfl hp, sum_const, hsize]
    norm_num [m]
  obtain ⟨F,hcard,hfit,hcost⟩ := rank_round (repairRank_supermodular hall S) hx w
  refine ⟨F, connected_by_rank g S hall F hfit, fun r => hcard (some r), hcost.trans_eq ?_⟩
  rw [mul_sum, show Sᶜ = univ.filter (fun e => e ∉ S) by ext; simp, sum_filter]
  exact sum_congr rfl fun e _ => by by_cases h : e ∈ S <;> simp [h, x]

#print axioms grouped_repair

end RailBridge
