import LinkCuts.Rates
import LinkCuts.Spread

/-!
# The other two splits when a row misses a block

If one row has degree zero, both rows of every other split
have degree at least two. Thus the three prices at one end
can never exceed twelve.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

private theorem color_cover (i j : Fin 3) (h : i ≠ j) (b c : Bool) :
    ∃ a : Fin 4, ∀ d, d ≠ a → pattern i.succ d = b ∨ pattern j.succ d = c := by
  revert i j
  cases b <;> cases c <;> decide

omit [Fintype V] in
theorem Spread.other (h : Spread g k) (v : V) {i j : Fin 3} (hn : i ≠ j) {b : Bool}
    (hm : (star g v ∩ color (cut k i) b).card = 0) (c : Bool) :
    2 ≤ (star g v ∩ color (cut k j) c).card := by
  obtain ⟨a,ha⟩ := color_cover i j hn b c
  refine (h v a).trans (card_le_card fun e he => ?_)
  obtain ⟨hs,hh⟩ := mem_filter.mp he
  refine mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,(ha _ hh).resolve_left fun he => ?_⟩⟩
  have hp := card_pos.mpr (show (star g v ∩ color (cut k i) b).Nonempty from
    ⟨e,mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩)
  omega

omit [Fintype V] in
theorem Spread.three_prices (h : Spread g k) (v : V) (b : Fin 3 → Bool) :
    ∑ j, rowShare g (color (cut k j) (b j)) v ≤ 12 := by
  by_cases hh : ∃ i, (star g v ∩ color (cut k i) (b i)).card = 0
  · obtain ⟨i,hi⟩ := hh
    refine le_trans (b := ∑ j : Fin 3, ((if i = j then 3 else 0) + 3 : ℕ))
      (sum_le_sum fun j _ => ?_) (by simp [sum_add_distrib])
    by_cases he : i = j
    · subst j
      simp [rowShare,share,hi]
    rw [if_neg he,zero_add]
    exact share_anti (h.other v he hi _)
  refine le_trans (b := ∑ _j : Fin 3, (4 : ℕ)) (sum_le_sum fun j _ => ?_) (by simp)
  exact share_anti (Nat.one_le_iff_ne_zero.mpr (fun he => hh ⟨j,he⟩))

omit [Fintype V] in
theorem Spread.end_price (h : Spread g k) (v : V) (e : E) :
    (∑ i : Fin 3 × Bool, if e ∈ color (cut k i.1) i.2 then 0 else
      rowShare g (color (cut k i.1) i.2) v) ≤ 12 := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (h.three_prices v (fun j => !(cut k j e)))
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_bool]
  cases h : cut k j e <;> simp [color,h]

theorem Spread.ranks [Nonempty V] (h : Spread g k) (hc : LinkCuts g Z)
    (hg : Connected g univ) (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  apply cut_shares hg (m := fun (i : Fin 3 × Bool) v _ =>
    rowShare g (color (cut k i.1) i.2) v) (B := 24) (by decide) (fun _ => hc.covers _)
  intro e _
  have hu := Nat.add_le_add (h.end_price (g e).1 e) (h.end_price (g e).2 e)
  rw [← sum_add_distrib] at hu
  refine le_trans (sum_le_sum fun i _ => ?_) hu
  split_ifs <;> simp

#print axioms Spread.ranks

end
end RailBridge.SixBlock
