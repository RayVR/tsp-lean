import OddRings.Bundles
import TenCutHeads

/-!
# A repeated color at the three left exits

The four matchings give the same difference of exit counts.
On an even shore of width six the difference must be zero.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {z : V → Bool}

private theorem counts (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hp : Proper g k)
    (S : Finset V) (d : Fin 4) (b : Bool) :
    (S.filter fun v => z v = b).card = (edges k d ∩ inside g S).card +
      (edges k d ∩ Ten.ports g z S b).card := by
  let q (v : V) := if v ∈ S ∧ z v = b then 1 else 0
  have h := Ten.star_degree (fun e h => hz e (congrArg z h)) (edges k d) q
  simp only [hp.star,one_mul] at h
  have hm : (S.filter fun v => z v = b).card = ∑ v, q v := by
    have h' : S = univ.filter fun v => v ∈ S := by simp
    conv_lhs => rw [h',filter_filter,card_filter]
  rw [hm,← h]
  simp only [Ten.ports,inside,border,inter_filter,inter_univ,filter_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have ha := hz e
  unfold q Ten.shade
  by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;> simp [h₁,h₂]
  revert ha
  generalize z (g e).1 = u
  generalize z (g e).2 = w
  cases u <;> cases w <;> cases b <;> decide

omit [Fintype V] in
private theorem two_sides (S : Finset V) (z : V → Bool) (k : E → Fin 4) (d : Fin 4) :
    (edges k d ∩ Ten.ports g z S false).card + (edges k d ∩ Ten.ports g z S true).card =
    (edges k d ∩ border g S).card := by
  simp only [Ten.ports,inter_filter]
  rw [card_filter,card_filter,← sum_add_distrib]
  simpa using sum_congr (s₁ := edges k d ∩ border g S) (s₂ := edges k d ∩ border g S) rfl
    (f := fun e => (if Ten.shade g z S e = false then 1 else 0 : ℕ) +
      if Ten.shade g z S e = true then 1 else 0)
    (g := fun _ => 1) (fun e _ => by dsimp; cases Ten.shade g z S e <;> decide)

theorem balanced (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hp : Proper g k)
    {S : Finset V} (hs : Even S.card) (hc : (border g S).card = 6) :
    (S.filter fun v => z v = false).card = (S.filter fun v => z v = true).card ∧
    ∀ d, 2 * (edges k d ∩ Ten.ports g z S false).card = (edges k d ∩ border g S).card := by
  have hsum := (color_sum k _).trans hc
  obtain ⟨d,hd⟩ : ∃ d, (edges k d ∩ border g S).card = 0 := by
    by_contra! he
    have hl : ∑ _d : Fin 4, 2 ≤ ∑ d, (edges k d ∩ border g S).card := by
      refine sum_le_sum fun d _ => ?_
      have := Nat.even_iff.mp (hp.color_parity hs d)
      have := he d
      omega
    rw [hsum] at hl
    simp at hl
  have h : (S.filter fun v => z v = false).card = (S.filter fun v => z v = true).card := by
    have := two_sides (g := g) S z k d
    rw [counts hz hp S d, counts hz hp S d]
    omega
  refine ⟨h,fun t => ?_⟩
  rw [counts hz hp S t,counts hz hp S t] at h
  have := two_sides (g := g) S z k t
  omega

theorem repeated_exit (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hp : Proper g k)
    {S : Finset V} (hs : Even S.card) (hc : (border g S).card = 6)
    {d : Fin 4} (hd : 4 ≤ (edges k d ∩ border g S).card) :
    (S.filter fun v => z v = false).card = (S.filter fun v => z v = true).card ∧
      (Ten.ports g z S false).card = 3 ∧ 2 ≤ (edges k d ∩ Ten.ports g z S false).card := by
  obtain ⟨hh,he⟩ := balanced hz hp hs hc
  have h : 2 * (Ten.ports g z S false).card = 6 := by
    rw [← color_sum k _,mul_sum,sum_congr rfl (fun i _ => he i),color_sum,hc]
  have := he d
  exact ⟨hh,by omega,by omega⟩

#print axioms repeated_exit

end
end RailBridge.OddRing
