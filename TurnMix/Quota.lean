import TurnMix.Price

/-!
# Change probabilities at a turn

A binary cycle that separates the two edges pairs the samples
of the uniform law. A proper coloring separates their colors.
Exactly four of the six color pairs then separate their memberships.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}
    {a b : E}

open scoped Classical

omit [Fintype V] [DecidableEq V] in
theorem even_half (h : EvenState g X) (ha : a ∈ X) (hb : b ∉ X) :
    2 * (∑ x ∈ allCycles g, jump (decide (a ∈ selected x)) (decide (b ∈ selected x))) =
      (allCycles g).card := by
  let y (e : E) := if e ∈ X then (1 : ZMod 2) else 0
  have hy : Binary.Flow g y := by
    intro f
    simp only [y,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
      Binary.diff,CharTwo.sub_eq_add]
    exact h f
  let u (x : E → ZMod 2) := jump (decide (a ∈ selected x)) (decide (b ∈ selected x))
  let t (x : E → ZMod 2) (e) := y e + x e
  have ht {x} (hx : x ∈ allCycles g) : t x ∈ allCycles g :=
    mem_filter.mpr ⟨mem_univ _,hy.add (mem_filter.mp hx).2⟩
  have hi : Function.Involutive t := fun x => by
    funext e
    simp [t,← add_assoc,CharTwo.add_self_eq_zero]
  have he : ∑ x ∈ allCycles g, u x = ∑ x ∈ allCycles g, u (t x) :=
    (sum_bij (fun x _ => t x) (fun _ h => ht h) (fun _ _ _ _ h => hi.injective h)
      (fun x h => ⟨t x,ht h,hi x⟩) (fun _ _ => rfl)).symm
  have hh (x : E → ZMod 2) : u x + u (t x) = 1 := by
    simp only [u,selected,mem_filter,mem_univ,true_and,t,y,if_pos ha,if_neg hb,zero_add]
    generalize x a = z
    generalize x b = w
    revert z w
    decide
  change 2 * (∑ x ∈ allCycles g, u x) = _
  rw [two_mul]
  calc
    _ = ∑ x ∈ allCycles g, (u x + u (t x)) := by rw [sum_add_distrib,← he]
    _ = _ := by simp [hh]

omit [Fintype V] [DecidableEq V] in
private theorem four_choices (k : E → Fin 4) (h : k a ≠ k b) :
    (∑ i : Duo, jump (decide (a ∈ factor k i)) (decide (b ∈ factor k i))) = 4 := by
  have h₁ := use_one (k a)
  have h₂ := use_one (k b)
  have h₃ := use_two h
  rw [card_filter] at h₁ h₂ h₃
  have ht : (∑ i : Duo, jump (decide (a ∈ factor k i)) (decide (b ∈ factor k i))) +
      2 * (∑ i : Duo, if k a ∈ i.val ∧ k b ∈ i.val then 1 else 0) =
      (∑ i : Duo, if k a ∈ i.val then 1 else 0) + ∑ i : Duo, if k b ∈ i.val then 1 else 0 := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : k a ∈ i.val <;> by_cases hb : k b ∈ i.val <;> simp [ha,hb,jump]
  omega

omit [Fintype V] in
theorem coloring_thirds (ha : a ∈ star g v) (hb : b ∈ star g v) (hne : a ≠ b) :
    3 * (∑ k : Coloring g, jump (decide (a ∈ firstPair k.val)) (decide (b ∈ firstPair k.val))) =
      2 * Fintype.card (Coloring g) := by
  let f (S : Finset E) := jump (decide (a ∈ S)) (decide (b ∈ S))
  have h : ∑ k : Coloring g, ∑ i : Duo, f (factor k.val i) = ∑ _ : Coloring g, 4 :=
    sum_congr rfl fun k _ => four_choices k.val (fun hh =>
      hne (colors_inj k.property v ha hb hh))
  rw [sum_comm] at h
  simp_rw [color_sum g f] at h
  rw [sum_const,smul_eq_mul,card_univ,duo_card,sum_const,smul_eq_mul,card_univ] at h
  unfold f at h
  omega

#print axioms even_half
#print axioms coloring_thirds

end
end RailBridge.FactorSwap
