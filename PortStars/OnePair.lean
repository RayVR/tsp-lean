import PortStars.Links

/-!
# An extension for one complementary pair on the quotient

Give the same colors to the links in all three prescriptions.
Use a uniform choice of the three extensions on the full graph.
The mean excess on the links is unchanged in the upper bound.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank CycleMixture
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [Fintype I] [DecidableEq I] in
theorem excess_ranks [Nonempty V] (hc : Connected g univ) (P : Finset E) (x : E → Bool) :
    pairExcess g Pᶜ (color x true) = ∑ b, (repairRank g (color x b) P : ℝ) := by
  have he : univ \ color x true = color x false := by
    ext e
    cases he : x e <;> simp [color,he]
  rw [pairExcess,he,parts_repair hc,parts_repair hc,Fintype.sum_bool]
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
private theorem same_excess [Nonempty I] (hc : Connected (Prod.map l l ∘ g) univ)
    (X : Finset ↥(changes g l)) {x : E → Bool} (hx : color x true = X.image Subtype.val)
    (P : Finset E) :
    (∑ b, (repairRank (Prod.map l l ∘ g) (color x b) (P ∩ changes g l) : ℝ)) =
      pairExcess (linkGraph g l) (P.subtype (· ∈ changes g l))ᶜ X := by
  have ha : ((P ∩ changes g l)ᶜ).subtype (· ∈ changes g l) =
      (P.subtype (· ∈ changes g l))ᶜ := by
    ext e
    simp [e.property]
  have hb : (X.image Subtype.val).subtype (· ∈ changes g l) = X := by
    ext e
    rw [mem_subtype,mem_image]
    exact ⟨fun ⟨z,hz,he⟩ => Subtype.ext he ▸ hz,fun h => ⟨e,h,rfl⟩⟩
  rw [← excess_ranks hc,hx,link_excess,ha,hb]

/-- Three choices keep all colors on the links. For all paid sets
they add at most one sixth of the internal allowance on average. -/
theorem lift_one_pair [Nonempty V] (hg : Quartic g) (hl : Function.Surjective l)
    (hr : ∀ i, Responds g (block l i))
    (X : Finset ↥(changes g l)) (he : EvenState (linkGraph g l) X) :
    ∃ Y : Fin 3 → Finset E,
      (∀ j, EvenState g (Y j)) ∧ (∀ j, (Y j).subtype (· ∈ changes g l) = X) ∧
      ∀ P : Finset E,
        2 * (∑ j, pairExcess g Pᶜ (Y j)) ≤
          6 * pairExcess (linkGraph g l) (P.subtype (· ∈ changes g l))ᶜ X +
          ∑ i, (((inside g (block l i) ∩ P).card - 1 : ℕ) : ℝ) := by
  letI : Nonempty I := Nonempty.map l inferInstance
  let x (e : E) := decide (e ∈ X.image Subtype.val)
  have hx : color x true = X.image Subtype.val := by ext; simp [color,x]
  obtain ⟨p,hp,ha,hb⟩ := lift_rank hg hl hr (fun _ => x) (fun _ => by
    rw [hx]
    exact link_even he)
  refine ⟨fun j => color (p j) true,fun j => hp j true,fun j => ?_,fun P => ?_⟩
  · ext e
    have hh := ha j e.val (mem_filter.mp e.property).2
    simp only [mem_subtype,color,mem_filter,mem_univ,true_and,hh,x,decide_eq_true_eq,mem_image]
    exact ⟨fun ⟨z,hz,he⟩ => Subtype.ext he ▸ hz,fun h => ⟨e,h,rfl⟩⟩
  have hc := connected_of_four_cuts hg.cuts
  have hq := quotient_connected hl hc
  have h := hb P
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  dsimp only at h
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc] at h
  norm_num only [Nat.reduceMul] at h
  simp_rw [excess_ranks hc]
  rw [← same_excess hq X hx]
  exact_mod_cast h

#print axioms lift_one_pair

end
end RailBridge.SixBlock
