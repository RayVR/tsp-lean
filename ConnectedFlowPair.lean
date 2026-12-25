import SquarePacking
import UniformRank.Reflection

/-!
# Connected support with two binary flows

Pack three connected sets with at most two copies of each edge.
Two sets can correct the parity of the bits outside them.
The third set stays in the support. A minimum cut of three suffices.
-/

namespace RailBridge.Binary

open Finset

local notation "𝔽" => ZMod 2
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Prescribe the flow outside a connected spanning set. -/
theorem flow_on_complement {A : Finset E} (h : Connected g A) (x : E → 𝔽) :
    ∃ z : E → 𝔽, Flow g z ∧ ∀ e ∉ A, z e = x e := by
  let q (v) := ∑ e ∈ Paired.star g v, x e
  have hq (u : V → 𝔽) (hu : ∀ e ∈ univ \ Aᶜ, diff g u e = 0) :
      ∑ v, q v * u v = 0 := by
    have he := Turns.label_const h u
      (fun e he => sub_eq_zero.mp (hu e (by simp [he])))
    unfold q
    rw [star_boundary]
    exact sum_eq_zero fun e _ => mul_eq_zero_of_right _ (sub_eq_zero.mpr (he _ _))
  obtain ⟨y,hy,hu⟩ := Uniform.marked_boundary (g := g) Aᶜ q hq
  refine ⟨fun e => x e + y e,fun u => ?_,fun e he => by simp only [hy _ (mem_compl.mpr he),add_zero]⟩
  simp only [add_mul,sum_add_distrib,hu,q,star_boundary,CharTwo.add_self_eq_zero]

variable [Nonempty V]

/-- The two flows together meet every cut. Individual edges can have two zero bits. -/
theorem connected_support_of_three (h3 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
    3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    ∃ s t : E → 𝔽, Flow g s ∧ Flow g t ∧ Connected g (univ.filter fun e => s e = 1 ∨ t e = 1) := by
  obtain ⟨A,hA,ha⟩ := square_packing g h3
  obtain ⟨s,hs,hse⟩ := flow_on_complement (hA 0) (fun _ => 1)
  obtain ⟨t,ht,hte⟩ := flow_on_complement (hA 1) (fun _ => 1)
  refine ⟨s,t,hs,ht,connected_mono (hA 2) fun e he => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  obtain ⟨i,hi⟩ := ha e
  fin_cases i
  · exact .inl (hse e hi)
  · exact .inr (hte e hi)
  exact (hi he).elim

/-- With minimum cut four a single flow suffices. -/
theorem connected_support_of_four (h4 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
    4 ≤ boundary g f) :
    ∃ s : E → 𝔽, Flow g s ∧ Connected g (univ.filter fun e => s e = 1) := by
  obtain ⟨_,A,hA,ha⟩ := Paired.two_connections h4
  obtain ⟨s,hs,hse⟩ := flow_on_complement (hA 0) (fun _ => 1)
  refine ⟨s,hs,connected_mono (hA 1) fun e he => mem_filter.mpr ⟨mem_univ _,hse e ?_⟩⟩
  intro hz
  have hem := ha e
  rw [card_filter,Fin.sum_univ_two,if_pos hz,if_pos he] at hem
  omega

#print axioms flow_on_complement
#print axioms connected_support_of_three
#print axioms connected_support_of_four

end RailBridge.Binary
