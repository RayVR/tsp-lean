import SixBlocks.Response
import SixBlocks.Projection
import CycleMidpoint.Blocks

/-!
# Repair ranks from the quotient

Choose the boundary colors on the quotient first. Each block extends
the three choices. At each price level the increase in twice the sum
of deficits leaves one edge free in each block with paid edges.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype I] [DecidableEq I] in
theorem quotient_connected (hl : Function.Surjective l) (hall : Connected g univ) :
    Connected (Prod.map l l ∘ g) univ := by
  intro f hf a b
  obtain ⟨v,rfl⟩ := hl a
  obtain ⟨w,rfl⟩ := hl b
  exact hall (f ∘ l) hf v w

omit [DecidableEq E] [Fintype I] in
theorem quotient_star (g : E → V × V) (l : V → I) (i : I) :
    star (Prod.map l l ∘ g) i = border g (block l i) := by
  ext e
  simp [Paired.star,mem_border]

omit [Fintype I] [DecidableEq E] in
private theorem agree {x : Fin 3 → E → Bool} {y : I → Fin 3 → E → Bool}
    (h : ∀ i j e, e ∈ border g (block l i) → y i j e = x j e) {i : I} {e : E}
    (he : l (g e).1 = i ∨ l (g e).2 = i) (j : Fin 3) :
    y (l (g e).1) j e = y i j e := by
  rcases he with h₁|h₂
  · rw [h₁]
  by_cases h₁ : l (g e).1 = i
  · rw [h₁]
  rw [h _ _ _ (by simp [mem_border,h₂,Ne.symm h₁]),h i _ _ (by simp [mem_border,h₂,h₁])]

/-- Each prescription remains unchanged between blocks. Internal edges
pay for all additional deficits. The quotient rows can be disconnected. -/
theorem lift_rank [Nonempty V] (hg : Quartic g)
    (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (x : Fin 3 → E → Bool) (hx : ∀ j, EvenState (Prod.map l l ∘ g) (color (x j) true)) :
    ∃ p : Fin 3 → E → Bool, (∀ j b, EvenState g (color (p j) b)) ∧
      (∀ j e, l (g e).1 ≠ l (g e).2 → p j e = x j e) ∧
      ∀ P : Finset E,
        2 * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) ≤
        2 * (∑ i : Fin 3 × Bool,
          repairRank (Prod.map l l ∘ g) (color (x i.1) i.2) (P ∩ changes g l)) +
        ∑ t, ((inside g (block l t) ∩ P).card - 1) := by
  have hall := connected_of_four_cuts hg.cuts
  have hc := quotient_connected hl hall
  choose y hy he hb using fun i => hr i x (fun j => by
    rw [← quotient_star]
    exact CycleMidpoint.degree_even (hx j) i)
  let p j e := y (l (g e).1) j e
  have hlink (j e) (hn : l (g e).1 ≠ l (g e).2) : p j e = x j e :=
    hy _ _ _ (by simp [mem_border,Ne.symm hn])
  have hpar (j) : Parity g (p j) := by
    intro v
    rw [← count_true]
    have heq : color (p j) true ∩ star g v = color (y (l v) j) true ∩ star g v := by
      ext e
      by_cases h : e ∈ star g v
      · have h' : l (g e).1 = l v ∨ l (g e).2 = l v :=
          ((star_ends.mp h).2).imp (congrArg l) (congrArg l)
        simp [h,color,p,agree hy h' j]
      simp [h]
    rw [heq]
    exact he _ _ v (mem_block.mpr rfl)
  refine ⟨p,fun j b => even_color (hpar j) hg b,hlink,fun P => ?_⟩
  let X (i : Fin 3 × Bool) := color (p i.1) i.2
  let Z (i : Fin 3 × Bool) := color (x i.1) i.2
  let Q := P ∩ changes g l
  choose f hf hd using fun i => repair_rank_labels hall (X i) P
  have hloc (t) : 2 * (∑ i, (((block l t).image (f i)).card - 1)) ≤
      (inside g (block l t) ∩ P).card - 1 := by
    apply hb t
    intro i e he' h
    apply hf
    have hv : l (g e).1 = t := mem_block.mp (mem_inside.mp he').1
    simpa [X,color,p,hv] using h
  have hfull (i) : repairRank g (X i) P ≤
      repairRank (Prod.map l l ∘ g) (Z i) Q +
        ∑ t, (((block l t).image (f i)).card - 1) := by
    rw [← hd]
    apply contract_price hl hc
    intro e he' hn
    apply hf
    simpa [X,Z,color,hlink _ _ hn] using he'
  have ha := sum_le_sum (s := univ) (fun i _ => hfull i)
  have ht := sum_le_sum (s := univ) (fun t _ => hloc t)
  rw [sum_add_distrib] at ha
  rw [← mul_sum,sum_comm (s := (univ : Finset I))] at ht
  exact (Nat.mul_le_mul_left 2 ha).trans (by rw [mul_add];exact Nat.add_le_add_left ht _)

#print axioms lift_rank

end
end RailBridge.SixBlock
