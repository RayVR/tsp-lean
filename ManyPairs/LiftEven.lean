import ManyPairs.LocalStars
import CycleMidpoint.Blocks

/-!
# Lift an even state through marked splits

The connector records the parity of the physical edges at each split pair.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V} {v : J → V}
    {M : J → Finset E} {D : Finset E}

/-- Even incidence at each vertex implies even parity on all cuts. -/
theorem even_of_even_degrees {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {h : F → W × W} {A : Finset F}
    (ha : ∀ x, Even (A ∩ star h x).card) : EvenState h A := by
  intro f
  simp_rw [edge_sum_star]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  have hs :
      (∑ e ∈ A, if decide ((h e).1 = x) ≠ decide ((h e).2 = x) then f x else 0) =
        ((A ∩ star h x).card : ZMod 2) * f x := by
    rw [← filter_mem_eq_inter,card_eq_sum_ones,Nat.cast_sum,sum_filter,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases hx : e ∈ star h x <;> simp [hx,star] at *
  rw [hs,(ZMod.eq_zero_iff_even.mpr (ha x)),zero_mul]

theorem manySplit_lift
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (he : EvenState g D) :
    ∃ Y : Finset (E ⊕ J), EvenState (manySplit g v M) Y ∧
      (∀ e, Sum.inl e ∈ Y ↔ e ∈ D) ∧
      (∀ j, Sum.inr j ∈ Y ↔ Odd (D ∩ M j).card) := by
  let Y : Finset (E ⊕ J) := univ.filter fun z =>
    match z with
    | .inl e => e ∈ D
    | .inr j => Odd (D ∩ M j).card
  have hY : EvenState (manySplit g v M) Y := by
    apply even_of_even_degrees
    rintro (x|j)
    · by_cases hx : ∃ j, v j = x
      · obtain ⟨j,rfl⟩ := hx
        rw [manySplit_other_star hl v M hv j]
        have hdegree := CycleMidpoint.degree_even he (v j)
        have hcard :
            (Y ∩ insert (Sum.inr j)
              (((star g (v j)) \ M j).image (Sum.inl : E → E ⊕ J))).card =
              (if Odd (D ∩ M j).card then 1 else 0) +
                (D ∩ (star g (v j) \ M j)).card := by
          by_cases ho : Odd (D ∩ M j).card
          · have hset : Y ∩ insert (Sum.inr j)
                (((star g (v j)) \ M j).image (Sum.inl : E → E ⊕ J)) =
                insert (Sum.inr j)
                  ((D ∩ (star g (v j) \ M j)).image (Sum.inl : E → E ⊕ J)) := by
              ext z
              rcases z with e|i <;> simp [Y,ho]
            rw [hset,card_insert_of_not_mem (by simp),
              card_image_of_injective _ Sum.inl_injective]
            simp [ho,add_comm]
          · have hset : Y ∩ insert (Sum.inr j)
                (((star g (v j)) \ M j).image (Sum.inl : E → E ⊕ J)) =
                (D ∩ (star g (v j) \ M j)).image (Sum.inl : E → E ⊕ J) := by
              ext z
              rcases z with e|i <;> simp [Y,ho]
            rw [hset,card_image_of_injective _ Sum.inl_injective]
            simp [ho]
        rw [hcard]
        rw [Nat.even_add]
        have hsplit : (D ∩ star g (v j)).card =
            (D ∩ M j).card + (D ∩ (star g (v j) \ M j)).card := by
          rw [← card_union_of_disjoint]
          · congr 1
            ext e
            by_cases heD : e ∈ D
            · by_cases hem : e ∈ M j
              · simp [heD,hem,(hm j).1 hem]
              · simp [heD,hem]
            · simp [heD]
          · exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
        rw [hsplit,Nat.even_add] at hdegree
        by_cases ho : Odd (D ∩ M j).card
        · have hpair : ¬Even (D ∩ M j).card := Nat.not_even_iff_odd.mpr ho
          have hrest : ¬Even (D ∩ (star g (v j) \ M j)).card :=
            fun h => hpair (hdegree.mpr h)
          simp [ho,hpair,hrest]
        · have hpair : Even (D ∩ M j).card := Nat.not_odd_iff_even.mp ho
          have hrest : Even (D ∩ (star g (v j) \ M j)).card := hdegree.mp hpair
          simp [ho,hpair,hrest]
      · rw [manySplit_full_star hl v M x (by simpa using hx)]
        have hcard :
            (Y ∩ (star g x).image (Sum.inl : E → E ⊕ J)).card =
              (D ∩ star g x).card := by
          have hset : Y ∩ (star g x).image (Sum.inl : E → E ⊕ J) =
              (D ∩ star g x).image (Sum.inl : E → E ⊕ J) := by
            ext z
            rcases z with e|i <;> simp [Y]
          rw [hset,card_image_of_injective _ Sum.inl_injective]
        rw [hcard]
        exact CycleMidpoint.degree_even he x
    · rw [manySplit_mark_star hl v M hm hv j]
      have hcard :
          (Y ∩ insert (Sum.inr j) ((M j).image (Sum.inl : E → E ⊕ J))).card =
            (if Odd (D ∩ M j).card then 1 else 0) + (D ∩ M j).card := by
        by_cases ho : Odd (D ∩ M j).card
        · have hset : Y ∩ insert (Sum.inr j)
              ((M j).image (Sum.inl : E → E ⊕ J)) =
              insert (Sum.inr j) ((D ∩ M j).image (Sum.inl : E → E ⊕ J)) := by
            ext z
            rcases z with e|i <;> simp [Y,ho]
          rw [hset,card_insert_of_not_mem (by simp),
            card_image_of_injective _ Sum.inl_injective]
          simp [ho,add_comm]
        · have hset : Y ∩ insert (Sum.inr j)
              ((M j).image (Sum.inl : E → E ⊕ J)) =
              (D ∩ M j).image (Sum.inl : E → E ⊕ J) := by
            ext z
            rcases z with e|i <;> simp [Y,ho]
          rw [hset,card_image_of_injective _ Sum.inl_injective]
          simp [ho]
      rw [hcard,Nat.even_add]
      by_cases ho : Odd (D ∩ M j).card
      · simp [ho,Nat.not_even_iff_odd.mpr ho]
      · simp [ho,Nat.not_odd_iff_even.mp ho]
  refine ⟨Y,hY,?_,?_⟩
  · intro e
    simp [Y]
  · intro j
    simp [Y]

#print axioms manySplit_lift

end
end RailBridge.Paired
