import TurnJoins.Law

/-!
# Alignment at four ports

At fixed list size, the three counts of separation from port zero
determine the four state counts. A permutation and a color exchange
in each sample then give agreement at all four ports.
-/

namespace RailBridge.FactorSwap
open Finset Paired
noncomputable section

variable {V W E J K : Type} [DecidableEq V] [DecidableEq W] [Fintype E] [DecidableEq E]
    [Fintype J] [Fintype K] {g : E → Option V × Option V} {h : E → Option W × Option W}
    {X : Finset E} {m : ℕ} {x : J → E → Bool} {y : K → E → Bool} {a : Fin 4 → E}

private theorem state_total (u : J → Fin 4) :
    ∑ s, (univ.filter fun j => u j = s).card = Fintype.card J := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := u) fun _ _ => mem_univ _).symm

private theorem equal_states (u : J → Fin 4) (v : K → Fin 4)
    (hc : Fintype.card J = Fintype.card K)
    (he : ∀ s : Fin 3, (univ.filter fun j => u j = 0).card +
        (univ.filter fun j => u j = s.succ).card =
      (univ.filter fun j => v j = 0).card +
        (univ.filter fun j => v j = s.succ).card) (i : Fin 4) :
    (univ.filter fun j => u j = i).card = (univ.filter fun j => v j = i).card := by
  have hu := state_total u
  have hv := state_total v
  have h₁ := he 0
  have h₂ := he 1
  have h₃ := he 2
  simp only [Fin.sum_univ_four,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    show (2:Fin 3).succ = 3 by rfl] at hu hv h₁ h₂ h₃
  have h0 : (univ.filter fun j => u j = 0).card = (univ.filter fun j => v j = 0).card := by omega
  refine Fin.cases h0 (fun s => ?_) i
  have hs := he s
  rw [h0] at hs
  exact Nat.add_left_cancel hs

private theorem turn_states (ht : TurnList g X m x) (ha : Ports g a) (s : Fin 3) :
    (univ.filter fun j => cutState (x j ∘ a) = 0).card +
      (univ.filter fun j => cutState (x j ∘ a) = s.succ).card +
      (680 + 120 * jump (decide (a 0 ∈ X)) (decide (a s.succ ∈ X))) * m = 1200 * m := by
  have hp (i) : a i ∈ star g none := ha.2 ▸ mem_image_of_mem a (mem_univ i)
  rw [← ht.counts none (a 0) (hp _) (a s.succ) (hp _)
    (fun h => Fin.succ_ne_zero s (ha.1 h).symm),card_filter,card_filter,
    ← sum_add_distrib,← sum_add_distrib]
  have hh (j) : (if cutState (x j ∘ a) = 0 then 1 else 0 : ℕ) +
      (if cutState (x j ∘ a) = s.succ then 1 else 0) + jump (x j (a 0)) (x j (a s.succ)) = 1 := by
    have he : x j (a 0) = x j (a s.succ) ↔
        cutState (x j ∘ a) = 0 ∨ cutState (x j ∘ a) = s.succ :=
      state_same _ (ha.even (ht.even j)) s
    simp only [jump,he]
    by_cases hz : cutState (x j ∘ a) = 0
    · simp [hz,Ne.symm (Fin.succ_ne_zero s)]
    by_cases hs : cutState (x j ∘ a) = s.succ <;> simp [hz,hs]
  simp_rw [hh]
  simp [ht.size]

/-- Equal multipliers and a common reference on the four ports suffice. -/
theorem TurnList.matching (hu : TurnList g X m x) (hv : TurnList h X m y)
    (ha : Ports g a) (hb : Ports h a) :
    ∃ (e : J ≃ K) (b : J → Bool), ∀ j, ∀ d ∈ star g none, (x j d ^^ b j) = y (e j) d := by
  let u := fun j => cutState (x j ∘ a)
  let v := fun j => cutState (y j ∘ a)
  have he (s : Fin 4) : (univ.filter fun j => u j = s).card =
      (univ.filter fun j => v j = s).card := by
    refine equal_states u v (hu.size.trans hv.size.symm) (fun i => ?_) s
    exact Nat.add_right_cancel ((turn_states hu ha i).trans (turn_states hv hb i).symm)
  let t (s) : {j // u j = s} ≃ {j // v j = s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype,he])
  let e : J ≃ K := Equiv.ofFiberEquiv t
  choose b hflip using fun i => state_flip _ _ (ha.even (hu.even i)) (hb.even (hv.even (e i)))
    (Equiv.ofFiberEquiv_map t i).symm
  refine ⟨e,b,fun j d hd => ?_⟩
  rw [← ha.2] at hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact hflip j i

#print axioms TurnList.matching

end
end RailBridge.FactorSwap
