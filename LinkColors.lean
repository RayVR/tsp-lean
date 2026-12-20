import LinkCore

/-!
# Connect a flat response between two shores

Two edges connect the inner ports of the two shores.
Each shore uses the complement of its edge set.
The outer ports on the left then change between the two parity states.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

variable {S H : Finset E} {T J : Finset F}

private lemma compl_sum {E : Type} [Fintype E] [DecidableEq E]
    (S : Finset E) (φ : E → ZMod 2) {s : ZMod 2} (htot : (∑ e, φ e) = s) :
    (∑ e ∈ Sᶜ, φ e) = s + ∑ e ∈ S, φ e := by
  rw [← htot, ← sum_add_sum_compl S]
  ring_nf
  simp [mul_two, CharTwo.add_self_eq_zero]

theorem link_flat {t : Bool}
    (hL : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p))
    (hR : ∀ f : W → ZMod 2, (∑ e, (f (h e).1 + f (h e).2)) = ∑ p, f (b p))
    (hl : Response g (ends a 0) t S H) (hr : Response h (ends b 0) false T J) (m : Bool) :
    ∃ U, Response (link g a h b) (ends (rim a b) 0) (!t) U (H.disjSum (J.disjSum {m})) := by
  refine ⟨Sᶜ.disjSum (Tᶜ.disjSum univ), ?_, ?_, ?_⟩
  · exact link_connected (k := m) hl.blue hr.blue
      (fun e he => by simp at he ⊢; exact he)
      (fun e he => by simp at he ⊢; exact he)
      (by simp)
  · exact link_connected (k := m) hl.red hr.red
      (fun e he => by simp at he ⊢; exact he)
      (fun e he => by simp at he ⊢; exact he)
      (by simp)
  · intro f
    rw [link_sum]
    simp only [link]
    rw [compl_sum S _ (hL (fun v => f (.inl v))), compl_sum T _ (hR (fun w => f (.inr w))),
      hl.parity (fun v => f (.inl v)), hr.parity (fun w => f (.inr w))]
    cases t <;> simp only [ends, mate, rim, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
    · ring_nf
      simp [mul_two, CharTwo.add_self_eq_zero]

#print axioms link_flat

end RailBridge.TwoPort

/-!
# Connect two responses across two shores

Each shore supplies an odd response on one inner port.
One edge connects the red sets. The other edge connects the blue sets.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

variable {S H : Finset E} {T J : Finset F}

private theorem right_sum {i j : Fin 3}
    (hR : ∀ f : W → ZMod 2, (∑ e, (f (h e).1 + f (h e).2)) = ∑ p, f (b p))
    (hr : Response h (ends b j) false T J) (f : W → ZMod 2) :
    (∑ e ∈ (if i = j then T else Tᶜ), (f (h e).1 + f (h e).2)) =
      (if i = j then 0 else ∑ p, f (b p)) + (f (ends b j false) + f (ends b j true)) := by
  have hp : (∑ e ∈ T, (f (h e).1 + f (h e).2)) = f (ends b j false) + f (ends b j true) := by
    simpa using hr.parity f
  split_ifs
  · simp [hp]
  · rw [← hR f, ← sum_add_sum_compl T, hp]
    ring_nf
    simp [mul_two, CharTwo.add_self_eq_zero]

theorem link_across {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (hR : ∀ f : W → ZMod 2, (∑ e, (f (h e).1 + f (h e).2)) = ∑ p, f (b p))
    (hl : Response g (ends a i) false S H) (hr : Response h (ends b j) false T J) :
    ∃ U, Response (link g a h b) (ends (rim a b) (across i j)) false U
      (H.disjSum (J.disjSum ∅)) := by
  let T' : Finset F := if i = j then T else Tᶜ
  refine ⟨S.disjSum (T'.disjSum {(mate i).2}), ?_, ?_, ?_⟩
  · have hT : Connected h (T' ∪ J) := by
      dsimp [T']; split_ifs
      · exact hr.red
      · exact hr.blue
    refine link_connected (k := (mate i).2) hl.red hT ?_ ?_ (by simp)
    · intro e he; simpa using he
    · intro e he; simpa using he
  · have hT : Connected h (T'ᶜ ∪ J) := by
      dsimp [T']; split_ifs
      · exact hr.blue
      · simpa using hr.red
    refine link_connected (k := !(mate i).2) hl.blue hT ?_ ?_ (by simp)
    · intro e he; simpa using he
    · intro e he; simpa using he
  · intro f
    rw [link_sum]
    simp only [link, sum_singleton, Bool.false_eq_true, ↓reduceIte]
    have hl' : (∑ e ∈ S, (f (.inl (g e).1) + f (.inl (g e).2))) =
        f (.inl (ends a i false)) + f (.inl (ends a i true)) := by
      simpa using hl.parity (fun v => f (.inl v))
    rw [hl', right_sum hR hr (fun w => f (.inr w))]
    fin_cases i <;> try exact absurd rfl hi
    all_goals fin_cases j <;> try exact absurd rfl hj
    all_goals
      simp [ends, mate, rim, across, Fintype.sum_prod_type, Fintype.sum_bool]
      ring_nf
      simp [mul_two, CharTwo.add_self_eq_zero]

#print axioms link_across

end RailBridge.TwoPort
