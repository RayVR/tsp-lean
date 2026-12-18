import RailPoint

/-!
# Cost of the four edges at each square

The order of the two incoming arcs has no effect on the sum.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V X : Type} [Fintype V] (p : Equiv.Perm (V × Bool))
    (r : X) (L : V × Bool → List X)

/-- Each square joins each of the two outgoing tails to each of the two incoming heads. -/
def directedSquareValue (c : X → X → ℝ) : ℝ :=
  (∑ i, line c (L i)) +
    (∑ i, ∑ j : Bool, c (H r L i) (D r L (p (i.1,j)))) / 2

theorem directed_square_value (a b : Equiv.Perm (V × Bool))
    (hp : ∀ i, (a.symm i).1 = (p.symm i).1) (hb : ∀ v j, b (v,j) = a (v,!j))
    (c : X → X → ℝ) :
    portValue r c L a b (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true) =
      directedSquareValue p r L c := by
  let w := fun i j => c (H r L i) (D r L j)
  have hi (v : V) (j : Bool) :
      a (v,j) = p (v,(p.symm (a (v,j))).2) := by
    have h : (p.symm (a (v,j))).1 = v := by rw [← hp, a.symm_apply_apply]
    exact (p.apply_symm_apply (a (v,j))).symm.trans
      (congrArg p (Prod.ext h rfl))
  have hsum (i : V × Bool) :
      w i (a i) + w i (b i) = ∑ j : Bool, w i (p (i.1,j)) := by
    obtain ⟨v,j⟩ := i
    have hn : (p.symm (a (v,j))).2 ≠ (p.symm (a (v,!j))).2 := by
      intro h
      have he := (hi v j).trans ((congrArg (fun u => p (v,u)) h).trans (hi v (!j)).symm)
      have := congrArg Prod.snd (a.injective he)
      simp at this
    rw [hb, hi v j, hi v (!j), Fintype.sum_bool]
    cases h : (p.symm (a (v,j))).2 <;> cases h' : (p.symm (a (v,!j))).2 <;>
      simp [h,h',add_comm] at hn ⊢
  unfold portValue directedSquareValue
  simp only [RailMixture.tip, Bool.false_eq_true, if_false, if_true]
  rw [← sum_add_distrib]
  exact congrArg (fun z : ℝ => (∑ i, line c (L i)) + z / 2) (sum_congr rfl (fun i _ => hsum i))

#print axioms directed_square_value

end
end RailBridge
