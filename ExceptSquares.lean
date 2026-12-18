import OrbitParity

/-!
# Parity after the transfer of square edges

At a marked square, the second walk gives its first-pairing edge to
the third walk. A cycle of the other pairing must then have an even
number of outgoing labels at unmarked squares.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

include hb in
theorem outside_parity (s : V → Bool) (D : Finset V)
    (he : ∀ i, Even (((orbit b i).filter fun j => j.1 ∉ D).card)) :
    let P := univ.filter fun i : V × Bool => i.2 = s i.1 ∧ i.1 ∉ D
    ∃ T Q : Finset (V × Bool),
      (∀ f : V × Bool → ZMod 2, (∑ i ∈ P, (f i + f (a i))) = ∑ i ∈ T, f i) ∧
      ∀ f : V × Bool → ZMod 2, ((∑ i ∈ Q, (f i + f (b i))) = ∑ i ∈ T, f i) ∧
        ((∑ i ∈ Qᶜ, (f i + f (b i))) = ∑ i ∈ T, f i) := by
  intro P
  apply perm_shared_boundary
  intro f hf
  let U := univ.filter fun i : V × Bool => i.1 ∉ D
  have hU (i) : Even ((orbit b i ∩ U).card) := by
    have h : orbit b i ∩ U = (orbit b i).filter (fun j => j.1 ∉ D) := by
      ext j
      simp [U]
    rw [h]
    exact he i
  obtain ⟨J,hJ⟩ := perm_boundary b U hU
  have hx (v j) : f (a (v,j)) = f (v,!j) := by simpa [hb] using (hf (v,!j)).symm
  have hsum : (∑ i ∈ P, (f i + f (a i))) = ∑ i ∈ U, f i := by
    simp only [P, U, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    by_cases hd : v ∈ D
    · simp [hd]
    · rcases Bool.eq_false_or_eq_true (s v) with h | h <;>
        simp [Fintype.sum_bool, hx, h, hd, add_comm]
  rw [hsum, ← (hJ f).1]
  exact sum_eq_zero fun i _ => by
    rw [← hf]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _

#print axioms outside_parity

end
end RailBridge
