import FiveCuts
import TreeMetric

namespace HalfCuts

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {U : V → V → V → ℝ}

/-- The three terminal cuts and their spare give six units or more. -/
theorem terminal_sends (hu : TripleWeights U)
    {A B C : Finset V} {L R : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hr : ∀ S ∈ R, large S) (hm : L.card = R.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j) :
    spare U A + spare U B + spare U C ≤ totalSpare U L ∧
      6 ≤ weigh U (sends A) + weigh U (sends B) + weigh U (sends C) +
        totalSpare U L := by
  have hs : totalSpare U L = totalSpare U (A ::ₘ B ::ₘ C ::ₘ R) := by
    refine totalSpare_eq hu (by simp; omega) ?_
    intro i j
    rw [hD]
    simp [lengthSum,add_assoc]
  have hsum : spare U A + spare U B + spare U C ≤ totalSpare U L := by
    rw [hs]
    have hn := totalSpare_nonneg hu R hr
    simp only [totalSpare, Multiset.map_cons, Multiset.sum_cons] at hn ⊢
    linarith
  exact ⟨hsum, by linarith [sends_lower hu ha, sends_lower hu hb, sends_lower hu hc]⟩

omit [Fintype V] in
/-- A terminal cut adds two to the sum of the distances from the vertex in that cut. -/
theorem terminal_leg {A B C : Finset V} {L R : Multiset (Finset V)}
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j) :
    (∀ i j l, i ∈ A → j ∉ A → l ∉ A →
      lengthSum L j l + 2 ≤ lengthSum L i j + lengthSum L i l) ∧
    (∀ i j l, i ∈ B → j ∉ B → l ∉ B →
      lengthSum L j l + 2 ≤ lengthSum L i j + lengthSum L i l) ∧
    (∀ i j l, i ∈ C → j ∉ C → l ∉ C →
      lengthSum L j l + 2 ≤ lengthSum L i j + lengthSum L i l) := by
  have one (X Y Z : Finset V)
      (h : ∀ i j, lengthSum L i j =
        across X i j + across Y i j + across Z i j + lengthSum R i j)
      (i j l : V) (hi : i ∈ X) (hj : j ∉ X) (hl : l ∉ X) :
      lengthSum L j l + 2 ≤ lengthSum L i j + lengthSum L i l := by
    have htri := lengthSum_triangle (Y ::ₘ Z ::ₘ R) j i l
    rw [length_symm (Y ::ₘ Z ::ₘ R) j i] at htri
    simp only [lengthSum_cons] at htri
    rw [h, h, h, show across X j l = 0 by simp [across,hj,hl],
      show across X i j = 1 by simp [across,hi,hj],
      show across X i l = 1 by simp [across,hi,hl]]
    omega
  exact ⟨one A B C hD, one B A C (by intro i j; rw [hD]; omega),
    one C A B (by intro i j; rw [hD]; omega)⟩

#print axioms terminal_sends
#print axioms terminal_leg

end
end HalfCuts
