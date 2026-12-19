import PentConnected
import PentBudget
import PentDegree
import MixedFourThirds

/-!
# Four thirds for one pentagon, triangles and squares

A rotation of the pentagon keeps a tight cut for each pinned square.
Three triangles replace the pentagon in the law on the unit edges and square sides.
The last step uses a path on the pentagon.
-/

namespace SquareAxes

open Finset FractionalCuts Pent RailBridge.Subdivision TSPRealTours

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype T]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

omit [Fintype I] [Fintype T] in
theorem OnePentagon.three_le (h : OnePentagon v t p x) : 3 ≤ Fintype.card V := by
  have hh := Fintype.card_le_of_injective p h.inj
  rw [Fintype.card_fin] at hh
  omega

private theorem OnePentagon.cover_aligned (h : OnePentagon v t p x)
    (hr : Rigid v x)
    (hp : ∀ i, Pinned v x i → ∃ f, Pins v x i f ∧ preserves (f ∘ p)) :
    ChordLift.Covered x := by
  classical
  have hy := h.mixed h.expand_feasible
  have hn : 3 ≤ Fintype.card (V ⊕ Fin 4) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have hs (i) (hi : Pinned (squares v) (expand p x) i) :
      ∃ d, Terminal (squares v) (triangles t p) (expand p x) i d := by
    obtain ⟨f,hf,hi,hz⟩ := hi
    obtain ⟨d,hd⟩ := (shift_cases _).resolve_left hi
    exact ⟨d,hy.terminal_cut hn hf hd hz⟩
  obtain ⟨a,L,hroot,ht⟩ := hy.mixed_selection (.inl (p 2)) (h.expand_rigid hr hp) hs
  obtain ⟨J,_,_,D,M,hw⟩ := hy.initial_law hn a
  obtain ⟨J',_,_,E,N,he,ha⟩ := hw.tune_all L hy.toFrame (L.coupling hy hn ht)
  exact he.cover_walks L.root x (fun j => Pent.walk L t (E j) (N j))
    (fun j => Pent.walk_symm hy L (he.valid j))
    (fun j => Pent.walk_zero h hy L (E j) (N j))
    (fun j => Pent.walk_even h hy L (he.valid j))
    (fun j z => Pent.walk_connected h hy L hroot ht (he.valid j) z (fun i hi => (ha i hi).aligned j))
    (Pent.walk_bound h hy he L ha) (fun j => Pent.walk_unit h hy L (E j) (N j))

theorem OnePentagon.covered (h : OnePentagon v t p x) : ChordLift.Covered x := by
  classical
  apply h.covered_of_rigid h.three_le
  intro K _ w y h' hr
  obtain ⟨r,hp⟩ := h'.choose_rotation
  exact (h'.rotate r).cover_aligned hr hp

theorem OnePentagon.walk_budget (h : OnePentagon v t p x) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k :=
  h.covered.budget

theorem OnePentagon.exact_walks (h : OnePentagon v t p x) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3*k) → V → V → ℕ,
      (∀ j u w, f j u w = f j w u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      ∀ u w, ((∑ j, f j u w : ℕ) : ℝ) = 4 * k * x u w :=
  h.exact_walks_of_half h.three_le h.covered (by
    intro u w hp hq
    rcases h.support u w hp hq with
      ⟨i,a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨i,a,b,hab,rfl,rfl⟩ | ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact h.half i a
    · rw [h.feasible.symm,h.half]
    · exact h.tri i a b hab
    · exact h.pent i
    · rw [h.feasible.symm,h.pent])

theorem OnePentagon.tours (h : OnePentagon v t p x) (r : V) :
    ∃ k : ℕ, 0 < k ∧ EqualTours r x k := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget
  exact ⟨k,hk,hw.equalTours h.three_le r hk⟩

theorem OnePentagon.four_thirds (h : OnePentagon v t p x) (r : V)
    (c : V → V → ℝ) (hc : ∀ u w, c u w = c w u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u w z, c u z ≤ c u w + c w z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget
  exact hw.metric h.three_le r hk c hc hz ht

#print axioms OnePentagon.three_le
#print axioms OnePentagon.covered
#print axioms OnePentagon.walk_budget
#print axioms OnePentagon.exact_walks
#print axioms OnePentagon.tours
#print axioms OnePentagon.four_thirds

end
end SquareAxes
