import RailRing.Tables

/-!
# Subtour feasibility for real slot weights

For a cut that keeps the ends of one rail together, open the ring at that rail.
The change at the last arc has zero cut cost. If each rail has its ends on different sides,
the rail steps alone pay for the cut.
-/

namespace RailRing
open Finset FractionalCuts CutObjectives RailBridge RailMixture TourHull
noncomputable section

variable {V : Type} {n : ℕ} [NeZero n] {w : Flow n} {L : Fin n → List V}

/-- Open the flow where the choice of the end has no effect on the cost of arrival. -/
theorem lap_bound (r : V) (L : Fin n → List V) (hw : Balanced w 1)
    (c : V → V → ℝ) (i : Fin n)
    (hi : ∀ z a b, c z (port r L i a) = c z (port r L i b)) :
    ∃ u, value r L (lap u) c ≤ value r L w c := by
  obtain ⟨u,v,hmatch,_,hc⟩ := PrismBarrier.ring_flow_support i w (arcCost r L c)
    hw.nonneg (hw.slot i) (fun j b _ => hw.state j b)
  refine ⟨u, ?_⟩
  rw [value_lap]
  apply add_le_add le_rfl
  apply le_trans _ hc
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  by_cases he : j+1 = i
  · unfold arcCost
    rw [he]
    exact hi _ _ _
  · rw [hmatch j he]

variable [Fintype V] [DecidableEq V]

private theorem dominates (h : Rails L) (r : V) (hw : Balanced w 1)
    (c : V → V → ℝ) (hs : ∀ s t, c s t = c t s) (i : Fin n)
    (hi : ∀ z a b, c z (port r L i a) = c z (port r L i b)) :
    ∃ y ∈ points r, objective c y ≤ objective c (table r L w) := by
  obtain ⟨u,hu⟩ := lap_bound r L hw c i hi
  exact ⟨_, h.point r u, by rw [table_objective _ _ _ hs, table_objective _ _ _ hs]; exact hu⟩

omit [Fintype V] [DecidableEq V] in
private theorem different_rail (h : Rails L) (v : V) : ∃ i, v ∉ L i := by
  obtain ⟨i,hi⟩ := h.cover v
  exact ⟨i+1,fun he => h.disjoint _ _ (PrismBarrier.add_one_ne_self h.size i) he hi⟩

private theorem table_diagonal (h : Rails L) (r : V) (hw : Balanced w 1) (v : V) :
    table r L w v v = 0 := by
  obtain ⟨i,hi⟩ := different_rail h v
  have hn (a : Bool) : port r L i a ≠ v := fun he => hi (he ▸ h.port_mem r i a)
  have h1 (z a b) : edgeInd v v z (port r L i a) = edgeInd v v z (port r L i b) := by
    simp [edgeInd,hn]
  have h2 (k : ℝ) : k * 0 ≤ k * table r L w v v := by
    obtain ⟨y,hy,he⟩ := dominates h r hw (fun s t => k * edgeInd v v s t)
      (fun s t => by dsimp only; rw [edgeInd_symm]) i (fun z a b => by dsimp only; rw [h1 z a b])
    rwa [objective_mul, objective_mul, objective_edge_value hy.1.symm,
      objective_edge_value (table_symm _ _ _), hy.1.diag_zero] at he
  linarith [h2 1,h2 (-1)]

private theorem table_degree (h : Rails L) (r : V) (hw : Balanced w 1) (v : V) :
    degree (table r L w) v = 2 := by
  obtain ⟨i,hi⟩ := different_rail h v
  have hn (a : Bool) : port r L i a ≠ v := fun he => hi (he ▸ h.port_mem r i a)
  have h1 (z a b) : delta {v} z (port r L i a) = delta {v} z (port r L i b) := by
    simp [delta,hn]
  have h2 (k : ℝ) : k * 2 ≤ k * degree (table r L w) v := by
    obtain ⟨y,hy,he⟩ := dominates h r hw (fun s t => k * delta {v} s t)
      (fun s t => by dsimp only; rw [delta_symm]) i (fun z a b => by dsimp only; rw [h1 z a b])
    rw [objective_mul, objective_mul, objective_delta hy.1.symm,
      objective_delta (table_symm _ _ _)] at he
    change k * degree y v ≤ k * degree (table r L w) v at he
    rwa [hy.1.degree_two] at he
  linarith [h2 1,h2 (-1)]

omit [Fintype V] in
private theorem line_cut (S : Finset V) (r : V) (J : List V) :
    delta S (J.headD r) (J.getLast?.getD r) ≤ line (delta S) J := by
  induction J with
  | nil => simp [line, delta]
  | cons a J ih =>
    cases J with
    | nil => simp [line, delta]
    | cons b t =>
      rw [line]
      refine le_trans ?_ (add_le_add le_rfl ih)
      simpa using delta_triangle S a b ((b :: t).getLast?.getD r)

private theorem table_cut (h : Rails L) (r : V) (hw : Balanced w 1)
    (S : Finset V) (hn : S.Nonempty) (hp : S ≠ univ) :
    2 ≤ cutWeight (table r L w) S := by
  by_cases he : ∃ i, decide (H r L i ∈ S) = decide (D r L i ∈ S)
  · obtain ⟨i,hi⟩ := he
    have hh (z a b) : delta S z (port r L i a) = delta S z (port r L i b) := by
      cases a <;> cases b <;> simp only [delta,port,Bool.false_eq_true,if_false,if_true,hi]
    obtain ⟨y,hy,hcost⟩ := dominates h r hw _ (delta_symm S) i hh
    rw [objective_delta hy.1.symm, objective_delta (table_symm _ _ _)] at hcost
    exact (hy.1.subtour S hn hp).trans hcost
  · have hv (i : Fin n) : 1 ≤ line (delta S) (L i) := by
      have hne : decide (H r L i ∈ S) ≠ decide (D r L i ∈ S) := fun h' => he ⟨i,h'⟩
      apply le_trans _ (line_cut S r (L i))
      exact le_of_eq (if_pos hne).symm
    rw [← objective_delta (table_symm _ _ _) S, table_objective _ _ _ (delta_symm S)]
    have hsum := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hv i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one] at hsum
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast le_trans (by decide : 2 ≤ 3) h.size
    exact le_add_of_le_of_nonneg (hn2.trans hsum) <| sum_nonneg fun i _ =>
      sum_nonneg fun a _ => sum_nonneg fun b _ =>
        mul_nonneg (hw.nonneg i a b) (delta_nonneg _ _ _)

theorem Rails.feasible (h : Rails L) (r : V) (hw : Balanced w 1) :
    SubtourFeasible (table r L w) where
  symm := table_symm _ _ _
  diag_zero := table_diagonal h r hw
  nonneg _ _ := add_nonneg (sum_nonneg fun _ _ => edgeInd_nonneg _ _ _ _)
    (sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (hw.nonneg i a b) (edgeInd_nonneg _ _ _ _))
  degree_two := table_degree h r hw
  subtour := table_cut h r hw

#print axioms lap_bound
#print axioms Rails.feasible

end
end RailRing
