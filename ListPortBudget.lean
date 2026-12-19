import RailPortCuts
import RailContraction
import RelabelPoint

/-!
# Port budgets for listed rails

An exact list partition is equivalent to the canonical variable-rail model.
Thus its walk budget has the same finite port test.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

variable {A B : Type}

private def listVertex (L : I → List V) (u : Σ i, Fin (L i).length) : V :=
  (L u.1).get u.2

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem listVertex_injective {L : I → List V}
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j)) :
    Function.Injective (listVertex L) := by
  intro u v huv
  change (L u.1).get u.2 = (L v.1).get v.2 at huv
  have hrail : u.1 = v.1 := by
    by_contra hne
    apply List.disjoint_left.mp (hd u.1 v.1 hne) (List.get_mem (L u.1) u.2)
    rw [huv]
    exact List.get_mem (L v.1) v.2
  rcases u with ⟨i, s⟩
  rcases v with ⟨j, t⟩
  simp only at hrail huv ⊢
  subst j
  have hst : s = t := (hall i).get_inj_iff.mp huv
  subst t
  rfl

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem listVertex_surjective {L : I → List V}
    (hcover : ∀ v, ∃ i, v ∈ L i) : Function.Surjective (listVertex L) := by
  intro v
  obtain ⟨i, hi⟩ := hcover v
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hi
  exact ⟨⟨i, s⟩, hs⟩

private def listEquiv (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) : (Σ i, Fin (L i).length) ≃ V :=
  Equiv.ofBijective (listVertex L)
    ⟨listVertex_injective hall hd, listVertex_surjective hcover⟩

private theorem pushTable_equiv [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (x : B → B → ℝ)
    (hx : ∀ u, x u u = 0) :
    pushTable e.symm x = fun u v ↦ x (e u) (e v) := by
  funext u v
  by_cases huv : u = v
  · subst v
    simp [pushTable, hx]
  have hfiber (w : A) :
      univ.filter (fun b : B ↦ e.symm b = w) = {e w} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact e.symm_apply_eq
  rw [pushTable, if_neg huv, hfiber u, hfiber v]
  simp

/-- The port test characterizes the walk budget for disjoint paths given as lists. -/
theorem walk_budget_iff_list_ports {R : Equiv.Perm (I × Bool)} {k : ℕ}
    (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    WalkBudget x k ↔ PortBudget (fun i ↦ (L i).length - 1) R k := by
  let N := fun i ↦ (L i).length - 1
  have hlen (i) : N i + 1 = (L i).length := by
    have hi := hL i
    dsimp only [N]
    omega
  let castCity : VarCity N ≃ (Σ i, Fin (L i).length) :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (hlen i)
  let e : VarCity N ≃ V := castCity.trans (listEquiv L hall hd hcover)
  have hrails (i) : (varRails N i).map e = L i := by
    unfold varRails
    rw [List.map_ofFn]
    rw [← List.ofFn_get (L i)]
    rw [List.ofFn_congr (hlen i)]
    congr 1
  have hports (p : I × Bool) : e (varTip N p) = portCity r L p := by
    rw [← portCity_varRails (e.symm r) p]
    rcases p with ⟨i,b⟩
    cases b
    · change e ((varRails N i).headD (e.symm r)) = (L i).headD r
      rw [← hrails i]
      simpa only [Equiv.apply_symm_apply] using
        (List.headD_map (f := e) (l := varRails N i) (a := e.symm r)).symm
    change e ((varRails N i).getLast?.getD (e.symm r)) = (L i).getLast?.getD r
    rw [← hrails i, List.getLast?_map]
    simpa only [Equiv.apply_symm_apply] using
      (Option.getD_map e (e.symm r) (varRails N i).getLast?).symm
  let y : VarCity N → VarCity N → ℝ := fun u v ↦ x (e u) (e v)
  have hy : SubtourFeasible y := HalfCuts.subtourFeasible_relabel e hx
  have hyv : VarValue (e.symm r) R y := by
    intro c hc
    let d : V → V → ℝ := fun u v ↦ c (e.symm u) (e.symm v)
    have hd' : ∀ u v, d u v = d v u := fun u v ↦ hc _ _
    rw [show objective c y = objective d x by
      simpa [y, d] using HalfCuts.objective_relabel e d x]
    rw [hv d hd']
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [← hrails i, varRails, List.map_ofFn, line_ofFn, line_ofFn]
      simp [d]
    · have hsum : portSum r L R d = portSum (e.symm r) (varRails N) R c := by
        unfold portSum
        apply sum_congr rfl
        intro p _
        rw [portCity_varRails, portCity_varRails]
        rw [← hports p, ← hports (R p)]
        simp [d]
      rw [hsum]
  have hwalk : WalkBudget x k ↔ WalkBudget y k := by
    constructor
    · intro hw
      have := walkBudget_push e.symm e.symm.surjective hw
      rwa [pushTable_equiv e x hx.diag_zero] at this
    · intro hw
      have := walkBudget_push e e.surjective hw
      have heq : pushTable e y = fun u v ↦ y (e.symm u) (e.symm v) := by
        simpa using pushTable_equiv e.symm y hy.diag_zero
      rw [heq] at this
      simpa [y] using this
  rw [hwalk]
  exact walk_budget_iff_ports (fun i ↦ by
    have hi := hL i
    dsimp only [N]
    omega) hR hsep hy hyv

#print axioms walk_budget_iff_list_ports

end

end RailBridge.Subdivision
