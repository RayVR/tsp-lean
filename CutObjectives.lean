import FractionalCuts
import TourPermutation

namespace CutObjectives

open Finset FractionalCuts TSPRealTours SelectedCutTours TourDecomposition

variable {W J : Type*} [DecidableEq W]

/-- Each edge that crosses the cut costs one. -/
def delta (P : Finset W) (u v : W) : ℝ :=
  if decide (u ∈ P) ≠ decide (v ∈ P) then 1 else 0

theorem delta_symm (P : Finset W) (u v : W) : delta P u v = delta P v u := by
  simp only [delta, ne_comm (a := decide (u ∈ P))]

theorem delta_nonneg (P : Finset W) (u v : W) : 0 ≤ delta P u v := by
  unfold delta
  split <;> norm_num

theorem delta_triangle (P : Finset W) (u v w : W) :
    delta P u w ≤ delta P u v + delta P v w := by
  unfold delta
  cases decide (u ∈ P) <;> cases decide (v ∈ P) <;> cases decide (w ∈ P) <;> norm_num

theorem fiber_delta_sum {J W : Type*} [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] (l : W → J) (u v : W) :
    (∑ j, delta (Finset.univ.filter fun w => l w = j) u v) =
      if l u = l v then 0 else 2 := by
  classical
  by_cases huv : l u = l v
  · simp [delta, huv]
  · have hterm : ∀ j : J,
        delta (Finset.univ.filter fun w => l w = j) u v =
          (if j = l u then 1 else 0) + (if j = l v then 1 else 0) := by
      intro j
      simp only [delta, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hju : j = l u <;> by_cases hjv : j = l v <;>
        simp_all [eq_comm]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [huv]
    norm_num

variable [Fintype W]

omit [DecidableEq W] in
theorem objective_add (x c d : W → W → ℝ) :
    objective (fun u v => c u v + d u v) x = objective c x + objective d x := by
  simp only [objective,add_mul,sum_add_distrib,mul_add]

omit [DecidableEq W] in
theorem objective_mul (x c : W → W → ℝ) (a : ℝ) :
    objective (fun u v => a * c u v) x = a * objective c x := by
  simp only [objective,mul_assoc,← mul_sum]
  ring

omit [DecidableEq W] in
theorem objective_sum (x : W → W → ℝ) (s : Finset J) (c : J → W → W → ℝ) :
    objective (fun u v => ∑ i ∈ s, c i u v) x = ∑ i ∈ s, objective (c i) x := by
  simp only [objective,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq W] in
/-- The objective does not change when its two matrices interchange positions. -/
theorem objective_comm (c x : W → W → ℝ) : objective c x = objective x c := by
  simp only [objective, mul_comm]

/-- An edge-indicator cost has the same value as its edge on a symmetric matrix. -/
theorem objective_edge_value {x : W → W → ℝ}
    (hs : ∀ u v, x u v = x v u) (p q : W) :
    objective (edgeInd p q) x = x p q := by
  rw [objective_comm, FractionalCuts.objective_edgeInd hs]

omit [DecidableEq W] in
/-- Endpoint values have a constant objective on a symmetric degree-two matrix. -/
theorem objective_potential {x : W → W → ℝ}
    (hs : ∀ u v, x u v = x v u) (hr : ∀ u, ∑ v, x u v = 2)
    (p : W → ℝ) :
    objective (fun u v => p u + p v) x = 2 * ∑ v, p v := by
  have hleft : (∑ u, ∑ v, p u * x u v) = 2 * ∑ u, p u := by
    simp only [← mul_sum, hr, ← sum_mul, mul_comm]
  have hright : (∑ u, ∑ v, p v * x u v) = 2 * ∑ v, p v := by
    rw [sum_comm]
    simpa only [hs] using hleft
  simp only [objective, add_mul, sum_add_distrib, hleft, hright]
  ring

/-- A cut cost evaluates to the weight of that cut in a symmetric solution. -/
theorem objective_delta {x : W → W → ℝ} (hs : ∀ u v, x u v = x v u) (S : Finset W) :
    objective (delta S) x = cutWeight x S := by
  have left : (∑ u ∈ S, ∑ v, delta S u v * x u v) = cutWeight x S := by
    unfold cutWeight crossWeight
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_add_sum_compl S]
    have hz : ∑ v ∈ S, delta S u v * x u v = 0 :=
      sum_eq_zero (fun v hv => by simp [delta,hu,hv])
    rw [hz,zero_add]
    exact sum_congr rfl fun v hv => by simp [delta,hu,mem_compl.mp hv]
  have right : (∑ u ∈ Sᶜ, ∑ v, delta S u v * x u v) = cutWeight x S := by
    unfold cutWeight crossWeight
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_add_sum_compl S]
    have hz : ∑ v ∈ Sᶜ, delta S u v * x u v = 0 :=
      sum_eq_zero (fun v hv => by simp [delta,mem_compl.mp hu,mem_compl.mp hv])
    rw [hz,add_zero]
    exact sum_congr rfl fun v hv => by simp [delta,mem_compl.mp hu,hv,hs u v]
  unfold objective
  rw [← sum_add_sum_compl S,left,right]
  ring

/-- A tour gives one feasible Held–Karp point. It keeps the weight of each cut
and the cost for each symmetric objective. -/
theorem tour_point [Nontrivial W] {r : W} {l : List W} (ht : IsTour r l) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
    (∀ P : Finset W, cutWeight x P = (crossing (fun v => decide (v ∈ P)) r l r : ℝ)) ∧
    ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → objective c x = pathCost c r l r := by
  obtain ⟨σ,harc,hconn,hcount⟩ := exists_perm_of_isTour r l ht
  have hn (v : W) : σ v ≠ v := by
    intro he
    obtain ⟨u,hu⟩ := exists_ne v
    have hc := hconn (fun i => decide (i = v)) (by
      intro i
      have hi : σ i = v ↔ i = v :=
        ⟨fun h => σ.injective (h.trans he.symm),fun h => h.symm ▸ he⟩
      simp [hi]) u v
    simp [hu] at hc
  let d := fun u v => if σ u = v then (1:ℝ) else 0
  let x := fun u v => d u v + d v u
  have hs (u v : W) : x u v = x v u := add_comm _ _
  have hdiag (u : W) : x u u = 0 := by simp [x,d,hn]
  have ho (c : W → W → ℝ) (hc : ∀ i j, c i j = c j i) :
      objective c x = pathCost c r l r := by
    have hswap : (∑ u, ∑ v, c u v * d v u) = ∑ u, ∑ v, c u v * d u v := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hc v u]
    have he : (arcs r l r).toFinset = univ.image (fun u => (u,σ u)) := by
      ext ⟨u,v⟩
      simp [harc]
    rw [← sum_arcs_eq_pathCost c r l ht, he,
      sum_image (by intro u _ v _ h; exact (Prod.mk.inj h).1)]
    simp only [objective,x,mul_add,sum_add_distrib,hswap]
    simp [d]
    ring
  have hcut (P : Finset W) :
      cutWeight x P = (crossing (fun v => decide (v ∈ P)) r l r : ℝ) := by
    rw [← objective_delta hs, ho _ (delta_symm P),crossing_eq_pathCost]
    rfl
  refine ⟨x,⟨hs,hdiag,?_,?_,?_⟩,hcut,ho⟩
  · intro u v
    unfold x d
    split_ifs <;> norm_num
  · intro v
    have he : degree x v = ∑ u, x v u := by
      simp only [degree,cutWeight,crossWeight,sum_singleton]
      rw [← sum_add_sum_compl {v},sum_singleton,hdiag,zero_add]
    rw [he]
    have h : (∑ u, d u v) = 1 := by
      rw [show (∑ u, d u v) = _ from Equiv.sum_comp σ
        (fun u => if u = v then (1 : ℝ) else 0)]
      simp
    simp only [x,sum_add_distrib,h]
    simp [d]
    norm_num
  · intro P hp hne
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := not_forall.mp (show ¬ ∀ v, v ∈ P from
      fun h => hne (eq_univ_of_forall h))
    let s := fun v => decide (v ∈ P)
    have hpos : 0 < ∑ i, (if s i ≠ s (σ i) then (1:ℝ) else 0) := by
      apply sum_pos'
      · intro i _
        split <;> norm_num
      · have hn' : ¬ ∀ i, s (σ i) = s i := by
          intro h
          have he := hconn s h u v
          simp [s,hu,hv] at he
        obtain ⟨i,hi⟩ := not_forall.mp hn'
        exact ⟨i,mem_univ _,by simp [Ne.symm hi]⟩
    rw [hcount,closed_crossing] at hpos
    rw [hcut,closed_crossing]
    have hu' : 0 < 2 * up s r l r := by exact_mod_cast hpos
    exact_mod_cast (show 2 ≤ 2 * up s r l r by omega)

#print axioms objective_delta
#print axioms objective_comm
#print axioms objective_edge_value
#print axioms objective_potential
#print axioms tour_point

end CutObjectives
