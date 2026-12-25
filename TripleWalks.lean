import CycleSquare
import DirectedTriples
import WalkExact

/-!
# From a packing of triples to walks on the original edges

Each directed pair of arms gives a triangle. Replace one copy of its third edge
by the two arms. The copies can come from different tours. Each replacement
preserves connectivity and even degrees.
-/

namespace FractionalCuts

open Finset TourCertificate TSPRealTours RailBridge.Subdivision

variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]

/-- A tour has degree two and crosses each proper nonempty cut a positive even number of times. -/
theorem tour_table (hn : 3 ≤ Fintype.card V) {r : V} {l : List V} (ht : IsTour r l) :
    let t := fun u v => pathEdgeCount u v r l r
    (∀ u v, t u v = t v u) ∧ (∀ u, ∑ v, t u v = 2) ∧
      ∀ z, PathSubtour.Nonconstant z → 2 ≤ railCut t z ∧ Even (railCut t z) := by
  intro t
  have hx := (tourEdge_mem_points hn ht).1
  have he (u v) : tourEdge r l u v = (t u v : ℝ) := tourEdge_eq_count r l u v
  have hs (u v) : t u v = t v u := by
    apply Nat.cast_injective (R := ℝ)
    rw [← he,← he,hx.symm]
  have hd (u) : t u u = 0 := by
    apply Nat.cast_injective (R := ℝ)
    rw [← he,hx.diag_zero,Nat.cast_zero]
  have hr (u) : ∑ v, t u v = 2 := by
    have h := hx.row_sum u
    simp only [he,← Nat.cast_sum] at h
    exact_mod_cast h
  refine ⟨hs,hr,fun z hz => ⟨?_,railCut_even t hs hd (fun u => by rw [hr]; exact even_two) z⟩⟩
  let S := univ.filter fun u => z u = true
  obtain ⟨u,v,huv⟩ := hz
  have hp : S.Nonempty ∧ S ≠ univ := by
    cases hu : z u <;> cases hv : z v <;> simp [hu,hv] at huv
    · exact ⟨⟨v,by simp [S,hv]⟩,fun h => absurd (h.symm ▸ mem_univ u : u ∈ S) (by simp [S,hu])⟩
    · exact ⟨⟨u,by simp [S,hu]⟩,fun h => absurd (h.symm ▸ mem_univ v : v ∈ S) (by simp [S,hv])⟩
  have hc : Sᶜ = univ.filter (fun v => z v = false) := by
    ext v
    simp [S]
  have h := hx.subtour S hp.1 hp.2
  rw [cutWeight,crossWeight,hc] at h
  simp only [he,← Nat.cast_sum] at h
  unfold railCut
  exact_mod_cast h

private theorem replace_edges (a b c : I → V) (hne : ∀ i, a i ≠ b i)
    (S : Finset I) (t : J → V → V → ℕ) (w : V → V → ℕ)
    (hs : ∀ j u v, t j u v = t j v u)
    (hc : ∀ j z, PathSubtour.Nonconstant z → 2 ≤ railCut (t j) z ∧ Even (railCut (t j) z))
    (ht : ∀ u v, ∑ j, t j u v = w u v + ∑ i ∈ S, edgeUse u v (a i) (b i)) :
    ∃ p : J → V → V → ℕ, (∀ j u v, p j u v = p j v u) ∧
      (∀ j z, PathSubtour.Nonconstant z → 2 ≤ railCut (p j) z ∧ Even (railCut (p j) z)) ∧
      ∀ u v, ∑ j, p j u v =
        w u v + ∑ i ∈ S, (edgeUse u v (c i) (a i) + edgeUse u v (c i) (b i)) := by
  classical
  induction S using Finset.induction_on generalizing t w with
  | empty => exact ⟨t,hs,hc,by simpa using ht⟩
  | @insert i S hi ih =>
    have hpos : (∑ j, t j (a i) (b i)) ≠ 0 := by
      rw [ht,sum_insert hi]
      simp [edgeUse,hne i]
    obtain ⟨s,_,h⟩ := exists_ne_zero_of_sum_ne_zero hpos
    let e (u v : V) := edgeUse u v (a i) (b i)
    let d (u v : V) := edgeUse u v (c i) (a i) + edgeUse u v (c i) (b i)
    let p (j : J) (u v : V) := if j = s then t j u v - e u v + d u v else t j u v
    have hle (u v) : e u v ≤ t s u v := by
      unfold e edgeUse
      split_ifs with h₁ h₂ h₂
      · exact (hne i (h₁.1.trans h₂.2.symm)).elim
      · rw [← h₁.1,← h₁.2]
        omega
      · rw [← h₂.1,← h₂.2,hs]
        omega
      · omega
    have he (u v) : p s u v + e u v = t s u v + d u v := by
      simp only [p,if_true]
      have := hle u v
      omega
    have hp (j u v) : p j u v = p j v u := by
      simp only [p,e,d,hs j u v,edgeUse_comm u v]
    have hcut (j z) (hz : PathSubtour.Nonconstant z) :
        2 ≤ railCut (p j) z ∧ Even (railCut (p j) z) := by
      by_cases hj : j = s
      · subst j
        have hsum : railCut (p s) z + railCut e z = railCut (t s) z + railCut d z := by
          simp only [railCut,← sum_add_distrib,he]
        have hec : railCut e z = if z (a i) != z (b i) then 1 else 0 :=
          edgeUse_cut z _ _
        have hdc : railCut d z = (if z (c i) != z (a i) then 1 else 0) +
            (if z (c i) != z (b i) then 1 else 0) := by
          simp only [railCut,d,sum_add_distrib,edgeUse_cut]
        rw [hec,hdc] at hsum
        have ⟨hl,hev⟩ := hc s z hz
        rw [Nat.even_iff] at hev ⊢
        cases ha : z (a i) <;> cases hb : z (b i) <;> cases hd : z (c i) <;>
          simp [ha,hb,hd] at hsum <;> omega
      · simpa [p,hj] using hc j z hz
    have ht' (u v) : ∑ j, p j u v =
        (w u v + d u v) + ∑ i ∈ S, edgeUse u v (a i) (b i) := by
      have hsum : ∑ j, (p j u v + if j = s then e u v else 0) =
          ∑ j, (t j u v + if j = s then d u v else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = s
        · simp [hj,he]
        · simp [p,hj]
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),
        if_pos (mem_univ _),ht,sum_insert hi] at hsum
      unfold e at hsum
      omega
    obtain ⟨p',hs',hc',hp'⟩ := ih p (fun u v => w u v + d u v) hp hcut ht'
    exact ⟨p',hs',hc',fun u v => by rw [hp',sum_insert hi,add_assoc]⟩

omit [Fintype V] in
theorem edgeUse_cast_real (u v a b : V) : (edgeUse u v a b : ℝ) = edgeInd u v a b := by
  simp [edgeUse,edgeInd]

omit [Fintype V] in
private theorem ind_symm (u v a b : V) : edgeInd u v a b = edgeInd u v b a := by
  rw [← edgeUse_cast_real,← edgeUse_cast_real,edgeUse_right_comm]

/-- An integral projection has one copy of each arm and one copy of each shortcut. -/
theorem triangle_counts {m : V → V → V → ℕ} {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hm : ∀ i j l, 3 * U i j l = m i j l) (f g : V → V)
    (ho : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c (used U) = 1/3 * ∑ i, (c i (f i) + c i (g i) + c (f i) (g i)))
    (u v : V) :
    ∑ l, m u v l = (∑ i, (edgeUse u v i (f i) + edgeUse u v i (g i))) +
      ∑ i, edgeUse u v (f i) (g i) := by
  have h := ho (edgeInd u v) (ind_symm u v)
  rw [CutObjectives.objective_edge_value hu.symmetric, sum_add_distrib] at h
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum, Nat.cast_add, ← hm, ← mul_sum]
  simp only [edgeUse_cast_real]
  change 3 * used U u v = _
  linarith

/-- A packing of the triangle edges pays for the same number of walks.
The scale factor does not change. -/
theorem Packed.walk_budget {m : V → V → V → ℕ} {r : V} {k : ℕ}
    (hp : Packed r k (fun i j l => k * m i j l))
    (hn : 3 ≤ Fintype.card V) (f g : V → V) (hne : ∀ i, f i ≠ g i)
    (hm : ∀ u v, ∑ l, m u v l = (∑ i, (edgeUse u v i (f i) + edgeUse u v i (g i))) +
      ∑ i, edgeUse u v (f i) (g i))
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (ho : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      ∑ i, (c i (f i) + c i (g i)) = 2 * objective c x) : WalkBudget x k := by
  obtain ⟨l,hl,hcount⟩ := hp
  let t (j : Fin (3*k)) (u v : V) := pathEdgeCount u v r (l j) r
  let w (u v : V) := k * ∑ i, (edgeUse u v i (f i) + edgeUse u v i (g i))
  have ht (u v) : ∑ j, t j u v =
      w u v + ∑ p : V × Fin k, edgeUse u v (f p.1) (g p.1) := by
    unfold t w
    rw [hcount,← mul_sum,hm,mul_add,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  obtain ⟨p,hs,hc,he⟩ := replace_edges (fun i : V × Fin k => f i.1) (fun i => g i.1)
    Prod.fst (fun i => hne i.1) univ t w (fun j => (tour_table hn (hl j)).1)
    (fun j => (tour_table hn (hl j)).2.2) ht
  refine ⟨p,hs,hc,fun u v => le_of_eq ?_⟩
  have h := ho (edgeInd u v) (ind_symm u v)
  rw [CutObjectives.objective_edge_value hx.symm] at h
  rw [he,Fintype.sum_prod_type]
  simp only [w,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,Nat.cast_add,
    Nat.cast_mul,Nat.cast_sum,edgeUse_cast_real,h]
  ring

#print axioms triangle_counts
#print axioms Packed.walk_budget

end FractionalCuts
