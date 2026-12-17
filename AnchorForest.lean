import WireAnchors

/-!
Each new bottom path starts at an anchor.
Each bottom edge has weight 1 in the two directions.
Thus, the sum of the symmetric costs for all bottom edges is not more than the upper bound.
-/

namespace DirectedGap

open Finset

noncomputable section

/-- The index type for bottom edges at level `k + 1` in a wire. -/
private def Bottom (r : ℕ) : ℕ → Type
  | 0 => Fin r × Fin (r + 1)
  | k + 1 => Fin r × Bottom r k

private instance bottomFintype (r : ℕ) : (k : ℕ) → Fintype (Bottom r k)
  | 0 => inferInstanceAs (Fintype (Fin r × Fin (r + 1)))
  | k + 1 =>
    letI := bottomFintype r k
    inferInstanceAs (Fintype (Fin r × Bottom r k))

/-- The wire arc for a bottom edge in direction `b`. -/
private def bottomArc (r : ℕ) : (k : ℕ) → Bool → Bottom r k → Wire r (k + 1)
  | 0, b, (i, j) => Sum.inr (i, (b, j))
  | k + 1, b, (i, t) => Sum.inr (i, bottomArc r k b t)

/-- The two endpoints of a bottom edge in a wire. -/
private def bottomEdge (r k : ℕ) (t : Bottom r k) :
    Ends (Inside r (k + 1)) × Ends (Inside r (k + 1)) :=
  wiring r (k + 1) (bottomArc r k false t)

private theorem bottomArc_weight (r k : ℕ) (b : Bool) (t : Bottom r k) :
    weight r (k + 1) (bottomArc r k b t) = 1 := by
  induction k with
  | zero =>
    rcases t with ⟨i, j⟩
    rfl
  | succ k ih =>
    rcases t with ⟨i, t⟩
    exact ih t

private theorem bottomArc_true (r k : ℕ) (t : Bottom r k) :
    wiring r (k + 1) (bottomArc r k true t) = ((bottomEdge r k t).2, (bottomEdge r k t).1) := by
  induction k with
  | zero =>
    rcases t with ⟨i, j⟩
    rfl
  | succ k ih =>
    rcases t with ⟨i, t⟩
    have h := ih t
    change (Sum.inr (i, (wiring r (k + 1) (bottomArc r k true t)).1),
      Sum.inr (i, (wiring r (k + 1) (bottomArc r k true t)).2)) =
      (Sum.inr (i, (bottomEdge r k t).2), Sum.inr (i, (bottomEdge r k t).1))
    rw [h]

private theorem card_bottom (r k : ℕ) :
    Fintype.card (Bottom r k) = r ^ (k + 1) * (r + 1) := by
  induction k with
  | zero =>
    change Fintype.card (Fin r × Fin (r + 1)) = _
    simp
  | succ k ih =>
    change Fintype.card (Fin r × Bottom r k) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih]
    ring

private theorem path_false (r : ℕ) (x : Ends (Fin r) → Bool)
    (h0 : x (Sum.inl false) = false)
    (he : ∀ j : Fin (r + 1),
      x ((Fin.cons (Sum.inl false) (fun i : Fin r => Sum.inr i) : Fin (r + 1) → Ends (Fin r)) j) =
      x ((Fin.snoc (fun i : Fin r => Sum.inr i) (Sum.inl true) : Fin (r + 1) → Ends (Fin r)) j)) :
    ∀ u : Ends (Fin r), x u = false := by
  have hcons : ∀ j : Fin (r + 1),
      x ((Fin.cons (Sum.inl false) (fun i : Fin r => Sum.inr i) : Fin (r + 1) → Ends (Fin r)) j) =
      false := by
    intro j
    refine Fin.induction ?_ ?_ j
    · simpa using h0
    · intro i hi
      rw [Fin.cons_succ]
      have hstep := he i.castSucc
      rw [Fin.snoc_castSucc] at hstep
      exact hstep.symm.trans hi
  intro u
  rcases u with b | i
  · cases b
    · exact h0
    · have hlast := he (Fin.last r)
      rw [Fin.snoc_last] at hlast
      exact hlast.symm.trans (hcons (Fin.last r))
  · simpa using hcons i.succ

private theorem wire_anchor_cost (r k : ℕ)
    (c : Ends (Inside r (k + 1)) → Ends (Inside r (k + 1)) → ℝ)
    (he : ∀ e, c (wiring r (k + 1) e).1 (wiring r (k + 1) e).2 ≤ weight r (k + 1) e) :
    (∑ t : Bottom r k,
      (c (bottomEdge r k t).1 (bottomEdge r k t).2 +
       c (bottomEdge r k t).2 (bottomEdge r k t).1)) ≤ 2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
  have hterm : ∀ t : Bottom r k,
      c (bottomEdge r k t).1 (bottomEdge r k t).2 +
      c (bottomEdge r k t).2 (bottomEdge r k t).1 ≤ 2 := by
    intro t
    have hf : c (bottomEdge r k t).1 (bottomEdge r k t).2 ≤ 1 := by
      have h := he (bottomArc r k false t)
      rw [bottomArc_weight] at h
      simpa [bottomEdge] using h
    have hb : c (bottomEdge r k t).2 (bottomEdge r k t).1 ≤ 1 := by
      have h := he (bottomArc r k true t)
      rw [bottomArc_weight, bottomArc_true] at h
      simpa using h
    linarith
  calc
    (∑ t : Bottom r k,
        (c (bottomEdge r k t).1 (bottomEdge r k t).2 +
         c (bottomEdge r k t).2 (bottomEdge r k t).1))
        ≤ ∑ _t : Bottom r k, (2 : ℝ) := sum_le_sum fun t _ => hterm t
    _ = (Fintype.card (Bottom r k) : ℝ) * 2 := by simp
    _ = 2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
      rw [card_bottom]
      push_cast
      ring

private theorem wire_anchor_zero (r k : ℕ)
    (x : Ends (Inside r (k + 1)) → Bool)
    (ha : ∀ v, x (anchor r k v) = false)
    (hg : ∀ t : Bottom r k, x (bottomEdge r k t).1 = x (bottomEdge r k t).2) :
    ∀ u, x u = false := by
  induction k with
  | zero =>
    intro u
    rcases u with b | ⟨i, w⟩
    · exact ha (Sum.inl b)
    · refine path_false r (fun w => x (Sum.inr (i, w))) ?_ ?_ w
      · exact ha (Sum.inr i)
      · intro j
        exact hg (i, j)
  | succ k ih =>
    intro u
    rcases u with b | ⟨i, w⟩
    · exact ha (Sum.inl b)
    · refine ih (fun w => x (Sum.inr (i, w))) ?_ ?_ w
      · intro v
        exact ha (Sum.inr (i, v))
      · intro t
        exact hg (i, t)

/-- Connect each vertex at level `k + 1` to an anchor through bottom edges. -/
theorem anchor_forest {r : ℕ} [NeZero r] (k : ℕ)
    (c : Vertex r (k+1) → Vertex r (k+1) → ℝ)
    (he : ∀ e, c (network r (k+1) e).1 (network r (k+1) e).2 ≤ length r (k+1) e) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Vertex r (k+1) × Vertex r (k+1)),
      (∑ i, (c (g i).1 (g i).2 + c (g i).2 (g i).1)) ≤ 2*(r:ℝ)^(k+2)*(r+1) ∧
      ∀ x : Vertex r (k+1) → Bool, (∀ v, x (cityAnchor r k v) = false) →
        (∀ i, x (g i).1 = x (g i).2) → ∀ u, x u = false := by
  refine ⟨Fin r × Bottom r k, inferInstance,
    fun p => ((p.1, (bottomEdge r k p.2).1), (p.1, (bottomEdge r k p.2).2)), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    have hchild : ∀ i : Fin r,
        (∑ t : Bottom r k,
          (c (i, (bottomEdge r k t).1) (i, (bottomEdge r k t).2) +
           c (i, (bottomEdge r k t).2) (i, (bottomEdge r k t).1))) ≤
        2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
      intro i
      refine wire_anchor_cost r k (fun u v => c (i, u) (i, v)) ?_
      intro e
      exact he (Sum.inr (i, e))
    calc
      (∑ i : Fin r, ∑ t : Bottom r k,
          (c (i, (bottomEdge r k t).1) (i, (bottomEdge r k t).2) +
           c (i, (bottomEdge r k t).2) (i, (bottomEdge r k t).1)))
          ≤ ∑ _i : Fin r, (2 * (r : ℝ) ^ (k + 1) * (r + 1)) :=
        sum_le_sum fun i _ => hchild i
      _ = 2 * (r : ℝ) ^ (k + 2) * (r + 1) := by
        simp [pow_succ]
        ring
  · intro x ha hg u
    rcases u with ⟨i, w⟩
    refine wire_anchor_zero r k (fun w => x (i, w)) ?_ ?_ w
    · intro v
      exact ha (i, v)
    · intro t
      exact hg (i, t)

#print axioms anchor_forest

end

end DirectedGap
