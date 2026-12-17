import PathHierarchy

/-!
A fixed standard Sherali--Adams edge gives a path witness after its removal.
-/

namespace PathSystems

open Finset LiteralLifting StandardSA StandardSOS

noncomputable section

variable {V : Type} [Fintype V] [LinearOrder V]

private theorem fixed_moments {d : ℕ} {e : Edge V}
    {y : Finset (Edge V) → ℝ} (hy : StandardSA.Feasible d y) (he : y {e} = 1) :
    IsFixed y d e := by
  intro S
  induction S using Finset.induction with
  | empty =>
      intro _
      rw [hy.normalized]
      exact he
  | @insert a S ha ih =>
      intro hcard
      by_cases heS : e ∈ S
      · simp [heS]
      by_cases hae : a = e
      · subst a
        simp
      have hsmall : S.card + 1 ≤ d := by
        rw [card_insert_of_not_mem ha] at hcard
        omega
      have hdisj : S ∩ [e].toFinset = ∅ := by
        simp [heS]
      have hfixed := ih (by omega)
      have hnonneg := hy.box_nonneg S [e] hdisj (by simp) hsmall a
      have hle := hy.box_le S [e] hdisj (by simp) hsmall a
      simp only [eval] at hnonneg hle
      rw [hfixed] at hle
      rw [insert_comm e a] at hnonneg hle
      rw [insert_comm e a]
      linarith

omit [Fintype V] in
private theorem eval_fixed {d : ℕ} {e : Edge V}
    {y : Finset (Edge V) → ℝ} (hfix : IsFixed y d e)
    (S : Finset (Edge V)) (N : List (Edge V)) (hbudget : S.card + N.length ≤ d) :
    eval y (insert e S) N = eval y S N := by
  calc
    eval y (insert e S) N = eval (fun T => y (insert e T)) S N :=
      (eval_insert y e S N).symm
    _ = eval y S N := eval_congr fun T hT => hfix T (by omega)

omit [Fintype V] in
private def without (e : Edge V) (N : List (Edge V)) : List (Edge V) :=
  N.filter fun a => a ≠ e

omit [Fintype V] in
private theorem without_subset (e : Edge V) (N : List (Edge V)) :
    (without e N).toFinset ⊆ N.toFinset := by
  intro a ha
  simp [without] at ha ⊢
  exact ha.1

omit [Fintype V] in
private theorem without_length (e : Edge V) (N : List (Edge V)) :
    (without e N).length ≤ N.length := by
  exact List.length_filter_le _ _

omit [Fintype V] in
private theorem disjoint_without (e : Edge V) (S : Finset (Edge V)) (N : List (Edge V))
    (h : S ∩ N.toFinset = ∅) : S ∩ (without e N).toFinset = ∅ := by
  rw [← disjoint_iff_inter_eq_empty] at h ⊢
  exact h.mono le_rfl (without_subset e N)

omit [Fintype V] in
private theorem eval_drop (e : Edge V) (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) :
    eval (PathSystems.drop (V := V) e y) S N =
      if e ∈ S then (0 : ℝ) else eval y S (without e N) := by
  induction N generalizing S with
  | nil => simp [eval, drop, without]
  | cons a N ih =>
      simp only [eval, List.filter_cons]
      by_cases heS : e ∈ S
      · simp [ih, heS]
      by_cases hae : a = e
      · subst a
        simp [ih, heS, without]
      · have hea : e ≠ a := Ne.symm hae
        simp [ih, heS, hae, hea, eval, without]

private theorem value_sum (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (i : V) :
    ∑ j : V, value y S N i j =
      ∑ a ∈ incidentEdges i, eval y (insert a S) N := by
  rw [← sum_incidentEdges
    (g := fun p : V × V => value y S N p.1 p.2)
    (fun j => SALifting.value_swap y S N j i) (by simp [value])]
  refine sum_congr rfl fun a _ => ?_
  simp [value, ordered, a.2, a.2.asymm]

private theorem cut_value_sum (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (f : V → Bool) :
    (1 / 2 : ℝ) * ∑ i : V,
        ∑ j ∈ univ.filter (fun j => f i ≠ f j), value y S N i j =
      ∑ a ∈ cutEdges f, eval y (insert a S) N := by
  have hdouble := sum_cutEdges_double
    (f := f) (g := fun p : V × V => value y S N p.1 p.2)
    (fun u v => SALifting.value_swap y S N u v)
  have hleft :
      ∑ p ∈ SubtourSquares.cutEdges f, (1 / 2 : ℝ) * value y S N p.1 p.2 =
        (1 / 2 : ℝ) * ∑ i : V,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), value y S N i j := by
    rw [mul_sum]
    unfold SubtourSquares.cutEdges
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hfj : f i ≠ f j <;> simp [hfj]
  rw [← hleft, hdouble]
  refine sum_congr rfl fun a _ => ?_
  simp [value, ordered, a.2, a.2.asymm]

omit [Fintype V] in
private theorem eval_drop_insert (e a : Edge V) (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (heS : e ∉ S) :
    eval (drop e y) (insert a S) N =
      if a = e then 0 else eval y (insert a S) (without e N) := by
  rw [eval_drop]
  by_cases hae : a = e
  · subst a
    simp
  · have hea : e ≠ a := Ne.symm hae
    simp [hae, hea, heS]

omit [Fintype V] in
private theorem sum_eval_drop (e : Edge V) (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (heS : e ∉ S)
    (G : Finset (Edge V)) :
    ∑ a ∈ G, eval (drop e y) (insert a S) N =
      ∑ a ∈ G.erase e, eval y (insert a S) (without e N) := by
  by_cases heG : e ∈ G
  · rw [← add_sum_erase G (fun a => eval (drop e y) (insert a S) N) heG]
    rw [eval_drop_insert e e y S N heS, if_pos rfl, zero_add]
    refine sum_congr rfl fun a ha => ?_
    have hae : a ≠ e := (mem_erase.mp ha).1
    rw [eval_drop_insert e a y S N heS, if_neg hae]
  · rw [erase_eq_of_not_mem heG]
    refine sum_congr rfl fun a ha => ?_
    have hae : a ≠ e := fun h => heG (h ▸ ha)
    rw [eval_drop_insert e a y S N heS, if_neg hae]

/-- Removal of a fixed edge gives a standard Sherali--Adams path witness. -/
theorem sa_drop {d : ℕ} (e : Edge V) {y : Finset (Edge V) → ℝ}
    (hy : StandardSA.Feasible d y) (he : y {e} = 1) :
    SA e d (drop e y) := by
  have hfix := fixed_moments hy he
  refine {
    normalized := by simp [drop, hy.normalized]
    truncated := fun S hS => by
      by_cases heS : e ∈ S
      · exact if_pos heS
      · rw [drop, if_neg heS]
        exact hy.truncated S hS
    test_nonneg := ?_
    box_nonneg := ?_
    box_le := ?_
    degree := ?_
    subtour := ?_ }
  · intro S N hdisj hnodup hbudget
    rw [eval_drop]
    by_cases heS : e ∈ S
    · simp [heS]
    · rw [if_neg heS]
      let N' := without e N
      have hdisj' : S ∩ N'.toFinset = ∅ := disjoint_without e S N hdisj
      exact hy.test_nonneg S N' hdisj' (hnodup.filter _) (by
        have := without_length e N
        dsimp only [N']
        omega)
  · intro S N hdisj hnodup hbudget a
    by_cases heS : e ∈ S
    · simp [eval_drop, heS]
    rw [eval_drop_insert e a y S N heS]
    by_cases hae : a = e
    · simp [hae]
    · rw [if_neg hae]
      let N' := without e N
      have hdisj' : S ∩ N'.toFinset = ∅ := disjoint_without e S N hdisj
      exact hy.box_nonneg S N' hdisj' (hnodup.filter _) (by
        have := without_length e N
        dsimp only [N']
        omega) a
  · intro S N hdisj hnodup hbudget a
    by_cases heS : e ∈ S
    · simp [eval_drop, heS]
    rw [eval_drop_insert e a y S N heS, eval_drop, if_neg heS]
    let N' := without e N
    have hdisj' : S ∩ N'.toFinset = ∅ := disjoint_without e S N hdisj
    have hbudget' : S.card + N'.length ≤ d := by
      have := without_length e N
      dsimp only [N']
      omega
    have htest := hy.test_nonneg S N' hdisj' (hnodup.filter _) hbudget'
    by_cases hae : a = e
    · subst a
      rw [if_pos rfl]
      exact htest
    · rw [if_neg hae]
      exact hy.box_le S N' hdisj' (hnodup.filter _) hbudget' a
  · intro S N hdisj hnodup hbudget i
    by_cases heS : e ∈ S
    · simp [eval_drop, heS]
    let N' := without e N
    have hdisj' : S ∩ N'.toFinset = ∅ := disjoint_without e S N hdisj
    have hbudget' : S.card + N'.length ≤ d := by
      have := without_length e N
      dsimp only [N']
      omega
    have hdegree : ∑ a ∈ incidentEdges i, eval y (insert a S) N' =
        2 * eval y S N' := by
      rw [← value_sum]
      exact hy.degree S N' hdisj' (hnodup.filter _) hbudget' i
    rw [sum_eval_drop e y S N heS]
    rw [eval_drop, if_neg heS]
    by_cases hei : e ∈ incidentEdges i
    · rw [rhs, if_pos hei]
      have hsplit := add_sum_erase (incidentEdges i)
        (fun a => eval y (insert a S) N') hei
      have hfixed := eval_fixed hfix S N' hbudget'
      linarith
    · rw [rhs, if_neg hei, erase_eq_of_not_mem hei, hdegree]
  · intro S N hdisj hnodup hbudget f hf
    by_cases heS : e ∈ S
    · simp [eval_drop, heS]
    let N' := without e N
    have hdisj' : S ∩ N'.toFinset = ∅ := disjoint_without e S N hdisj
    have hbudget' : S.card + N'.length ≤ d := by
      have := without_length e N
      dsimp only [N']
      omega
    have hcut : 2 * eval y S N' ≤ ∑ a ∈ cutEdges f, eval y (insert a S) N' := by
      rw [← cut_value_sum]
      exact hy.subtour S N' hdisj' (hnodup.filter _) hbudget' f hf
    rw [sum_eval_drop e y S N heS]
    rw [eval_drop, if_neg heS]
    by_cases hec : e ∈ cutEdges f
    · rw [rhs, if_pos hec]
      have hsplit := add_sum_erase (cutEdges f)
        (fun a => eval y (insert a S) N') hec
      have hfixed := eval_fixed hfix S N' hbudget'
      linarith
    · rw [rhs, if_neg hec, erase_eq_of_not_mem hec]
      linarith

/-- A fixed edge gives a path witness for each lower or equal level. -/
theorem exact_of_signed {d : ℕ} (e : Edge V) {m : Finset (V × V) → ℝ}
    (hm : LiftedSubtour.Signed d m) (he : m {e.1} = 1)
    (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (hc : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hv : StandardSA.objective c (fun u v => m {(u, v)}) =
      (Fintype.card V : ℝ) + c e.1.1 e.1.2 - 1) :
    ∀ t ≤ d, IsLeast
      {b | ∃ y, SA e t y ∧ StandardSA.objective c (StandardSA.projection y) = b}
      ((Fintype.card V : ℝ) - 1) := by
  intro t ht
  have hmt := hm.mono ht
  let y := StandardSA.ofOrdered t m
  have hy : StandardSA.Feasible t y := StandardSA.of_signed hmt
  have he' : y {e} = 1 := by
    change StandardSA.ofOrdered t m {e} = 1
    rw [StandardSA.ofOrdered, if_pos (by simp)]
    simpa [StandardSA.ordered] using he
  refine ⟨?_, ?_⟩
  · refine ⟨drop e y, sa_drop e hy he', ?_⟩
    rw [drop_value e c hs he']
    rw [StandardSA.objective_ofOrdered hmt c, hv]
    ring
  · rintro b ⟨z, hz, rfl⟩
    exact lower hz c hs hc

#print axioms sa_drop
#print axioms exact_of_signed

end

end PathSystems
