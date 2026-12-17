import PrismDetour

/-!
Each edge event holds at most one pair of a matching.
The objective of `liftEdges` equals the weighted sum of all segment costs.
-/

namespace PrismDetour

open Finset SelectedCutTours

section DetourEvents

variable {I : Type} [LinearOrder I] [Fintype I]

/-- The index of an endpoint that is not an anchor. -/
private def arcOwner (u v : City I) : I :=
  if u.1.2 = 0 ∧ u.2 = false then v.1.1 else u.1.1

omit [Fintype I] in
private lemma arcOwner_mem_of_uses (σ : Equiv.Perm I) {i j : I} (hij : i < j)
    {u v : City I} (h : uses σ i j u v) :
    arcOwner u v = i ∨ arcOwner u v = j := by
  have hji : ¬ j < i := not_lt_of_gt hij
  unfold uses block segment interior anchor at h
  rw [if_pos hij, if_neg hji] at h
  simp only [List.nil_append, List.cons_append, arcs_cons, arcs_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h <;>
    rcases h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [arcOwner]

/-- No edge event contains two different pairs from one matching. -/
theorem event_not_isMatching (σ : Equiv.Perm I) (e : City I × City I)
    {x z : I × I} (hx : x ∈ event σ e) (hz : z ∈ event σ e) (hxz : x ≠ z)
    (U : Finset (I × I)) :
    ¬ OddConditioning.IsMatching (insert x (insert z U)) := by
  obtain ⟨hx_lt, hx_use⟩ := (mem_filter.mp hx).2
  obtain ⟨hz_lt, hz_use⟩ := (mem_filter.mp hz).2
  have hox := arcOwner_mem_of_uses σ hx_lt hx_use
  have hoz := arcOwner_mem_of_uses σ hz_lt hz_use
  intro hM
  have hshare : x.1 = z.1 ∨ x.1 = z.2 ∨ x.2 = z.1 ∨ x.2 = z.2 := by
    rcases hox with hx1 | hx2 <;> rcases hoz with hz1 | hz2
    · exact Or.inl (hx1.symm.trans hz1)
    · exact Or.inr (Or.inl (hx1.symm.trans hz2))
    · exact Or.inr (Or.inr (Or.inl (hx2.symm.trans hz1)))
    · exact Or.inr (Or.inr (Or.inr (hx2.symm.trans hz2)))
  have hsame := hM.2 x (mem_insert_self _ _) z (mem_insert_of_mem (mem_insert_self _ _)) hshare
  rcases hsame with rfl | hswap
  · exact hxz rfl
  · rw [hswap] at hx_lt
    exact lt_asymm hx_lt hz_lt

/-- A finite tag that separates all forward and reversed arcs of one block. -/
private def arcTag (i : I) (e : City I × City I) : Fin 3 × Bool × Fin 3 × Bool × Bool :=
  (e.1.1.2, e.1.2, e.2.1.2, e.2.2, decide (arcOwner e.1 e.2 = i))

omit [Fintype I] in
private lemma block_symm_nodup (σ : Equiv.Perm I) {i j : I} (hij : i < j) :
    (block σ i j ++ (block σ i j).map Prod.swap).Nodup := by
  apply List.Nodup.of_map (arcTag i)
  have hji : ¬ j < i := not_lt_of_gt hij
  have hne : j ≠ i := ne_of_gt hij
  simp only [block, segment, interior, anchor, hij, hji, ↓reduceIte,
    List.nil_append, List.cons_append, arcs_cons, arcs_nil,
    List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk,
    arcTag, arcOwner, hne, decide_true, decide_false,
    Fin.isValue, Fin.reduceEq, Bool.false_eq_true, Bool.true_eq_false,
    and_self, and_false, false_and, true_and]
  decide

private lemma sum_map_arcs {V : Type*} (c : V → V → ℝ) (a z : V) (l : List V) :
    ((arcs a l z).map (fun e => c e.1 e.2)).sum = TSPRealTours.pathCost c a l z := by
  induction l generalizing a with
  | nil => simp [arcs, TSPRealTours.pathCost]
  | cons b l ih => simp [arcs_cons, TSPRealTours.pathCost, ih b]

omit [Fintype I] in
private lemma mem_block_symm_toFinset (σ : Equiv.Perm I) (i j : I) (e : City I × City I) :
    e ∈ (block σ i j ++ (block σ i j).map Prod.swap).toFinset ↔ uses σ i j e.1 e.2 := by
  rcases e with ⟨u, v⟩
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, uses]
  constructor
  · rintro (h | ⟨⟨a, b⟩, hab, hswap⟩)
    · exact Or.inl h
    · cases hswap
      exact Or.inr hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(v, u), h, rfl⟩

private lemma sum_uses_cost (σ : Equiv.Perm I) (c : City I → City I → ℝ)
    (hc : ∀ u v, c u v = c v u) {i j : I} (hij : i < j) :
    (∑ u : City I, ∑ v : City I, if uses σ i j u v then c u v else 0) =
      2 * (TSPRealTours.pathCost c (anchor i) (interior i j) (anchor (σ i)) +
        TSPRealTours.pathCost c (anchor j) (interior j i) (anchor (σ j))) := by
  let L := block σ i j
  have hprod :
      (∑ u : City I, ∑ v : City I, if uses σ i j u v then c u v else 0) =
        ∑ e : City I × City I, if uses σ i j e.1 e.2 then c e.1 e.2 else 0 :=
    (Fintype.sum_prod_type (fun e : City I × City I => if uses σ i j e.1 e.2 then c e.1 e.2 else 0)).symm
  have hfinset :
      (∑ e : City I × City I, if uses σ i j e.1 e.2 then c e.1 e.2 else 0) =
        ∑ e ∈ (L ++ L.map Prod.swap).toFinset, c e.1 e.2 := by
    rw [← Finset.sum_subset (subset_univ (L ++ L.map Prod.swap).toFinset)]
    · refine Finset.sum_congr rfl fun e he => if_pos ((mem_block_symm_toFinset σ i j e).mp he)
    · intro e _ he
      exact if_neg (fun h => he ((mem_block_symm_toFinset σ i j e).mpr h))
  rw [hprod, hfinset]
  rw [List.sum_toFinset (fun e : City I × City I => c e.1 e.2) (block_symm_nodup σ hij)]
  rw [List.map_append, List.sum_append, List.map_map]
  have hrev : (fun e : City I × City I => c e.1 e.2) ∘ Prod.swap = fun e => c e.1 e.2 := by
    funext e
    exact hc e.2 e.1
  rw [hrev, ← two_mul]
  simp only [L, block, segment, List.map_append, List.sum_append, sum_map_arcs]

/-- The objective of `liftEdges` equals the weighted sum of all segment path costs. -/
theorem objective_liftEdges (σ : Equiv.Perm I)
    (w : I → I → ℝ) (hs : ∀ i j, w i j = w j i) (hz : ∀ i, w i i = 0)
    (c : City I → City I → ℝ) (hc : ∀ u v, c u v = c v u) :
    FractionalCuts.objective c (liftEdges σ w) =
      ∑ i : I, ∑ j : I,
        w i j * TSPRealTours.pathCost c (anchor i) (interior i j) (anchor (σ i)) := by
  let pairs : Finset (I × I) := univ.filter (fun a : I × I => a.1 < a.2)
  let F : I → I → ℝ := fun i j => TSPRealTours.pathCost c (anchor i) (interior i j) (anchor (σ i))
  have hterm : ∀ u v : City I,
      c u v * liftEdges σ w u v =
        ∑ a ∈ pairs, w a.1 a.2 * (if uses σ a.1 a.2 u v then c u v else 0) := by
    intro u v
    have hev : event σ (u, v) = pairs.filter (fun a => uses σ a.1 a.2 u v) := by
      ext a
      simp [event, pairs]
    rw [liftEdges, hev, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have hlhs :
      FractionalCuts.objective c (liftEdges σ w) =
        ∑ a ∈ pairs, (w a.1 a.2 * F a.1 a.2 + w a.1 a.2 * F a.2 a.1) := by
    unfold FractionalCuts.objective
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner :
        (∑ v : City I, ∑ u : City I, ∑ a ∈ pairs,
          w a.1 a.2 * (if uses σ a.1 a.2 u v then c u v else 0)) =
        ∑ a ∈ pairs, w a.1 a.2 *
          (∑ u : City I, ∑ v : City I, if uses σ a.1 a.2 u v then c u v else 0) := by
      calc
        (∑ v : City I, ∑ u : City I, ∑ a ∈ pairs,
            w a.1 a.2 * (if uses σ a.1 a.2 u v then c u v else 0))
            = ∑ v : City I, ∑ a ∈ pairs, ∑ u : City I,
                w a.1 a.2 * (if uses σ a.1 a.2 u v then c u v else 0) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ a ∈ pairs, ∑ v : City I, ∑ u : City I,
              w a.1 a.2 * (if uses σ a.1 a.2 u v then c u v else 0) := Finset.sum_comm
        _ = ∑ a ∈ pairs, w a.1 a.2 *
              (∑ u : City I, ∑ v : City I, if uses σ a.1 a.2 u v then c u v else 0) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hlt : a.1 < a.2 := (mem_filter.mp ha).2
    rw [sum_uses_cost σ c hc hlt]
    dsimp only [F]
    ring
  have hrhs :
      (∑ i : I, ∑ j : I, w i j * F i j) =
        ∑ a ∈ pairs, (w a.1 a.2 * F a.1 a.2 + w a.1 a.2 * F a.2 a.1) := by
    let g : I × I → ℝ := fun a => w a.1 a.2 * F a.1 a.2
    have hsplit :
        (∑ a : I × I, g a) =
          (∑ a ∈ pairs, g a) + ∑ a ∈ univ.filter (fun a : I × I => a.2 < a.1), g a := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (I × I)) (fun a => a.1 < a.2) g]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (univ.filter (fun a : I × I => ¬ a.1 < a.2)) (fun a => a.2 < a.1) g]
      have hgt :
          (univ.filter (fun a : I × I => ¬ a.1 < a.2)).filter (fun a => a.2 < a.1) =
            univ.filter (fun a : I × I => a.2 < a.1) := by
        ext a
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun h => not_lt_of_gt h
      have hdiag :
          ∑ a ∈ (univ.filter (fun a : I × I => ¬ a.1 < a.2)).filter (fun a => ¬ a.2 < a.1), g a =
            0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h1 : ¬ a.1 < a.2 := (mem_filter.mp (mem_filter.mp ha).1).2
        have h2 : ¬ a.2 < a.1 := (mem_filter.mp ha).2
        have heq : a.1 = a.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp [g, heq, hz]
      rw [hgt, hdiag, add_zero]
    have hupper :
        (∑ a ∈ univ.filter (fun a : I × I => a.2 < a.1), g a) =
          ∑ a ∈ pairs, w a.1 a.2 * F a.2 a.1 := by
      symm
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro a ha
        simp only [pairs, mem_filter, mem_univ, true_and] at ha ⊢
        exact ha
      · intro a _ b _ hab
        exact Prod.swap_injective hab
      · intro a ha
        simp only [mem_coe, mem_filter, mem_univ, true_and] at ha
        refine ⟨a.swap, ?_, Prod.swap_swap a⟩
        simp only [pairs, mem_coe, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        exact ha
      · intro a _
        dsimp only [g]
        rw [Prod.fst_swap, Prod.snd_swap, hs a.2 a.1]
    change (∑ i : I, ∑ j : I, g (i, j)) = _
    rw [← Fintype.sum_prod_type, hsplit, hupper, ← Finset.sum_add_distrib]
  exact hlhs.trans hrhs.symm

#print axioms event_not_isMatching
#print axioms objective_liftEdges

end DetourEvents

end PrismDetour
