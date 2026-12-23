import ManyPairs.Count
import TreeSigns
import ManyPairs.Frequencies

/-!
# A length bound for all multigraphs with minimum cut at least four

In each row a marked pair meets the chosen edge set.
The missing one-edge groups can be doubled within the total budget.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

omit [Fintype V] [DecidableEq E] in
theorem star_lower [Nontrivial V] (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (v : V) : 4 ≤ (star g v).card := by
  obtain ⟨u,hu⟩ := exists_ne v
  have hk := hc (fun x => decide (x = v)) ⟨u,v,by simp [hu]⟩
  rw [star,card_filter]
  refine hk.trans_eq (sum_congr rfl fun e _ => ?_)
  simp only [jump,ne_eq,ite_not]

theorem search_minimum_four (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) (r : V) :
    ∃ L, SearchGroups g r (univ.erase r) L := by
  apply search_groups hl (not_mem_erase r univ)
  rw [insert_erase (mem_univ _)]
  intro v _ u _ f hf
  by_contra hn
  have hb := hc f ⟨v,u,hn⟩
  have hz : boundary g f = 0 :=
    sum_eq_zero fun e _ => by simp [jump,hf e (by simp)]
  omega

/-- A choice of one edge per group connects the graph. Parallel edges in two
different groups would give a connected set of fewer than n−1 edges. -/
theorem SearchGroups.single_no_parallel (h : SearchGroups g r (univ.erase r) L)
    {e : E} (he : e ∈ singles L) :
    ¬ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap) := by
  obtain ⟨b,hb,hbe⟩ := mem_biUnion.mp he
  have hbe' : b.edges = {e} := by
    split at hbe
    · next hsize => exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hbe)
        (by rw [hsize,card_singleton])).symm
    exact (not_mem_empty _ hbe).elim
  rintro ⟨d,hd,hdg⟩
  have hall := h.covers_all
  obtain ⟨a,ha,had⟩ := mem_biUnion.mp (hall.symm ▸ mem_univ d :
    d ∈ L.biUnion SearchGroup.edges)
  have hab : a ≠ b := fun eq => hd (mem_singleton.mp (hbe' ▸ (eq ▸ had : d ∈ b.edges) :
    d ∈ ({e} : Finset E)))
  let p (c : SearchGroup V E) := if c = a then d else c.link
  let T := (L.erase b).image p
  have ht : Connected g T := by
    intro f hf x y
    have hg' (c) (hc : c ∈ L) : ∃ t ∈ c.edges, f (g t).1 = f (g t).2 := by
      by_cases heq : c = b
      · subst c
        have hi := hf d (mem_image.mpr ⟨a,mem_erase.mpr ⟨hab,ha⟩,by simp [p]⟩)
        refine ⟨e,by simp [hbe'],?_⟩
        rcases hdg with h₁|h₂
        · rwa [h₁] at hi
        rw [h₂] at hi
        exact hi.symm
      refine ⟨p c,?_,hf _ (mem_image_of_mem p (mem_erase.mpr ⟨heq,hc⟩))⟩
      unfold p
      split
      · next hca => exact hca.symm ▸ had
      exact (h.incident c hc).1
    have hu (u) : f r = f u := by
      by_cases hru : u = r
      · rw [hru]
      exact h.connect f hg' u (mem_erase.mpr ⟨hru,mem_univ _⟩)
    exact (hu x).symm.trans (hu y)
  have hsize := (DoubleTree.rank_le ht).trans (card_image_le (s := L.erase b) (f := p))
  have heq := h.size
  rw [card_erase_of_mem (mem_univ _),card_univ] at heq
  exact (not_le.mpr (card_erase_lt_of_mem hb)) (heq.le.trans hsize)

#print axioms SearchGroups.single_no_parallel

/-- The price excess on a parallel edge costs no reserve.
The shortfall on a low-frequency edge costs its amount.
The excess on a singleton costs twice its amount. -/
theorem SearchGroups.price_reserve (h : SearchGroups g r (univ.erase r) L)
    (hd : Disjoint (singles L) D) (hs : 2 * (singles L).card + 2 ≤ D.card)
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    2 * (∑ e ∈ singles L, w e) - (∑ e ∈ D, w e) + 2*a ≤ ∑ e, z e := by
  have hu := sum_le_sum (s := singles L)
    (fun e he => (hhi e).resolve_right (h.single_no_parallel he))
  have hv := sum_le_sum (s := D) (fun e _ => hlo e)
  have hadd : (∑ e ∈ singles L, z e) + ∑ e ∈ D, z e ≤ ∑ e, z e := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hz e)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hv
  have hs' : 2 * ((singles L).card : ℝ) + 2 ≤ D.card := by exact_mod_cast hs
  linarith only [hu,hv,hadd,mul_le_mul_of_nonneg_right hs' ha]

#print axioms SearchGroups.price_reserve

omit [Fintype V] [DecidableEq V] in
theorem low_cost_row {q : ℕ} {X : Fin (3*q) → Finset E}
    (hq : 0 < q) (hd : Disjoint (singles L) D)
    (hc : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2))
    (w : E → ℝ) {a Z : ℝ}
    (hs : 2 * (∑ e ∈ singles L, w e) - (∑ e ∈ D, w e) + 2*a ≤ Z) :
    ∃ i, 3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ singles L \ X i, w e) + 2*a ≤
      2 * (∑ e, w e) + Z := by
  letI : Nonempty (Fin (3*q)) := ⟨⟨0,by omega⟩⟩
  have hp := search_price hd w (fun e _ => hc e)
  have ha : (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ singles L \ X i, w e) + 2*a)) ≤
      ∑ _i : Fin (3*q), (2 * (∑ e, w e) + Z) := by
    rw [sum_add_distrib,← mul_sum,hp,sum_const,sum_const,card_univ,Fintype.card_fin]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty ha
  exact ⟨i,hi⟩

#print axioms low_cost_row

/-- Every search group with two or more members meets each row.
An edge of D occurs in one third of the rows. Each other edge occurs in two thirds. -/
theorem SearchGroups.many_rows
    (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hd : SearchQuota g r L D) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2) := by
  obtain ⟨M,hm,hdis,ht⟩ := h.marks hd
  let J := L.filter fun c => 2 ≤ c.edges.card
  obtain ⟨q,hq,X,he,hb,hs⟩ := many_pairs hl hc (fun j : ↥J => j.val.center) M
    (fun j => ⟨(hm j).1.trans sdiff_subset,(hm j).2⟩) hdis
    (fun e => if e ∈ D then 1 else 2) (fun e => by by_cases hi : e ∈ D <;> simp [hi])
  refine ⟨q,hq,X,he,fun i => h.connected ?_,hb⟩
  intro c hcl hsize
  let j : ↥J := ⟨c,mem_filter.mpr ⟨hcl,hsize⟩⟩
  have hh := pair_hit (D := X) (hm j).2
    (fun e h => by rw [hb e,if_neg (mem_sdiff.mp ((hm j).1 h)).2]) (hs j) i
  exact mark_hit (CycleMidpoint.degree_even (he i) _) (h.incident c hcl).2
    ((hm j).1.trans sdiff_subset) hh (ht j)

#print axioms SearchGroups.many_rows

/-- On edges without a parallel copy, a price above the base price costs twice its excess.
On any edge a price below the base price costs the shortfall. -/
theorem mincut_four_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (w z : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (hz : ∀ e, 0 ≤ z e)
    (hlo : ∀ e, a ≤ w e + z e)
    (hhi : ∀ e, 2 * w e ≤ 2 * a + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤ 2 * (∑ e, w e) + ∑ e, z e := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨L,h⟩ := search_minimum_four hl hc v
  obtain ⟨D,hd⟩ := h.low_many
  obtain ⟨q,hq,X,he,hh,hb⟩ := h.many_rows hl hc hd
  have hu := h.price_reserve (high_single hd) (h.reserve hl (star_lower hc) hd) w z ha hz hlo hhi
  obtain ⟨i,hi⟩ := low_cost_row hq (high_single hd) hb w hu
  exact ⟨_,_,he i,hh i,hi⟩

#print axioms mincut_four_cost

/-- A connected spanning even multigraph of length at most (2m − 2)/3.
The graph can have parallel edges and unequal degrees. -/
theorem mincut_four_length [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * (X.card + 2 * F.card) + 2 ≤ 2 * Fintype.card E := by
  obtain ⟨X,F,he,hh,hw⟩ := mincut_four_cost g hl hc (fun _ => 1) (fun _ => 0)
    (a := 1) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => Or.inl (by norm_num))
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero,card_univ] at hw
  exact ⟨X,F,he,hh,by exact_mod_cast hw⟩

#print axioms mincut_four_length

end
end RailBridge.Paired
