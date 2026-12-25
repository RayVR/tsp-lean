import ThreeConnections
import ConnectedFlowPair
import RepairTours

/-!
# A binary flow with two connected colors after contraction

One tree has color one and one tree has color zero.
A third tree corrects parity. A fixed set of edges K can contribute
to all three connections.
-/

namespace RailBridge.Paired

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {K : Finset E}

omit [Nonempty V] [DecidableEq E] in
theorem triple_density_of_six (h6 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
    (∀ e ∈ K, f (g e).1 = f (g e).2) →
    6 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    TripleDensity g K := by
  intro l hl
  by_cases hm : (univ.image l).card ≤ 1
  · omega
  have h := partition_edges g l 6 (fun _ => 0) (fun j hj ho => by
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    obtain ⟨v,hv⟩ := ho
    have he := h6 (fun i => decide (l i = j)) ⟨u,v,by simp [hu,hv]⟩
      (fun e he => by simp only [hl e he])
    simpa using he) (lt_of_not_ge hm)
  simp only [sum_const_zero,add_zero] at h
  omega

/-- A single flow works for all prices. Its two colors each connect with K. -/
theorem triple_density_flow (ha : Connected g univ) (hd : TripleDensity g K) :
    ∃ x : E → ZMod 2, Binary.Flow g x ∧
      ∀ b, Connected g (color (fun e => decide (x e = 1)) b ∪ K) := by
  obtain ⟨F,hF,hK,hc⟩ := three_connections ha hd
  have hd' (i j : Fin 3) (h : i ≠ j) : Disjoint (F i) (F j) := by
    rw [disjoint_left]
    intro e hi hj
    have hs := sum_le_sum_of_subset (subset_univ ({i,j} : Finset (Fin 3)))
      (f := fun k => if e ∈ F k then 1 else (0:ℕ))
    rw [sum_pair h,if_pos hi,if_pos hj] at hs
    exact absurd (hs.trans (hc e)) (by decide)
  let t (e) : ZMod 2 := if e ∈ F 0 then 1 else 0
  obtain ⟨x,hx,he⟩ := Binary.flow_on_complement (hF 2) t
  have ht (i : Fin 3) (hi : i ≠ 2) (e) (h : e ∈ F i) : x e = t e := by
    apply he
    exact fun he' => (mem_union.mp he').elim (disjoint_left.mp (hK i) h)
      (disjoint_left.mp (hd' i 2 hi) h)
  refine ⟨x,hx,?_⟩
  rintro (_|_)
  · apply connected_mono (hF 1)
    intro e h
    rcases mem_union.mp h with h|h
    · exact mem_union_right _ h
    have hn := disjoint_left.mp (hd' 1 0 (by decide)) h
    exact mem_union_left _ (by simp [color,ht 1 (by decide) e h,t,hn])
  apply connected_mono (hF 0)
  intro e h
  rcases mem_union.mp h with h|h
  · exact mem_union_right _ h
  exact mem_union_left _ (by simp [color,ht 0 (by decide) e h,t,h])

/-- A fixed set can contribute to all three connections.
Only two of its three charges exceed its price in the total. -/
theorem triple_density_tree (ha : Connected g univ) (hd : TripleDensity g K) (hw : ∀ e, 0 ≤ w e) :
    3 * fee g w ∅ ≤ (∑ e, w e) + 2 * ∑ e ∈ K, w e := by
  obtain ⟨F,hF,hK,hc⟩ := three_connections ha hd
  have he (i) : fee g w ∅ ≤ (∑ e ∈ K, w e) + ∑ e ∈ F i, w e := by
    rw [← sum_union (hK i).symm]
    exact fee_le ha (by rw [empty_union]; exact hF i)
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,copies_price] at hh
  have hle : (∑ e, (copies F e : ℝ) * w e) + (∑ e ∈ K, w e) ≤ ∑ e, w e := by
    rw [← filter_univ_mem K,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases h : e ∈ K
    · have hz : copies F e = 0 :=
        sum_eq_zero fun i _ => if_neg (disjoint_right.mp (hK i) h)
      simp [hz,h]
    simp only [if_neg h,add_zero]
    exact mul_le_of_le_one_left (hw e) (by exact_mod_cast hc e)
  push_cast at hh
  linarith only [hh,hle]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem shared_color_bound (ha : Connected g univ) {x : E → Bool}
    (hx : ∀ b, Connected g (color x b ∪ K)) (w : E → ℝ) :
    ∑ b, fee g w (color x b) ≤ ∑ e ∈ K, w e := by
  have hu (b) : Connected g (color x b ∪ K.filter fun e => x e ≠ b) := by
    refine connected_mono (hx b) ?_
    intro e he
    by_cases hb : x e = b
    · exact mem_union_left _ (by simp [color,hb])
    exact mem_union_right _ (mem_filter.mpr
      ⟨(mem_union.mp he).resolve_left (by simp [color,hb]),hb⟩)
  apply (sum_le_sum fun b _ => fee_le ha (hu b)).trans
  rw [Fintype.sum_bool,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun e _ => by cases h : x e <;> simp

#print axioms triple_density_of_six
#print axioms triple_density_flow
#print axioms triple_density_tree
#print axioms shared_color_bound

end
end RailBridge.Paired
