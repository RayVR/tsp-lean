import SearchLaw.Count

/-!
# Metric tours from one search on a quartic atom

Each group of size at least three supplies two edges with mean load one third.
An edge in a group of size one has mean load four thirds.
The other edges have mean load two thirds.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}
open TSPRealTours FractionalCuts

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem search_use {q : ℕ} {X : Fin (3*q) → Finset E}
    (hd : Disjoint (singles L) D)
    (e : E) (hc : (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2)) :
    Use (fun _ => 1) X e + 2 * Use (fun _ => 1) (fun i => singles L \ X i) e =
      (q : ℝ) * (2 + (if e ∈ singles L then 2 else 0) - (if e ∈ D then 1 else 0)) := by
  have hx : Use (fun _ => 1) X e = (q : ℝ) * (if e ∈ D then 1 else 2) := by
    simpa only [Use,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat] using congrArg Nat.cast (α := ℕ) (β := ℝ) hc
  by_cases hs : e ∈ singles L
  · have hsum : Use (fun _ => 1) X e + Use (fun _ => 1) (fun i => singles L \ X i) e =
        3 * (q : ℝ) := by
      unfold Use
      rw [← sum_add_distrib,sum_congr rfl (g := fun _ => (1 : ℝ))
        (fun i _ => by by_cases h : e ∈ X i <;> simp [mem_sdiff,hs,h])]
      simp
    rw [if_neg (disjoint_left.mp hd hs)] at hx ⊢
    rw [if_pos hs]
    linarith
  rw [hx,if_neg hs]
  simp only [Use,mem_sdiff,hs,false_and,ite_false,sum_const_zero]
  split <;> ring

omit [Fintype V] [DecidableEq V] in
theorem search_price {q : ℕ} {X : Fin (3*q) → Finset E}
    (hd : Disjoint (singles L) D)
    (w : E → ℝ)
    (hc : ∀ e, w e ≠ 0 → (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2)) :
    (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ singles L \ X i, w e)) =
      (q : ℝ) * (2 * (∑ e, w e) + 2 * (∑ e ∈ singles L, w e) - ∑ e ∈ D, w e) := by
  have h (A : Fin (3*q) → Finset E) : (∑ i, ∑ e ∈ A i, w e) =
      ∑ e, Use (fun _ => 1) A e * w e := by rw [use_price]; simp
  rw [sum_add_distrib,← mul_sum,h X,h (fun i => singles L \ X i),mul_sum,← sum_add_distrib]
  simp_rw [← mul_assoc,← add_mul]
  have hf (A : Finset E) : (∑ e ∈ A, w e) = ∑ e, if e ∈ A then w e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hf (singles L),hf D,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : w e = 0
  · simp [he]
  rw [search_use hd e (hc e he)]
  split_ifs <;> ring

/-- One list of tours works for all metrics. The two edge sets determine the price bound. -/
theorem SearchGroups.tours (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : ∃ b ∈ L, b.center = r ∧ b.edges = star g r)
    (hd : LowEdges L D) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (3*q) → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v z, c u z ≤ c u v + c v z) →
        let w := fun e => c (g e).1 (g e).2
        (∑ i, pathCost c o (l i) o) ≤
          (q : ℝ) * (2 * (∑ e, w e) + 2 * (∑ e ∈ singles L, w e) - ∑ e ∈ D, w e) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q,hq,X,he,hh,hc⟩ := h.rows hg hl h6 hn hr hd
  choose l ht hcost using fun i => parity_completion_tour o (he i) (h.connected (hh i))
  refine ⟨q,hq,l,ht,fun c cs cz ct => ?_⟩
  exact (sum_le_sum fun i _ => hcost i c cs cz ct).trans_eq
    (search_price hd.disjoint (fun e => c (g e).1 (g e).2) (fun e _ => hc e))

#print axioms SearchGroups.tours

/-- A metric-independent list on each quartic atom. The extra charge is on S.
The saving on D includes two more edges than twice the size of S. -/
theorem atom_search_tours (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : V) :
    ∃ S D : Finset E, Disjoint S D ∧ D.card = 2 * S.card + 2 ∧ D.card ≤ Fintype.card V ∧
      Disjoint S (star g o) ∧ (D ∩ star g o).card = 2 ∧
      ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (3*q) → List V, (∀ i, IsTour o (l i)) ∧
        ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
          (∀ u v z, c u z ≤ c u v + c v z) →
          (∑ i, pathCost c o (l i) o) ≤ (q : ℝ) * (4 * objective c (graphPoint 4 g) +
            2 * (∑ e ∈ S, c (g e).1 (g e).2) - ∑ e ∈ D, c (g e).1 (g e).2) := by
  obtain ⟨L,h,hr⟩ := full_search hg hl o
  obtain ⟨D,hd⟩ := h.low
  obtain ⟨h₁,h₂⟩ := h.count hg hl hr hd
  obtain ⟨q,hq,l,ht,hc⟩ := h.tours hg hl h6 hn hr hd o
  obtain ⟨hs,hcard⟩ := h.first_star hg hr hd
  refine ⟨singles L,D,hd.disjoint,h₁,h₁.symm ▸ h₂,hs,hcard,q,hq,l,ht,fun c cs cz ct => ?_⟩
  refine (hc c cs cz ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs]
  push_cast
  ring

#print axioms atom_search_tours

theorem search_range {S : Finset E} {o : V} (he : D.card = 2*S.card + 2)
    (hs : D.card ≤ Fintype.card V) (hdis : Disjoint S (star g o)) (hcard : (D ∩ star g o).card = 2)
    (w : E → ℝ) {a b d : ℝ} (hd : 0 ≤ d) (ho : ∀ e ∈ star g o, b ≤ w e)
    (hw : ∀ e ∉ star g o, a ≤ w e ∧ w e ≤ a+d) :
    2 * (∑ e ∈ S, w e) - (∑ e ∈ D, w e) ≤ (Fintype.card V - (2:ℝ)) * d - 2*b := by
  have hu : (∑ e ∈ S, w e) ≤ S.card * (a+d) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S)
      (fun e h => (hw e (disjoint_left.mp hdis h)).2)
  have hv : 2 * S.card * a + 2*b ≤ ∑ e ∈ D, w e := by
    have hcount := card_sdiff_add_card_inter D (star g o)
    have hcd : (D \ star g o).card = 2 * S.card := by omega
    have h₁ := sum_le_sum (s := D \ star g o) (fun e h => (hw e (mem_sdiff.mp h).2).1)
    have h₂ := sum_le_sum (s := D ∩ star g o) (fun e h => ho e (mem_inter.mp h).2)
    rw [sum_const,nsmul_eq_mul,hcd] at h₁
    rw [sum_const,nsmul_eq_mul,hcard] at h₂
    push_cast at h₁ h₂
    exact (add_le_add h₁ h₂).trans_eq (by
      rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter])
  have he' : (D.card : ℝ) = 2 * S.card + 2 := by exact_mod_cast he
  have hs' : (D.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hs
  linarith only [hu,hv,congrArg (· * d) he',mul_le_mul_of_nonneg_right hs' hd]

/-- The interior prices lie between a and a+d. The first star has lower bound b.
Three times the tour cost is at most four times the half-point cost plus (n−2)d−2b. -/
theorem atom_price_range (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : V)
    {c : V → V → ℝ} (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z)
    {a b d : ℝ} (hd : 0 ≤ d) (ho : ∀ e ∈ star g o, b ≤ c (g e).1 (g e).2)
    (hw : ∀ e ∉ star g o, a ≤ c (g e).1 (g e).2 ∧ c (g e).1 (g e).2 ≤ a+d) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o ≤
      4 * objective c (graphPoint 4 g) + (Fintype.card V - (2:ℝ)) * d - 2*b := by
  obtain ⟨S,D,_,he,hs,hdis,hcard,q,hq,l,ht,hc⟩ := atom_search_tours hg hl h6 hn o
  have hprice := search_range he hs hdis hcard (fun e => c (g e).1 (g e).2) hd ho hw
  let B := 4 * objective c (graphPoint 4 g) + (Fintype.card V - (2:ℝ)) * d - 2*b
  have hbound : (∑ i, 3 * pathCost c o (l i) o) ≤ ∑ _ : Fin (3*q), B := by
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    push_cast
    unfold B
    linarith only [hc c cs cz ct,mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg q)]
  have hpos : 0 < (univ : Finset (Fin (3*q))).card := by simp [hq]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (card_pos.mp hpos) hbound
  exact ⟨l i,ht i,hi⟩

#print axioms atom_price_range

end
end RailBridge.Paired
