import SignedLoads
import PairSeparation

/-!
# Edge and pair counts for arbitrary even terminal sets

Give each edge and each pair a target count of one or two per three rows.
The same list of edge sets realizes all targets after a common multiplication.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

/-- Prescribe the odd vertices. The load on each edge can be one or two thirds. -/
theorem parity_counts (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (S : Finset V) (hs : Even S.card) (b : E → ℕ) (hb : ∀ e, b e = 1 ∨ b e = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (3 * q) → Finset E,
      (∀ i, ∀ f : V → ZMod 2,
        (∑ e ∈ D i, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      ∀ e, (∑ i, if e ∈ D i then 1 else 0) = q * b e := by
  let J := {D : Finset E // ∀ f : V → ZMod 2,
    (∑ e ∈ D, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v}
  let L (j : J) (e : E) : ℕ := if e ∈ j.val then 1 else 0
  have h (w : E → ℝ) :
      ∃ j : J, (∑ e, (L j e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / (3 : ℕ) * w e := by
    obtain ⟨D,hD,hp⟩ := signed_edge_set hl hc S hs w
    refine ⟨⟨D,hD⟩,?_⟩
    have hcost : (∑ e, min (w e) (2 * w e)) ≤
        3 * ∑ e, (b e : ℝ) / 3 * w e := by
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rcases hb e with h|h
      · apply (min_le_left _ _).trans_eq
        rw [h]
        push_cast
        ring
      · apply (min_le_right _ _).trans_eq
        rw [h]
        push_cast
        ring
    simp only [L,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,zero_mul,one_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter,Nat.cast_ofNat]
    linarith only [hp,hcost]
  obtain ⟨q,hq,d,hd⟩ := signed_load 3 (by decide) L b h
  exact ⟨q,hq,fun i => (d i).val,fun i => (d i).property,hd⟩

#print axioms parity_counts

theorem halves_project_edges (D : Finset (E ⊕ V)) (g : E → V × V)
    (M : V → Finset E) (S : Finset V)
    (h : ∀ f : V × Bool → ZMod 2,
      (∑ e ∈ D, (f (halves g M e).1 + f (halves g M e).2)) =
        ∑ v ∈ S, f (v,false)) :
    ∀ f : V → ZMod 2,
    (∑ e ∈ univ.filter (fun e => Sum.inl e ∈ D), (f (g e).1 + f (g e).2)) =
        ∑ v ∈ S, f v := by
  intro f
  specialize h (f ∘ Prod.fst)
  rw [show D = univ.filter fun i => i ∈ D by simp, sum_filter,Fintype.sum_sum_type] at h
  simpa only [Function.comp_apply,halves,show ∀ x : ZMod 2, x+x = 0 by decide,ite_self,
    sum_const_zero,add_zero,sum_filter] using h


theorem halves_project_pair (D : Finset (E ⊕ V)) (S : Finset V)
    (hm : ∀ v, M v ⊆ star g v)
    (h : ∀ f : V × Bool → ZMod 2,
      (∑ e ∈ D, (f (halves g M e).1 + f (halves g M e).2)) =
        ∑ v ∈ S, f (v,false)) (v : V) :
    Sum.inr v ∈ D ↔ Odd ((univ.filter fun e => Sum.inl e ∈ D) ∩ M v).card := by
  let f (i : V × Bool) : ZMod 2 := if i = (v,true) then 1 else 0
  have hp (e) : f (halves g M (.inl e)).1 + f (halves g M (.inl e)).2 =
      if e ∈ M v then 1 else 0 := by
    simp only [f,halves,Prod.mk.injEq,decide_eq_true_eq]
    by_cases hl : (g e).1 = v <;> by_cases hr : (g e).2 = v
    · have hn : e ∉ M v := fun he => by
        have := hm v he
        simp [star,hl,hr] at this
      simp [hl,hr,hn]
    · simp [hl,hr]
    · simp [hl,hr]
    · have hn : e ∉ M v := fun he => by
        have := hm v he
        simp [star,hl,hr] at this
      simp [hl,hr,hn]
  let X : Finset E := univ.filter fun e => Sum.inl e ∈ D
  have hs : (((X ∩ M v).card : ℕ) : ZMod 2) + (if Sum.inr v ∈ D then 1 else 0) = 0 := by
    specialize h f
    rw [show D = univ.filter fun i => i ∈ D by simp,sum_filter,Fintype.sum_sum_type] at h
    have h₁ : (∑ e : E, if Sum.inl e ∈ D then (if e ∈ M v then (1 : ZMod 2) else 0)
        else 0) = ((X ∩ M v).card : ZMod 2) := by
      rw [← sum_filter,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [hp] at h
    rw [h₁] at h
    simp only [f,halves,Prod.mk.injEq,Bool.false_eq_true,and_false,ite_false,zero_add,
      and_true,sum_const_zero] at h
    have hk (i : V) : (if Sum.inr i ∈ D then if i = v then (1 : ZMod 2) else 0 else 0) =
        if i = v then if Sum.inr v ∈ D then 1 else 0 else 0 := by
      by_cases hv : i = v <;> simp [hv]
    simpa only [hk,sum_ite_eq',mem_univ,if_true] using h
  change Sum.inr v ∈ D ↔ Odd (X ∩ M v).card
  rw [← Nat.not_even_iff_odd,← ZMod.eq_zero_iff_even]
  by_cases hv : Sum.inr v ∈ D
  · simp only [if_pos hv] at hs
    exact iff_of_true hv (fun h => by simp [h] at hs)
  simp only [if_neg hv,add_zero] at hs
  exact iff_of_false hv (fun he => he hs)

/-- Each vertex has its own incident pair. Prescribe the odd vertices of each row.
Prescribe the edge frequencies and pair separation frequencies independently. -/
theorem pair_counts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (S : Finset V) (hs : Even S.card)
    (b : E → ℕ) (d : V → ℕ)
    (hb : ∀ e, b e = 1 ∨ b e = 2) (hd : ∀ v, d v = 1 ∨ d v = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, ∀ f : V → ZMod 2,
        (∑ e ∈ X i, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * d v := by
  let t (v : V) := (v,false)
  have ht : Function.Injective t := fun _ _ h => congrArg Prod.fst h
  have hh : Even (S.image t).card := by rwa [card_image_of_injective S ht]
  obtain ⟨q,hq,D,hp,hc⟩ := parity_counts (halves_loopless hl M) (halves_three hg hl h6 hn hm)
    (S.image t) hh (Sum.elim b d) (by rintro (e | v); exact hb e; exact hd v)
  simp_rw [sum_image ht.injOn] at hp
  refine ⟨q,hq,fun i => univ.filter (fun e => Sum.inl e ∈ D i),
    fun i => halves_project_edges _ _ _ _ (hp i),fun e => ?_,fun v => ?_⟩
  · simpa only [mem_filter,mem_univ,true_and,Sum.elim_inl] using hc (.inl e)
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hc (.inr v))
    exact if_congr (halves_project_pair (D i) _ (fun v => (hm v).1) (hp i) v).symm rfl rfl

#print axioms pair_counts


omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sum_inter_counts {I : Type} [Fintype I] {X : I → Finset E} (S : Finset E) :
    (∑ i, (X i ∩ S).card) =
      ∑ e ∈ S, ∑ i, if e ∈ X i then 1 else 0 := by
  calc
    (∑ i, (X i ∩ S).card) =
        ∑ i, ∑ e ∈ S, if e ∈ X i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ S, ∑ i, if e ∈ X i then 1 else 0 := by
      rw [sum_comm]

#print axioms sum_inter_counts

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Each pair meets every row if the two edge counts and the separation count
sum to twice the number of rows. -/
theorem pair_sum_hit {I : Type} [Fintype I] {D : I → Finset E} {B : Finset E}
    (hB : B.card = 2)
    (ht : (∑ e ∈ B, ∑ i, if e ∈ D i then 1 else 0) +
      (∑ i, if Odd (D i ∩ B).card then 1 else 0) = 2 * Fintype.card I)
    (i : I) : (D i ∩ B).Nonempty := by
  have h (j) : (D j ∩ B).card + (if Odd (D j ∩ B).card then 1 else 0) ≤ 2 := by
    have hle := (card_le_card (inter_subset_right (s₁ := D j) (s₂ := B))).trans hB.le
    split
    · next hj => obtain ⟨k,hk⟩ := hj; omega
    omega
  rw [← card_pos]
  by_contra! hzero
  have hlt := sum_lt_sum (s := univ) (fun j _ => h j) (by
    refine ⟨i,mem_univ i,?_⟩
    simp [Nat.eq_zero_of_le_zero hzero])
  rw [sum_add_distrib,sum_inter_counts,ht,sum_const,card_univ,smul_eq_mul] at hlt
  omega

#print axioms pair_sum_hit

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- An edge pair with all three frequencies two thirds is never empty. -/
theorem pair_hit {q : ℕ} {D : Fin (3 * q) → Finset E} {B : Finset E}
    (hB : B.card = 2)
    (hb : ∀ e ∈ B, (∑ i, if e ∈ D i then 1 else 0) = q * 2)
    (hd : (∑ i, if Odd (D i ∩ B).card then 1 else 0) = q * 2) (i : Fin (3 * q)) :
    (D i ∩ B).Nonempty := by
  apply pair_sum_hit hB _ i
  rw [sum_congr rfl hb,sum_const,hB,smul_eq_mul,hd,Fintype.card_fin]
  omega

#print axioms pair_hit

/-- The star pair at each vertex can be required to meet every row.
The odd vertex set is the same for every row. -/
theorem rows_hit_pairs (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (S : Finset V) (hs : Even S.card) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, ∀ f : V → ZMod 2,
        (∑ e ∈ X i, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * 2) ∧
      (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2) ∧
      ∀ i v, (X i ∩ M v).Nonempty := by
  obtain ⟨q,hq,X,hp,hb,hd⟩ := pair_counts hg hl h6 hn hm S hs
    (fun _ => 2) (fun _ => 2) (fun _ => Or.inr rfl) (fun _ => Or.inr rfl)
  exact ⟨q,hq,X,hp,hb,hd,fun i v => pair_hit (hm v).2 (fun e _ => hb e) (hd v) i⟩

#print axioms rows_hit_pairs

end
end RailBridge.Paired
