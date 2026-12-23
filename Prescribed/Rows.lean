import Prescribed.Contacts
import SearchLaw.Count

/-!
# Prescribed endpoints in the graph without the root

The search from y omits x. Each of the three edges at x has frequency one third.
Each marked pair away from the contacts has separation frequency two thirds.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}
variable {D : Finset E} {L : Finset (SearchGroup V E)} {c : SearchGroup V E}
    {v : V} {q : ℕ} {X : Fin (3*q) → Finset E}

variable {U : Finset V}

/-- Choose the low edges from the search and add all three edges at x. -/
theorem SearchGroups.low_at_terminal (h : SearchGroups g y U L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hu : insert y U = (univ.erase r).erase x) :
    ∃ D, LowEdges L D ∧ Disjoint D (star g r) ∧ star g x \ star g r ⊆ D := by
  obtain ⟨B,hB⟩ := h.low
  let D := (B ∪ star g x) \ star g r
  refine ⟨D,?_,disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2),
    fun e he => mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩⟩
  intro c hc
  have hiff (e) (he : e ∈ c.edges) : e ∈ D ↔ e ∈ B := by
    obtain ⟨hr,hx⟩ := not_or.mp (mt mem_union.mpr
      (mem_sdiff.mp ((h.without_two hl hu hc).2.2.2 he)).2)
    simp [D,hr,hx]
  refine ⟨fun hi => (hB c hc).1 ((hiff _ (h.incident c hc).1).mp hi),?_⟩
  have heq : D ∩ c.edges = B ∩ c.edges := by
    ext e
    by_cases he : e ∈ c.edges
    · simp [he,hiff e he]
    simp [he]
  rw [heq,(hB c hc).2]

omit [Fintype V] in
/-- At a vertex with no root edge the marked pair suffices for the whole group. -/
theorem SearchGroups.marked_hit (h : SearchGroups g y U L)
    (hg : Quartic g) (hcl : c ∈ L) (hc' : 2 ≤ c.edges.card)
    (hnr : c.center ≠ r) (ht : ¬ Touch g r c.center)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hp : M c.center ⊆ star g c.center \ D ∧ (c.edges.card = 2 → M c.center = c.edges))
    (hb : ∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) =
      q * (if e ∈ D then 1 else 2))
    (hs : (∑ i, if Odd (X i ∩ M c.center).card then 1 else 0) = q * 2)
    (i) (he : Even (X i ∩ star g c.center).card) : (X i ∩ c.edges).Nonempty := by
  obtain ⟨hhi,heq⟩ := hp
  have hh := pair_hit (D := X) (hm c.center).2 (fun e h => by
    have her : e ∉ star g r := fun hi => ht ⟨hnr.symm,e,mem_inter.mpr
      ⟨hi,(hm c.center).1 h⟩⟩
    rw [hb e her,if_neg (mem_sdiff.mp (hhi h)).2]) hs i
  by_cases h₂ : c.edges.card = 2
  · rwa [heq h₂] at hh
  exact hit_large hg he (h.incident c hcl).2 (by omega) (hm _).1 hh

/-- Each row meets each group of at least two edges. Only x and y have odd degrees. -/
theorem SearchGroups.terminal_rows (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hu : insert y U = (univ.erase r).erase x)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hf : ∀ b ∈ L, b.center = y → b.edges = star g y \ (star g r ∪ star g x))
    (hd : LowEdges L D) (hdx : star g x \ star g r ⊆ D)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hp : ∀ c ∈ L, c.center ∈ U → 2 ≤ c.edges.card →
      M c.center ⊆ star g c.center \ D ∧ (c.edges.card = 2 → M c.center = c.edges))
    (hc : ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∃ u ∈ Q, ∃ w ∈ P, (M v ∩ star g u).Nonempty ∧ (M v ∩ star g w).Nonempty) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, Disjoint (X i) (star g r)) ∧
      (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z x + z y) ∧
      (∀ i c, c ∈ L → 2 ≤ c.edges.card → (X i ∩ c.edges).Nonempty) ∧
      (∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2)) ∧
      ∀ v ≠ r, ¬ Touch g r v → (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2 := by
  let A := univ.filter fun v => v ≠ r ∧ ¬ Touch g r v
  obtain ⟨q,hq,X,hr,he,hb,hs⟩ := two_terminal_counts hg hl h6 hn hm
    (show r ∉ A by simp [A]) (fun v h => (mem_filter.mp h).2.2) hx hy hxy
    (fun Q K P h h₁ h₂ _ => hc Q K P h h₁ h₂) (fun e => if e ∈ D then 1 else 2)
    (fun e => by by_cases h : e ∈ D <;> simp [h])
  refine ⟨q,hq,X,hr,he,?_,hb,fun v hv hnr => hs v (mem_filter.mpr ⟨mem_univ _,hv,hnr⟩)⟩
  intro i c hcl hc'
  obtain ⟨hce,hnr,hnx,_⟩ := h.without_two hl hu hcl
  have hodd (j) := terminal_degree (he j) hnx
  by_cases ht : Touch g r c.center
  · exact h.contact_hit hg hl h6 hn hu hf hd hdx hcl ht hc' hr hodd hb i
  have hny : c.center ≠ y := fun h => ht (h.symm ▸ hy)
  exact h.marked_hit hg hcl hc' hnr ht hm (hp c hcl ((mem_insert.mp hce).resolve_left hny) hc')
    hb (hs _ (mem_filter.mpr ⟨mem_univ _,hnr,ht⟩)) i (Nat.not_odd_iff_even.mp (mt (hodd i).mp hny))

#print axioms SearchGroups.terminal_rows


theorem SearchGroups.terminal_edges (h : SearchGroups g y U L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hu : insert y U = (univ.erase r).erase x) :
    L.biUnion SearchGroup.edges = (univ \ star g r) \ (star g x \ star g r) := by
  rw [h.cover,hu]
  ext e
  simp only [mem_inside,mem_erase,mem_univ,mem_sdiff,CycleMidpoint.star_iff hl]
  tauto

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem singles_subset (L : Finset (SearchGroup V E)) :
    singles L ⊆ L.biUnion SearchGroup.edges := by
  intro e he
  obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨c,hc,?_⟩
  split at he
  · exact he
  exact (not_mem_empty _ he).elim

theorem SearchGroups.terminal_count (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hu : insert y U = (univ.erase r).erase x) (hyu : y ∉ U)
    (hx : Touch g r x) (hy : Touch g r y)
    (hd : LowEdges L D) (hr : Disjoint D (star g r)) (hdx : star g x \ star g r ⊆ D) :
    D.card = 2 * (singles L).card + 1 ∧ D.card < Fintype.card V := by
  have hk (c) (hc : c ∈ L) : 1 ≤ c.edges.card ∧ c.edges.card ≤ 3 := by
    refine ⟨card_pos.mpr ⟨_,(h.incident _ hc).1⟩,?_⟩
    obtain ⟨hce,_,_,hs⟩ := h.without_two hl hu hc
    apply Nat.le_of_lt_succ
    change c.edges.card < 4
    rw [← hg.degree c.center]
    apply card_lt_card
    refine ⟨(h.incident _ hc).2,fun hsub => ?_⟩
    rcases mem_insert.mp hce with e|e
    · obtain ⟨a,ha⟩ := hy.2
      have hh : a ∈ star g c.center := e.symm ▸ (mem_inter.mp ha).2
      exact (mem_sdiff.mp (hs (hsub hh))).2 (mem_union_left _ (mem_inter.mp ha).1)
    obtain ⟨b,_,he⟩ := h.parent_outside hc e
    exact (mem_sdiff.mp he).2 (hsub (mem_sdiff.mp he).1)
  have hc := h.count_low hd
  have heq : D ∩ L.biUnion SearchGroup.edges = D \ (star g x \ star g r) := by
    rw [h.terminal_edges hl hu,← inter_sdiff_assoc,← inter_sdiff_assoc,inter_univ,
      sdiff_eq_self_of_disjoint hr]
  rw [heq] at hc
  have h₁ : 2 * (∑ c ∈ L, c.edges.card) + 2 * (singles L).card =
      (∑ _ ∈ L, 4) + (D \ (star g x \ star g r)).card := by
    rw [h.count_singles,hc,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    have := hk c hc
    split_ifs <;> omega
  have h₂ : (D \ (star g x \ star g r)).card + 2 * (singles L).card ≤ ∑ _ ∈ L, 2 := by
    rw [hc,h.count_singles,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    split_ifs <;> omega
  have h₃ := card_erase_add_one (mem_univ r)
  have h₄ := card_erase_add_one (s := univ.erase r) (mem_erase.mpr ⟨hx.1.symm,mem_univ x⟩)
  rw [card_univ] at h₃
  rw [← hu,card_insert_of_not_mem hyu] at h₄
  have ht := hx.residual_three hg h6 hn
  have h₅ := card_sdiff_add_card_eq_card hdx
  have h₆ := card_sdiff_add_card_eq_card (show star g x \ star g r ⊆ univ \ star g r from
    fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩)
  have h₇ := card_sdiff_add_card_eq_card (subset_univ (star g r))
  rw [card_univ,Turns.four_count hg hl,hg.degree] at h₇
  rw [← card_biUnion h.blocks,h.terminal_edges hl hu,sum_const,smul_eq_mul,h.size] at h₁
  rw [sum_const,smul_eq_mul,h.size] at h₂
  omega

#print axioms SearchGroups.terminal_count


/-- A search edge at x connects it to the rest. All the other edges at x may be absent. -/
theorem SearchGroups.terminal_join (h : SearchGroups g y U L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hu : insert y U = (univ.erase r).erase x)
    {B : Finset E} (hr : Disjoint B (star g r)) (hx : (B ∩ star g x).Nonempty)
    (hh : ∀ c ∈ L, 2 ≤ c.edges.card → (B ∩ c.edges).Nonempty) :
    Joins g (B ∪ (singles L \ B)) (univ.erase r) := by
  intro i hi j hj f hf
  have H (e) (he : e ∈ B ∪ (singles L \ B)) : f (g e).1 = f (g e).2 := by
    have her : e ∉ star g r := by
      rcases mem_union.mp he with hb|hb
      · exact disjoint_left.mp hr hb
      have hs := singles_subset L (mem_sdiff.mp hb).1
      rw [h.terminal_edges hl hu] at hs
      exact (mem_sdiff.mp (mem_sdiff.mp hs).1).2
    refine hf e (mem_inter.mpr ⟨he,?_⟩)
    simpa only [mem_inside,mem_erase,mem_univ,and_true] using
      not_or.mp (mt (CycleMidpoint.star_iff hl).mpr her)
  have h₁ (v : V) (hv : v ∈ (univ.erase r).erase x) : f y = f v := by
    rw [← hu] at hv
    rcases mem_insert.mp hv with h'|h'
    · rw [h']
    exact h.after_repair hh f H v h'
  have h₂ (v : V) (hv : v ∈ univ.erase r) : f y = f v := by
    by_cases hvx : v = x
    · subst v
      obtain ⟨e,he⟩ := hx
      obtain ⟨hB,hx⟩ := mem_inter.mp he
      have hr' := not_or.mp (mt (CycleMidpoint.star_iff hl).mpr (disjoint_left.mp hr hB))
      have hfe := H e (mem_union_left _ hB)
      rcases (CycleMidpoint.star_iff hl).mp hx with h|h
      · rw [← h]
        exact (h₁ _ (mem_erase.mpr ⟨(hl e).symm.trans_eq h,
          mem_erase.mpr ⟨hr'.2,mem_univ _⟩⟩)).trans hfe.symm
      rw [← h]
      exact (h₁ _ (mem_erase.mpr ⟨(hl e).trans_eq h,
        mem_erase.mpr ⟨hr'.1,mem_univ _⟩⟩)).trans hfe
    exact h₁ _ (mem_erase.mpr ⟨hvx,hv⟩)
  exact (h₂ i hi).symm.trans (h₂ j hj)

#print axioms SearchGroups.terminal_join

end
end RailBridge.Paired
