import ManyPairs.CutWeight

/-!
# The price of higher edge frequencies

A group has at most two edges that can require the higher frequency.
Two positive charges together fit the local budget. A single one needs
a bound on the second largest incident weight.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {D : Finset E}
    {y : E → ℝ}

omit [Fintype E] in
theorem local_cost_bound {S B : Finset E} {l : E}
    (hBS : B ⊆ S) (hBcard : B.card ≤ 2)
    (hlS : l ∈ S) (hlB : l ∉ B)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (htop : ∀ e ∈ B, y e ≤ y l) (hmass : 2 ≤ ∑ e ∈ S, y e)
    (hsecond : ∀ e ∈ B, 4 * y e + 1 ≤ 2 * ∑ a ∈ S, y a) :
    (∑ e ∈ B, max 0 (4 * y e - 3)) ≤ 2 * ((∑ e ∈ S, y e) - 2) := by
  let P := B.filter fun e => 0 < 4 * y e - 3
  have hsub : P ⊆ B := filter_subset _ _
  have hs : (∑ e ∈ B, max 0 (4 * y e - 3)) = ∑ e ∈ P, (4 * y e - 3) := by
    rw [show (∑ e ∈ B, max 0 (4 * y e - 3)) = ∑ e ∈ P, max 0 (4 * y e - 3) from
      (sum_subset hsub (fun e he hn => max_eq_left
        (le_of_not_gt fun hp => hn (mem_filter.mpr ⟨he,hp⟩)))).symm]
    exact sum_congr rfl fun e he => max_eq_right (mem_filter.mp he).2.le
  rw [hs]
  have hh := (card_le_card hsub).trans hBcard
  rcases show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega with h|h|h
  · rw [card_eq_zero.mp h,sum_empty]
    linarith
  · obtain ⟨e,he⟩ := card_eq_one.mp h
    rw [he,sum_singleton]
    linarith [hsecond e (hsub (by simp [he]))]
  obtain ⟨e,f,hef,heq⟩ := card_eq_two.mp h
  have he := hsub (show e ∈ P by simp [heq])
  have hf := hsub (show f ∈ P by simp [heq])
  have hel : e ≠ l := fun h => hlB (h ▸ he)
  have hfl : f ≠ l := fun h => hlB (h ▸ hf)
  have hup : ({e,f,l} : Finset E) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hBS he,hBS hf,hlS⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hup (fun e _ _ => (hy e).1.le)
  rw [sum_insert (by simp [hef,hel]),sum_pair hfl] at hsum
  rw [heq,sum_pair hef]
  linarith [htop e he,htop f hf,(hy l).2]

#print axioms local_cost_bound

/-- An edge that needs the higher frequency costs one unit.
The vertex of its group and the vertex of the pair share this charge. -/
theorem SearchGroups.charge_split
    (h : SearchGroups g r (univ.erase r) L) (hq : SearchQuota g r L D)
    (B : Finset E) (hB : B ⊆ D)
    (Q : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (hrest : ∀ e ∈ B, p e = 1 ∨ ∃ j, e ∈ Q j) :
    (B.card : ℝ) ≤ ∑ j : ↥(L.filter fun c => 2 ≤ c.edges.card),
      ((∑ e ∈ B ∩ j.val.edges, p e) + ∑ e ∈ Q j, (1 - p e)) := by
  let J := L.filter fun c => 2 ≤ c.edges.card
  have hsum (A : ↥J → Finset E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
      (hcov : ∀ e ∈ B, w e = 0 ∨ ∃ j, e ∈ A j) :
      ∑ e ∈ B, w e ≤ ∑ j, ∑ e ∈ A j, w e := by
    have hite (S : Finset E) : ∑ e ∈ S, w e = ∑ e, if e ∈ S then w e else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [hite]
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ B
    · rw [if_pos he]
      rcases hcov e he with hh|⟨j,hj⟩
      · simp [hh]
      exact (if_pos hj : (if e ∈ A j then w e else 0) = w e).symm.le.trans
        (single_le_sum (f := fun i => if e ∈ A i then w e else 0)
          (fun _ _ => ite_nonneg (hw e) le_rfl) (mem_univ j))
    rw [if_neg he]
    exact sum_nonneg fun _ _ => by split <;> simp [hw e]
  have hsrc := hsum (fun j => B ∩ j.val.edges) p (fun e => (hp e).1) (by
    intro e he
    obtain ⟨c,hc,hec⟩ := mem_biUnion.mp
      (show e ∈ L.biUnion SearchGroup.edges by rw [h.covers_all]; simp)
    have hn := card_pos.mpr (show (D ∩ c.edges).Nonempty from ⟨_,mem_inter.mpr ⟨hB he,hec⟩⟩)
    have hsize : 2 ≤ c.edges.card := by
      have ht := (hq c hc).2
      split at ht <;> omega
    exact .inr ⟨⟨c,mem_filter.mpr ⟨hc,hsize⟩⟩,mem_inter.mpr ⟨he,hec⟩⟩)
  have hdst := hsum Q (fun e => 1 - p e) (fun e => sub_nonneg.mpr (hp e).2)
    (fun e he => (hrest e he).imp_left fun ht => sub_eq_zero.mpr ht.symm)
  rw [sum_add_distrib]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hdst
  linarith only [hsrc,hdst]

#print axioms SearchGroups.charge_split

theorem SearchGroups.source_charge
    (h : SearchGroups g r (univ.erase r) L)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hdeg : ∀ v, 2 ≤ ∑ e ∈ star g v, y e)
    (hb : ∀ v, (star g v).card = 4 → ∀ e ∈ star g v, ∀ l ∈ star g v, e ≠ l →
      y e ≤ y l → 4 * y e + 1 ≤ 2 * ∑ a ∈ star g v, y a)
    (hp : ∀ c ∈ L, ∀ e ∈ c.edges, y e ≤ y c.link)
    (hq : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (hr : (star g r).card = 3 → A = ∅)
    {B : Finset E} (hB : B ⊆ A) (c : SearchGroup V E) (hcl : c ∈ L) :
    (∑ e ∈ B ∩ c.edges, max 0 (4 * y e - 3)) ≤
      2 * ((∑ e ∈ star g c.center, y e) - 2) ∧
      (c.edges.card = 2 → B ∩ c.edges = ∅) := by
  have hsub := inter_subset_inter (hB.trans hA) (Subset.refl c.edges)
  have hcount := card_le_card hsub
  have hquota := (hq c hcl).2
  have hn := hdeg c.center
  by_cases h0 : B ∩ c.edges = ∅
  · rw [h0,sum_empty]
    exact ⟨by linarith,fun _ => rfl⟩
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  have hlarge : 3 ≤ c.edges.card := by split at hquota <;> omega
  refine ⟨?_,fun he => by omega⟩
  have hi := h.incident c hcl
  have hle := card_le_card hi.2
  have hd4 := hd c.center
  have hfour : (star g c.center).card = 4 := by
    by_cases hh : c.center = r
    · by_contra hne
      have he : (star g r).card = 3 := by rw [← hh]; omega
      obtain ⟨a,ha⟩ := card_pos.mp hpos
      have hz := hB (mem_inter.mp ha).1
      rw [hr he] at hz
      exact not_mem_empty a hz
    obtain ⟨_,_,hm⟩ := h.parent_outside hcl (mem_erase.mpr ⟨hh,mem_univ _⟩)
    have hz := card_pos.mpr (show (star g c.center \ c.edges).Nonempty from ⟨_,hm⟩)
    rw [card_sdiff hi.2] at hz
    omega
  have hk : (B ∩ c.edges).card ≤ 2 := by
    split at hquota
    · next hx => have := hx.2.2; omega
    omega
  have hlink : c.link ∉ B ∩ c.edges := fun ht => (hq c hcl).1 (mem_inter.mp (hsub ht)).1
  exact local_cost_bound (inter_subset_right.trans hi.2) hk (hi.2 hi.1) hlink hy
    (fun e he => hp c hcl e (mem_inter.mp he).2) hn
    (fun e he => hb _ hfour e (hi.2 (mem_inter.mp he).2) c.link (hi.2 hi.1)
      (fun heq => hlink (heq ▸ he)) (hp c hcl e (mem_inter.mp he).2))

#print axioms SearchGroups.source_charge

end
end RailBridge.Paired
