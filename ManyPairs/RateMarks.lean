import ManyPairs.Spanning
import ManyPairs.ParityRates

/-!
# Smaller frequencies on edges outside the search

A split cut with one connector needs a lower bound only if both marked edges cross
the original cut. Two connectors suffice by themselves.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

omit [Fintype V] [DecidableEq J] in
theorem split_rate_bound
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (p : E → ℕ) (a : ℕ)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4*a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (hh : ∀ j, ∀ e ∈ M j, p e = 2*a)
    (hc : ∀ j, ∀ f : V → Bool, (∀ e ∈ M j, f (g e).1 ≠ f (g e).2) →
      2*a ≤ ∑ e ∈ univ \ M j, p e * jump (f (g e).1) (f (g e).2))
    (f : V ⊕ J → Bool) (hn : PathSubtour.Nonconstant f) :
    4*a ≤ ∑ e, Sum.elim p (fun _ => 2*a) e * jump
      (f (manySplit g v M e).1) (f (manySplit g v M e).2) := by
  let U := univ.filter fun j => f (.inl (v j)) ≠ f (.inr j)
  let r (x : V) := f (.inl x)
  let s (e : E) (x : V) := f (manySplitVertex v M e x)
  have hconn : (∑ j, 2*a * jump (r (v j)) (f (.inr j))) = 2*a * U.card := by
    rw [← mul_sum]
    simp only [U,r,card_filter,ne_eq,jump,ite_not]
  rw [Fintype.sum_sum_type]
  change 4*a ≤ (∑ e, p e * jump (s e (g e).1) (s e (g e).2)) +
    ∑ j, 2*a * jump (r (v j)) (f (.inr j))
  rw [hconn]
  by_cases hu : 2 ≤ U.card
  · exact le_add_left (le_trans (by omega : 4*a ≤ 2*a * 2) (Nat.mul_le_mul_left _ hu))
  have hsame (e) (x) (he : ∀ j ∈ U, v j = x → e ∉ M j) : s e x = r x := by
    unfold s r
    cases h : manySplitVertex v M e x with
    | inl y =>
      have ht := manyCollapse_splitVertex v M e x
      rw [h] at ht
      rw [show y = x from ht]
    | inr k =>
      obtain ⟨hk,heM⟩ := (manySplitVertex_eq_inr_iff v M hd _ _ _).mp h
      rw [← hk]
      exact Eq.symm (Classical.byContradiction fun hne =>
        he k (mem_filter.mpr ⟨mem_univ _,hne⟩) hk heM)
  rcases eq_empty_or_nonempty U with hempty|hpos
  · have hf (x : V ⊕ J) : f x = r (manyCollapse v x) := by
      cases x with
      | inl u => rfl
      | inr j =>
        exact Eq.symm (Classical.byContradiction fun hne =>
          not_mem_empty j (hempty ▸ (mem_filter.mpr ⟨mem_univ _,hne⟩ : j ∈ U)))
    have hnc : PathSubtour.Nonconstant r := by
      obtain ⟨x,y,hxy⟩ := hn
      exact ⟨_,_,by rw [hf x,hf y] at hxy; exact hxy⟩
    have hs (e x) : s e x = r x := hsame e x (by simp [hempty])
    simpa only [hs,hempty,card_empty,mul_zero,add_zero] using horig r hnc
  obtain ⟨j,hj⟩ := card_eq_one.mp (show U.card = 1 from by have := card_pos.mpr hpos; omega)
  have hother (e) (he : e ∉ M j) : ∀ x, s e x = r x :=
    fun x => hsame e x (by simp [hj,he])
  rw [hj,card_singleton,mul_one]
  suffices 2*a ≤ ∑ e, p e * jump (s e (g e).1) (s e (g e).2) by omega
  by_cases hcross : ∀ e ∈ M j, r (g e).1 ≠ r (g e).2
  · refine (hc j r hcross).trans ?_
    have hsub : (∑ e ∈ univ \ M j, p e * jump (s e (g e).1) (s e (g e).2)) ≤
        ∑ e, p e * jump (s e (g e).1) (s e (g e).2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    apply le_trans _ hsub
    exact le_of_eq (sum_congr rfl fun e he => by simp [hother e (mem_sdiff.mp he).2])
  push_neg at hcross
  obtain ⟨e,he,hflat⟩ := hcross
  have hflip : r (v j) ≠ f (.inr j) :=
    (mem_filter.mp (show j ∈ U by rw [hj]; simp)).2
  have hmark : s e (v j) = f (.inr j) :=
    congrArg f ((manySplitVertex_eq_inr_iff v M hd _ _ _).mpr ⟨rfl,he⟩)
  have hstay (x) (hx : x ≠ v j) : s e x = r x :=
    hsame e x (by simp [hj,hx.symm])
  have hdiff : s e (g e).1 ≠ s e (g e).2 := by
    rcases (CycleMidpoint.star_iff hl).mp ((hm j).1 he) with hv|hv
    · rw [hv,hmark,hstay _ (fun h => hl e (hv.trans h.symm))]
      rw [hv] at hflat
      exact hflip.symm.trans_eq hflat
    rw [hv,hmark,hstay _ (fun h => hl e (h.trans hv.symm))]
    rw [hv] at hflat
    exact hflat.trans_ne hflip
  apply le_trans _ (single_le_sum (f := fun t => p t * jump (s t (g t).1) (s t (g t).2))
    (fun _ _ => Nat.zero_le _) (mem_univ e))
  simp [hh j e he,jump,hdiff]

#print axioms split_rate_bound


theorem many_pairs_rates
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (p : E → ℕ) (a : ℕ) (ha : 0 < a) (hcap : ∀ e, p e ≤ 2*a)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4*a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (hh : ∀ j, ∀ e ∈ M j, p e = 2*a)
    (hc : ∀ j, ∀ f : V → Bool, (∀ e ∈ M j, f (g e).1 ≠ f (g e).2) →
      2*a ≤ ∑ e ∈ univ \ M j, p e * jump (f (g e).1) (f (g e).2))
    : ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*(a*q)) → Finset E, (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * (2*a) := by
  let H := manySplit g v M
  let B : E ⊕ J → ℕ := Sum.elim p (fun _ => 2*a)
  have hB (e) : B e ≤ 2*a := by
    cases e with
    | inl e => exact hcap e
    | inr j => exact le_rfl
  obtain ⟨q,hq,D,hD,hfreq⟩ := parity_rates
    (manySplit_loopless hl v M) (3*a) (by omega) B
    (fun e => by have := hB e; omega)
    (fun f e he => le_trans (by have := hB e; omega : 2 * B e ≤ 4*a)
      (split_rate_bound hl p a horig v M hm hd hh hc f ⟨_,_,he⟩))
  let X i := univ.filter fun e => Sum.inl e ∈ D i
  refine ⟨q,hq,?_⟩
  rw [← mul_assoc]
  refine ⟨X,fun i => manySplit_project_edges (D i) v M (hD i),?_,?_⟩
  · intro e
    simpa only [X,mem_filter,mem_univ,true_and,B,Sum.elim_inl] using hfreq (.inl e)
  · intro j
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hfreq (.inr j))
    exact if_congr (manySplit_project_pair (D i) hl v M (fun j => (hm j).1) hd (hD i) j).symm
      rfl rfl

#print axioms many_pairs_rates


variable {r : V} {L : Finset (SearchGroup V E)} {D : Finset E}

theorem SpanningGroups.many_rates
    (h : SpanningGroups g r (univ.erase r) L)
    (hd : SearchQuota g r L D) (p : E → ℕ) (a : ℕ)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (ha : 0 < a) (hcap : ∀ e, p e ≤ 2*a)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4*a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (hp : ∀ e ∉ D, p e = 2 * a)
    (hc : ∀ (M : Finset E) (v : V), M ⊆ star g v \ D → M.card = 2 →
      (∃ c ∈ L, c.center = v ∧
        (M ⊆ c.edges ∨ c.edges.card + 1 = (star g v).card)) →
      ∀ f : V → Bool, (∀ e ∈ M, f (g e).1 ≠ f (g e).2) →
        2 * a ≤ ∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * a * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e := by
  obtain ⟨M, hm, hdis, ht⟩ := h.marks hd
  have hrate (j) (e) (he : e ∈ M j) : p e = 2 * a := by
    exact hp e (mem_sdiff.mp ((hm j).1 he)).2
  have hcut (j) (f : V → Bool) (hf : ∀ e ∈ M j, f (g e).1 ≠ f (g e).2) :
      2 * a ≤ ∑ e ∈ univ \ M j, p e * jump (f (g e).1) (f (g e).2) := by
    apply hc (M j) j.val.center (hm j).1 (hm j).2
      ⟨j.val, (mem_filter.mp j.property).1, rfl, ht j⟩ f hf
  obtain ⟨q, hq, X, heven, hfreq, hodd⟩ :=
    many_pairs_rates hl p a ha hcap horig (fun j => j.val.center) M
      (fun j => ⟨(hm j).1.trans sdiff_subset, (hm j).2⟩) hdis hrate hcut
  refine ⟨q,hq,?_⟩
  rw [mul_assoc 3 a q]
  refine ⟨X,heven,?_,hfreq⟩
  intro i f hf u v
  have hroot (x : V) : f r = f x := by
    by_cases hxr : x = r
    · rw [hxr]
    apply h.connect f
    · intro c hcL
      by_cases hsize : 2 ≤ c.edges.card
      · let j : ↥(L.filter fun c => 2 ≤ c.edges.card) :=
          ⟨c, mem_filter.mpr ⟨hcL, hsize⟩⟩
        have hhit : (X i ∩ M j).Nonempty := by
          apply pair_hit (hm j).2
          · intro e heM
            rw [hfreq e, hrate j e heM]
            ring
          · rw [hodd j]
            ring
        have hgroup := mark_hit (CycleMidpoint.degree_even (heven i) _)
          (h.incident c hcL).2 ((hm j).1.trans sdiff_subset) hhit (ht j)
        obtain ⟨e, hec⟩ := hgroup
        exact ⟨e, (mem_inter.mp hec).2, hf e (mem_union_left _ (mem_inter.mp hec).1)⟩
      have hlink := (h.incident c hcL).1
      have hpos := card_pos.mpr ⟨c.link, hlink⟩
      have hone : c.edges.card = 1 := by omega
      have hs : c.link ∈ singles L :=
        mem_biUnion.mpr ⟨c, hcL, by simp [hone, hlink]⟩
      by_cases hx : c.link ∈ X i
      · exact ⟨c.link, hlink, hf c.link (mem_union_left _ hx)⟩
      exact ⟨c.link, hlink, hf c.link (mem_union_right _ (mem_sdiff.mpr ⟨hs, hx⟩))⟩
    exact mem_erase.mpr ⟨hxr, mem_univ x⟩
  exact (hroot u).symm.trans (hroot v)

#print axioms SpanningGroups.many_rates

end
end RailBridge.Paired
