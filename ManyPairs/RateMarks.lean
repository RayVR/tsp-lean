import ManyPairs.Spanning
import ManyPairs.LowSplit
import ManyPairs.PortMean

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

/-- Each high pair has a hit. Each low pair has at most one hit. -/
theorem many_pairs_rates {K : Type} [Fintype K] [DecidableEq K]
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
    (u : K → V) (N : K → Finset E) (hu : Function.Injective u)
    (hn : ∀ k, N k ⊆ star g (u k) ∧ (N k).card = 2 ∧ ∀ e ∈ N k, p e ≤ a)
    : ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*(a*q)) → Finset E, (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      (∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * (2*a)) ∧
      ∀ k, (∑ i, if Odd (X i ∩ N k).card then 1 else 0) = q * ∑ e ∈ N k, p e := by
  let H := manySplit g v M
  let B : E ⊕ J → ℕ := Sum.elim p (fun _ => 2*a)
  have hB (e) : B e ≤ 2*a := by
    cases e with
    | inl e => exact hcap e
    | inr j => exact le_rfl
  let t : E → E ⊕ J := .inl
  let R (k : K) := (N k).image t
  have ht : Function.Injective t := Sum.inl_injective
  have hflat (k) (e) (he : e ∈ N k) (x) : manySplitVertex v M e x = Sum.inl x := by
    have hem : marksAt v M e x = ∅ := by
      ext j
      simp only [not_mem_empty,iff_false]
      intro hj
      have h1 := hh j e (mem_filter.mp hj).2.2
      have h2 := (hn k).2.2 e he
      omega
    simp [manySplitVertex,hem]
  have hi (k) : R k ⊆ star H (.inl (u k)) ∧ (R k).card = 2 := by
    refine ⟨?_, (card_image_of_injective _ ht).trans (hn k).2.1⟩
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have hs := (CycleMidpoint.star_iff hl).mp ((hn k).1 he)
    apply (CycleMidpoint.star_iff (manySplit_loopless hl v M)).mpr
    simpa only [H,t,manySplit,hflat k e he,Sum.inl.injEq] using hs
  have hsmall (k) : ∑ e ∈ R k, B e ≤ 2*a := by
    unfold R
    rw [sum_image ht.injOn]
    have h' := sum_le_sum (s := N k) (fun e h => (hn k).2.2 e h)
    rw [sum_const,(hn k).2.1,smul_eq_mul] at h'
    exact h'
  obtain ⟨q,hq,D,hD,hfreq,hodd⟩ :=
    low_pairs_rates (manySplit_loopless hl v M) B a ha hB
      (split_rate_bound hl p a horig v M hm hd hh hc) (fun k => Sum.inl (u k)) R hi
      (fun _ _ hne h => (hne (hu (Sum.inl.inj h))).elim) hsmall
  let X i := univ.filter fun e => Sum.inl e ∈ D i
  refine ⟨q,hq,X,fun i => manySplit_project_edges (D i) v M (hD i),?_,?_,?_⟩
  · intro e
    simpa only [X,mem_filter,mem_univ,true_and,B,Sum.elim_inl] using hfreq (.inl e)
  · intro j
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hfreq (.inr j))
    exact if_congr (manySplit_project_pair (D i) hl v M (fun j => (hm j).1) hd (hD i) j).symm
      rfl rfl
  · intro k
    have heq (i) : (D i ∩ R k).card = (X i ∩ N k).card := by
      rw [← card_image_of_injective _ ht]
      congr 1
      ext e
      cases e <;> simp [X,R,t]
    have h := hodd k
    simp_rw [heq] at h
    rw [h]
    unfold R
    rw [sum_image ht.injOn]
    rfl

#print axioms many_pairs_rates

/-- Additional pairs bound the mean charge at each vertex. -/
theorem port_pair_rates (hg : Quartic g)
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
    (htype : ∀ e, p e ≤ a ∨ p e = 2*a)
    (hex : ∀ x, ∃ e ∈ star g x, p e = 2*a)
    (hthird : ∀ (A : Finset E) (x : V), A ⊆ star g x → A.card = 2 →
      (∀ e ∈ A, p e = 2*a) →
      (∃ e ∈ star g x \ A, p e = 2*a) →
      ∀ f : V → Bool, (∀ e ∈ A, f (g e).1 ≠ f (g e).2) →
        2*a ≤ ∑ e ∈ univ \ A, p e * jump (f (g e).1) (f (g e).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*(a*q)) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      (∀ j i, (X i ∩ M j).Nonempty) ∧
      ∀ x, (∑ i, portCharge (X i ∩ star g x).card) ≤ 3*(a*q) := by
  let D (x : V) := (star g x).filter fun e => p e ≤ a
  let K := {x : V // 2 ≤ (D x).card}
  let T := {x : V // (D x).card < 2 ∧ ¬ ∃ j, v j = x}
  have low (k : K) : ∃ A ⊆ star g k.val, A.card = 2 ∧ ∀ e ∈ A, p e ≤ a := by
    obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq k.property
    exact ⟨A,hA.trans (filter_subset _ _),hsize,fun _ he => (mem_filter.mp (hA he)).2⟩
  choose N hN hNs hNl using low
  have high (t : T) : ∃ A ⊆ star g t.val, A.card = 2 ∧ (∀ e ∈ A, p e = 2*a) ∧
      ∃ e ∈ star g t.val \ A, p e = 2*a := by
    let B := star g t.val \ D t.val
    have hB : 3 ≤ B.card := by
      unfold B
      rw [card_sdiff (show D t.val ⊆ star g t.val from filter_subset _ _),hg.degree]
      have := t.property.1
      omega
    have hi (e) (he : e ∈ B) : p e = 2*a :=
      (htype e).resolve_left fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)
    obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq (show 2 ≤ B.card by omega)
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (B \ A).card by rw [card_sdiff hA]; omega)
    obtain ⟨heB,heA⟩ := mem_sdiff.mp he
    exact ⟨A,hA.trans sdiff_subset,hsize,fun i h => hi i (hA h),e,
      mem_sdiff.mpr ⟨(mem_sdiff.mp heB).1,heA⟩,hi e heB⟩
  choose R hR hRs hRh hRt using high
  let z : J ⊕ T → V := Sum.elim v Subtype.val
  let B : J ⊕ T → Finset E := Sum.elim M R
  have hz (i) : B i ⊆ star g (z i) ∧ (B i).card = 2 := by
    cases i with
    | inl j => exact hm j
    | inr t => exact ⟨hR t,hRs t⟩
  have hb (i j) (hne : i ≠ j) (heq : z i = z j) : Disjoint (B i) (B j) := by
    rcases i with i|t <;> rcases j with j|s
    · exact hd i j (fun h => hne (congrArg Sum.inl h)) heq
    · exact (s.property.2 ⟨i,heq⟩).elim
    · exact (t.property.2 ⟨j,heq.symm⟩).elim
    · exact (hne (congrArg Sum.inr (Subtype.ext heq))).elim
  have hr (i) : ∀ e ∈ B i, p e = 2*a := by
    cases i with
    | inl j => exact hh j
    | inr t => exact hRh t
  have hc' (i) (f : V → Bool) (h : ∀ e ∈ B i, f (g e).1 ≠ f (g e).2) :
      2*a ≤ ∑ e ∈ univ \ B i, p e * jump (f (g e).1) (f (g e).2) := by
    cases i with
    | inl j => exact hc j f h
    | inr t => exact hthird (R t) _ (hR t) (hRs t) (hRh t) (hRt t) f h
  obtain ⟨q,hq,X,he,hf,hhit,hmiss⟩ :=
    many_pairs_rates hl p a ha hcap horig z B hz hb hr hc'
      (fun k : K => k.val) N Subtype.val_injective (fun k => ⟨hN k,hNs k,hNl k⟩)
  have meet (j) (i) : (X i ∩ B j).Nonempty := by
    apply pair_hit (hz j).2
    · intro e heB
      rw [hf e,hr j e heB]
      ring
    · rw [hhit j]
      ring
  refine ⟨q,hq,X,he,hf,fun j => meet (.inl j),?_⟩
  intro x
  refine port_mean (hg.degree x) (fun i => CycleMidpoint.degree_even (he i) _) ?_ ?_ ?_
  · intro e _
    rw [hf e]
    exact (Nat.mul_le_mul_left q (hcap e)).trans_eq (by ring)
  · obtain ⟨e,he',hh'⟩ := hex x
    exact ⟨e,he',by rw [hf,hh']; ring⟩
  by_cases h : 2 ≤ (D x).card
  · let k : K := ⟨x,h⟩
    refine .inr ⟨N k,hN k,hNs k,?_⟩
    rw [hmiss k,mul_sum]
    exact sum_congr rfl fun e _ => (hf e).symm
  left
  obtain ⟨j,hj⟩ : ∃ j, z j = x := by
    by_cases h' : ∃ j, v j = x
    · obtain ⟨j,hj⟩ := h'
      exact ⟨.inl j,hj⟩
    exact ⟨.inr ⟨x,lt_of_not_ge h,h'⟩,rfl⟩
  intro i
  apply (meet j i).mono
  exact inter_subset_inter (Subset.refl _) (hj ▸ (hz j).1)

#print axioms port_pair_rates

variable {r : V} {L : Finset (SearchGroup V E)} {D : Finset E}

theorem SpanningGroups.many_rates
    (h : SpanningGroups g r (univ.erase r) L)
    (hd : SearchQuota g r L D) (p : E → ℕ) (a : ℕ)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (ha : 0 < a) (hcap : ∀ e, p e ≤ 2*a)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4*a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (hg : Quartic g) (hp : ∀ e ∉ D, p e = 2 * a)
    (htype : ∀ e, p e ≤ a ∨ p e = 2*a)
    (hex : ∀ x, ∃ e ∈ star g x, p e = 2*a)
    (hc : ∀ (M : Finset E) (v : V), M ⊆ star g v → M.card = 2 →
      (∀ e ∈ M, p e = 2*a) →
      ((∃ c ∈ L, c.center = v ∧
        (M ⊆ c.edges ∨ c.edges.card + 1 = (star g v).card)) ∨
        (∃ e ∈ star g v \ M, p e = 2*a)) →
      ∀ f : V → Bool, (∀ e ∈ M, f (g e).1 ≠ f (g e).2) →
        2 * a ≤ ∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * a * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ x, (∑ i, portCharge (X i ∩ star g x).card) ≤ 3*a*q := by
  obtain ⟨M, hm, hdis, ht⟩ := h.marks hd
  have hrate (j) (e) (he : e ∈ M j) : p e = 2 * a := by
    exact hp e (mem_sdiff.mp ((hm j).1 he)).2
  have hcut (j) (f : V → Bool) (hf : ∀ e ∈ M j, f (g e).1 ≠ f (g e).2) :
      2 * a ≤ ∑ e ∈ univ \ M j, p e * jump (f (g e).1) (f (g e).2) := by
    exact hc (M j) j.val.center ((hm j).1.trans sdiff_subset) (hm j).2 (hrate j)
      (.inl ⟨j.val, (mem_filter.mp j.property).1, rfl, ht j⟩) f hf
  obtain ⟨q, hq, X, heven, hfreq, hhit, hport⟩ :=
    port_pair_rates hg hl p a ha hcap horig (fun j => j.val.center) M
      (fun j => ⟨(hm j).1.trans sdiff_subset, (hm j).2⟩) hdis hrate hcut htype hex
      (fun A x hA hs htop he => hc A x hA hs htop (.inr he))
  refine ⟨q,hq,?_⟩
  rw [mul_assoc 3 a q]
  refine ⟨X,heven,?_,hfreq,hport⟩
  intro i f hf u v
  have hroot (x : V) : f r = f x := by
    by_cases hxr : x = r
    · rw [hxr]
    apply h.connect f
    · intro c hcL
      by_cases hsize : 2 ≤ c.edges.card
      · let j : ↥(L.filter fun c => 2 ≤ c.edges.card) :=
          ⟨c, mem_filter.mpr ⟨hcL, hsize⟩⟩
        have hgroup := mark_hit (CycleMidpoint.degree_even (heven i) _)
          (h.incident c hcL).2 ((hm j).1.trans sdiff_subset) (hhit j i) (ht j)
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
