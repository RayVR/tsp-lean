import ManyPairs.RateMarks

/-!
# Edge frequencies on a quartic graph with no proper minimum cut

Every nonconstant cut contains a search link. At each vertex use one more
search edge or a higher frequency on the omitted edges.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
    {r : V} {L : Finset (SearchGroup V E)} {A D : Finset E} {a u : ℕ}

omit [DecidableEq E] in
theorem cut_size_or_star (h6 : SixCuts g)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    6 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ∨
      ∃ v, (univ.filter fun e => f (g e).1 ≠ f (g e).2) = star g v := by
  let U := univ.filter fun v => f v = true
  have he (v) : decide (v ∈ U) = f v := by simp [U]
  have hp : U.Nonempty ∧ Uᶜ.Nonempty := by
    obtain ⟨x,y,hxy⟩ := hf
    cases hx : f x <;> cases hy : f y
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨⟨y,by simp [U,hy]⟩,⟨x,by simp [U,hx]⟩⟩
    · exact ⟨⟨x,by simp [U,hx]⟩,⟨y,by simp [U,hy]⟩⟩
    exact (hxy (hx.trans hy.symm)).elim
  by_cases h₁ : U.card = 1
  · obtain ⟨v,hv⟩ := card_eq_one.mp h₁
    refine Or.inr ⟨v,?_⟩
    have h (x) : f x = decide (x = v) := by rw [← he x,hv]; simp
    simp only [star,h]
  by_cases h₂ : Uᶜ.card = 1
  · obtain ⟨v,hv⟩ := card_eq_one.mp h₂
    refine Or.inr ⟨v,?_⟩
    have h (x) : decide (x = v) = !f x := by
      have hx : x ∉ U ↔ x = v := by rw [← mem_compl,hv,mem_singleton]
      rw [← he x,← decide_not]
      simp only [hx]
    have hiff : ∀ x y : Bool, ((!x) ≠ (!y)) ↔ x ≠ y := by decide
    simp only [star,h,hiff]
  have hu := card_pos.mpr hp.1
  have hc := card_pos.mpr hp.2
  left
  simpa only [card_filter,ne_eq,ite_not,boundary,he,jump] using h6 U (by omega) (by omega)

omit [Fintype V] [DecidableEq V] in
theorem sum_cut_rates (g : E → V × V) (p : E → ℕ) (f : V → Bool)
    (M : Finset E) :
    (∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2)) =
      ∑ e ∈ (univ.filter fun e => f (g e).1 ≠ f (g e).2) \ M, p e := by
  have heq : ((univ.filter fun e => f (g e).1 ≠ f (g e).2) \ M) =
      (univ \ M).filter (fun e => f (g e).1 ≠ f (g e).2) := by ext; simp [and_comm]
  rw [heq,sum_filter]
  simp only [jump,ne_eq,ite_not,mul_ite,mul_zero,mul_one]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem rate_floor (p : E → ℕ) (hu : ∀ e, u ≤ p e) (B : Finset E) :
    B.card * u ≤ ∑ e ∈ B, p e := by
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := B) (fun e _ => hu e)

omit [DecidableEq E] in
theorem SpanningGroups.link_crosses (h : SpanningGroups g r (univ.erase r) L)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    ∃ c ∈ L, f (g c.link).1 ≠ f (g c.link).2 := by
  by_contra! hn
  have hroot (v) : f r = f v := by
    by_cases hv : v = r
    · rw [hv]
    exact h.connect f (fun c hc => ⟨_,(h.incident c hc).1,hn c hc⟩)
      _ (mem_erase.mpr ⟨hv,mem_univ _⟩)
  obtain ⟨x,y,hxy⟩ := hf
  exact hxy ((hroot x).symm.trans (hroot y))

/-- Each cut contains one link of rate 2a. A four-edge cut at a vertex
needs a second edge of rate a if the other rates can be as small as a/2. -/
theorem SpanningGroups.rate_boundary (h : SpanningGroups g r (univ.erase r) L)
    (hg : Quartic g) (h6 : u < a → SixCuts g) (hd : SearchQuota g r L D)
    (p : E → ℕ) (hu : ∀ e, u ≤ p e) (hu2 : a ≤ 2*u)
    (hh : ∀ e ∉ D, p e = 2*a) (hi : ∀ e ∈ A, a ≤ p e)
    (ha : 2*a ≤ 3*u ∨ ∀ v, 2 ≤ (star g v ∩ A).card)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    4*a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2) := by
  have hrate := sum_cut_rates g p f ∅
  rw [sdiff_empty,sdiff_empty] at hrate
  rw [hrate]
  let C := univ.filter fun e => f (g e).1 ≠ f (g e).2
  obtain ⟨c,hc,hcf⟩ := h.link_crosses f hf
  have he : c.link ∈ C := mem_filter.mpr ⟨mem_univ _,hcf⟩
  have hc4 : 4 ≤ C.card := by
    simpa only [C,card_filter,ne_eq,ite_not,boundary,jump] using hg.cuts f hf
  change 4*a ≤ ∑ e ∈ C, p e
  rw [← sum_erase_add _ _ he,hh c.link (hd c hc).1]
  have hcount : (C.erase c.link).card = C.card - 1 := card_erase_of_mem he
  have hle := rate_floor p hu (C.erase c.link)
  by_cases hbig : 5 ≤ C.card
  · have := Nat.mul_le_mul_right u (show 4 ≤ (C.erase c.link).card by omega)
    omega
  by_cases hu' : a ≤ u
  · have := Nat.mul_le_mul_right u (show 3 ≤ (C.erase c.link).card by omega)
    omega
  rcases ha with h3|h2
  · have := Nat.mul_le_mul_right u (show 3 ≤ (C.erase c.link).card by omega)
    omega
  obtain ⟨v,hv⟩ := (cut_size_or_star (h6 (by omega)) f hf).resolve_left (by change ¬6 ≤ C.card; omega)
  change C = star g v at hv
  have hex : ∃ e ∈ C.erase c.link, e ∈ A := by
    by_contra! hn
    have hsub : star g v ∩ A ⊆ {c.link} := by
      rintro e hmem
      refine mem_singleton.mpr (Classical.byContradiction fun hne => ?_)
      exact hn e (mem_erase.mpr ⟨hne,hv.symm ▸ (mem_inter.mp hmem).1⟩) (mem_inter.mp hmem).2
    have := (card_le_card hsub).trans_eq (card_singleton _)
    have := h2 v
    omega
  obtain ⟨e,he',heA⟩ := hex
  rw [← sum_erase_add _ _ he']
  have ht := rate_floor p hu ((C.erase c.link).erase e)
  rw [card_erase_of_mem he',hcount,show C.card = 4 by omega] at ht
  norm_num at ht
  have := hi e heA
  omega

#print axioms SpanningGroups.rate_boundary

/-- At a vertex with a mark, the parent link remains outside the pair unless
the group contains all other incident edges. In that case all four edges belong to A. -/
theorem SpanningGroups.rate_star (h : SpanningGroups g r (univ.erase r) L)
    (hg : Quartic g)
    (hd : SearchQuota g r L D) (hall : L.biUnion SearchGroup.edges = A)
    (p : E → ℕ)
    (hh : ∀ e ∉ D, p e = 2*a) (hi : ∀ e ∈ A, a ≤ p e)
    (hr : 2 ≤ (star g r ∩ A).card → ∀ e ∈ star g r, a ≤ p e)
    (M : Finset E) (v : V) (hm : M ⊆ star g v) (hs : M.card = 2)
    (hc : (∃ c ∈ L, c.center = v ∧ (M ⊆ c.edges ∨ c.edges.card + 1 = (star g v).card)) ∨
      (∃ e ∈ star g v \ M, p e = 2*a)) :
    2*a ≤ ∑ e ∈ star g v \ M, p e := by
  have hallrate (hval : ∀ e ∈ star g v, a ≤ p e) :
      2*a ≤ ∑ e ∈ star g v \ M, p e := by
    have ht := sum_le_sum (s := star g v \ M)
      (fun e he => hval e (mem_sdiff.mp he).1)
    rw [sum_const,smul_eq_mul,card_sdiff hm,hg.degree,hs] at ht
    exact ht
  have hrest (e) (he : e ∈ star g v \ M) (hp : p e = 2*a) :
      2*a ≤ ∑ t ∈ star g v \ M, p t := by
    rw [← hp]
    exact single_le_sum (fun _ _ => Nat.zero_le _) he
  rcases hc.symm with ⟨t,ht,hp⟩|⟨c,hcL,hcv,ht⟩
  · exact hrest t ht hp
  by_cases hvr : v = r
  · apply hallrate
    rw [hvr]
    apply hr
    have hsize : 2 ≤ c.edges.card := by
      rcases ht with ht|ht
      · exact hs.symm.le.trans (card_le_card ht)
      rw [hg.degree] at ht
      omega
    apply hsize.trans
    apply card_le_card
    refine subset_inter ?_ ?_
    · rw [← hvr,← hcv]
      exact (h.incident c hcL).2
    rw [← hall]
    exact subset_biUnion_of_mem _ hcL
  obtain ⟨b,hb,hb'⟩ := h.parent_outside hcL
    (mem_erase.mpr ⟨hcv ▸ hvr,mem_univ _⟩)
  rw [hcv] at hb'
  rcases ht with hm'|hs'
  · have hbe : b.link ∈ star g v \ M := mem_sdiff.mpr
      ⟨(mem_sdiff.mp hb').1,fun he => (mem_sdiff.mp hb').2 (hm' he)⟩
    exact hrest b.link hbe (hh b.link (hd b hb).1)
  have hcsub := (h.incident c hcL).2
  rw [hcv] at hcsub
  have hstar : insert b.link c.edges = star g v :=
    eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp hb').1 hcsub)
      (by rw [card_insert_of_not_mem (mem_sdiff.mp hb').2,hs'])
  apply hallrate
  intro t ht
  apply hi
  rw [← hall]
  rw [← hstar] at ht
  rcases mem_insert.mp ht with htb|htc
  · exact mem_biUnion.mpr ⟨b,hb,htb.symm ▸ (h.incident b hb).1⟩
  exact mem_biUnion.mpr ⟨c,hcL,htc⟩

#print axioms SpanningGroups.rate_star

theorem SpanningGroups.rate_pair (h : SpanningGroups g r (univ.erase r) L)
    (hg : Quartic g) (hstrict : u < a → SixCuts g ∧ 4 ≤ Fintype.card V)
    (hd : SearchQuota g r L D) (hall : L.biUnion SearchGroup.edges = A)
    (p : E → ℕ) (hu : ∀ e, u ≤ p e) (hu2 : a ≤ 2*u)
    (hh : ∀ e ∉ D, p e = 2*a) (hi : ∀ e ∈ A, a ≤ p e)
    (hr : 2 ≤ (star g r ∩ A).card → ∀ e ∈ star g r, a ≤ p e)
    (M : Finset E) (v : V) (hm : M ⊆ star g v) (hs : M.card = 2)
    (hc : (∃ c ∈ L, c.center = v ∧ (M ⊆ c.edges ∨ c.edges.card + 1 = (star g v).card)) ∨
      (∃ e ∈ star g v \ M, p e = 2*a))
    (f : V → Bool) (hf : ∀ e ∈ M, f (g e).1 ≠ f (g e).2) :
    2*a ≤ ∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2) := by
  rw [sum_cut_rates]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < M.card by omega)
  let C := univ.filter fun e => f (g e).1 ≠ f (g e).2
  have hsub : M ⊆ C := fun e he => mem_filter.mpr ⟨mem_univ _,hf e he⟩
  change 2*a ≤ ∑ e ∈ C \ M, p e
  by_cases hsm : u < a
  case neg =>
    have hsize : 4 ≤ C.card := by
      simpa only [C,card_filter,ne_eq,ite_not,boundary,jump] using hg.cuts f ⟨_,_,hf e he⟩
    have hrest : 2 ≤ (C \ M).card := by rw [card_sdiff hsub]; omega
    have hmle := Nat.mul_le_mul_right u hrest
    exact le_trans (by omega : 2*a ≤ (C \ M).card * u) (rate_floor p hu _)
  obtain ⟨h6,hn⟩ := hstrict hsm
  rcases cut_size_or_star h6 f ⟨_,_,hf e he⟩ with hlarge|⟨x,hx⟩
  · change 6 ≤ C.card at hlarge
    have ht : 4 ≤ (C \ M).card := by rw [card_sdiff hsub]; omega
    exact le_trans (by omega : 2*a ≤ 4*u)
      ((Nat.mul_le_mul_right u ht).trans (rate_floor p hu _))
  change C = star g x at hx
  have hv : v = x := by
    by_contra hne
    have hboth : M ⊆ star g v ∩ star g x := subset_inter hm (hx ▸ hsub)
    have := (card_le_card hboth).trans (SixCuts.simple hg h6 hn _ _ hne)
    omega
  subst x
  rw [hx]
  exact h.rate_star hg hd hall p hh hi hr M v hm hs hc

#print axioms SpanningGroups.rate_pair

end
end RailBridge.Paired
