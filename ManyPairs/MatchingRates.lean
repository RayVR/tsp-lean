import ManyPairs.MatchingCuts
import ManyPairs.RateSearch

/-!
# Rate bounds for retained cuts

Give rate zero to omitted edges. If the maximum retained degree is three,
the count permits the higher rate on all retained edges.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {C A : Finset E}

omit [Fintype V] [DecidableEq V] in
private theorem retained_rate_sum (p : E → ℕ) (hzero : ∀ e ∉ A, p e = 0)
    (f : V → Bool) (M : Finset E) :
    (∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2)) =
      ∑ e ∈ (A.filter fun e => f (g e).1 ≠ f (g e).2) \ M, p e := by
  rw [sum_cut_rates]
  symm
  refine sum_subset (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ A)) (Subset.refl _)) ?_
  intro e he hnot
  obtain ⟨hef,hen⟩ := mem_sdiff.mp he
  have heA : e ∉ A := fun heA => hnot
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨heA,(mem_filter.mp hef).2⟩,hen⟩)
  exact hzero e heA

omit [Fintype V] [DecidableEq V] in
/-- Each nonconstant retained cut has total rate at least four. -/
theorem retained_rate_boundary
    (hmin : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (h2 : ∀ f : V → Bool,
      (A.filter fun e => f (g e).1 ≠ f (g e).2).card = 2 →
      ∀ e ∈ A, f (g e).1 ≠ f (g e).2 → e ∉ C)
    (p : E → ℕ) (hzero : ∀ e ∉ A, p e = 0)
    (htype : ∀ e ∈ A, p e = 1 ∨ p e = 2)
    (hhigh : ∀ e ∈ A \ C, p e = 2)
    (hex : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      ∃ e ∈ A, f (g e).1 ≠ f (g e).2 ∧ p e = 2)
    (f : V → Bool) (hn : PathSubtour.Nonconstant f) :
    4 ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2) := by
  let B := A.filter fun e => f (g e).1 ≠ f (g e).2
  have hsum := retained_rate_sum (g := g) p hzero f ∅
  simp only [sdiff_empty] at hsum
  rw [hsum]
  obtain ⟨e, heA, hecross, he2⟩ := hex f hn
  have he : e ∈ B := mem_filter.mpr ⟨heA, hecross⟩
  have hsize := hmin f hn
  change 2 ≤ B.card at hsize
  change 4 ≤ ∑ e ∈ B, p e
  by_cases hcard : B.card = 2
  · exact le_of_eq (by
      calc
        4 = ∑ d ∈ B, 2 := by simp [hcard]
        _ = ∑ d ∈ B, p d := by
          apply sum_congr rfl
          intro d hd
          rw [hhigh d (mem_sdiff.mpr ⟨(mem_filter.mp hd).1,
            h2 f hcard d (mem_filter.mp hd).1 (mem_filter.mp hd).2⟩)])
  rw [← sum_erase_add _ _ he, he2]
  have hlow := sum_le_sum (s := B.erase e) fun d hd =>
    (htype d (mem_filter.mp (mem_of_mem_erase hd)).1).elim (fun h => h.ge) (fun h => by omega)
  have hrest : 2 ≤ (B.erase e).card := by rw [card_erase_of_mem he]; omega
  have hone : (B.erase e).card ≤ ∑ d ∈ B.erase e, p d := by
    simpa only [sum_const, smul_eq_mul, mul_one] using hlow
  omega

omit [Fintype V] in
/-- A crossing rate-two pair leaves rate at least two outside the pair. -/
theorem retained_rate_pair
    (hmin : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (h2 : ∀ f : V → Bool,
      (A.filter fun e => f (g e).1 ≠ f (g e).2).card = 2 →
      ∀ e ∈ A, f (g e).1 ≠ f (g e).2 → e ∉ C)
    (h3 : ∀ (f : V → Bool) v (M : Finset E), M ⊆ star g v → M ⊆ A →
      M.card = 2 → ∀ e ∈ A, e ∉ M →
      (A.filter fun d => f (g d).1 ≠ f (g d).2) = insert e M →
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) → e ∉ C)
    (hg : Quartic g) (hdeg : ∀ v, 3 ≤ (star g v ∩ C).card)
    (p : E → ℕ) (hzero : ∀ e ∉ A, p e = 0)
    (htype : ∀ e ∈ A, p e = 1 ∨ p e = 2)
    (hhigh : ∀ e ∈ A \ C, p e = 2)
    (M : Finset E) (v : V) (hm : M ⊆ star g v) (hM : M.card = 2)
    (hrate : ∀ e ∈ M, p e = 2)
    (f : V → Bool) (hcross : ∀ e ∈ M, f (g e).1 ≠ f (g e).2)
    (hn : ∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) :
    2 ≤ ∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2) := by
  let B := A.filter fun e => f (g e).1 ≠ f (g e).2
  have hmA : M ⊆ A := by
    intro e he
    by_contra hne
    have hz := hzero e hne
    have hh := hrate e he
    omega
  have hmB : M ⊆ B := fun e he => mem_filter.mpr ⟨hmA he, hcross e he⟩
  have hnon : PathSubtour.Nonconstant f := by
    obtain ⟨x, y, _, _, hxy⟩ := hn
    exact ⟨x, y, hxy⟩
  have hsize := hmin f hnon
  rw [retained_rate_sum (g := g) p hzero f M]
  change 2 ≤ ∑ e ∈ B \ M, p e
  change 2 ≤ B.card at hsize
  have hrest : (B \ M).card = B.card - 2 := by rw [card_sdiff hmB, hM]
  by_cases htwo : B.card = 2
  · have heq : B = M := (eq_of_subset_of_card_le hmB (by rw [htwo, hM])).symm
    have hsub : M ⊆ star g v \ C := by
      intro e he
      refine mem_sdiff.mpr ⟨hm he, ?_⟩
      have heB : e ∈ B := by rw [heq]; exact he
      exact h2 f htwo e (mem_filter.mp heB).1 (mem_filter.mp heB).2
    have hcard := card_le_card hsub
    have hsplit := card_sdiff_add_card_inter (star g v) C
    have hC := hdeg v
    rw [hg.degree] at hsplit
    omega
  by_cases hthree : B.card = 3
  · have hone : (B \ M).card = 1 := by omega
    obtain ⟨e, heq⟩ := card_eq_one.mp hone
    have heB : e ∈ B := by
      have : e ∈ B \ M := by rw [heq]; simp
      exact (mem_sdiff.mp this).1
    have heM : e ∉ M := by
      have : e ∈ B \ M := by rw [heq]; simp
      exact (mem_sdiff.mp this).2
    have hcut : B = insert e M := by
      ext d
      constructor
      · intro hd
        by_cases hdM : d ∈ M
        · exact mem_insert_of_mem hdM
        have hd' : d ∈ B \ M := mem_sdiff.mpr ⟨hd, hdM⟩
        rw [heq] at hd'
        exact mem_insert.mpr (.inl (mem_singleton.mp hd'))
      · intro hd
        rcases mem_insert.mp hd with hde | hdM
        · exact hde ▸ heB
        exact hmB hdM
    have heC := h3 f v M hm hmA hM e (mem_filter.mp heB).1 heM hcut hn
    rw [heq, sum_singleton, hhigh e (mem_sdiff.mpr ⟨(mem_filter.mp heB).1, heC⟩)]
  have htwoRest : 2 ≤ (B \ M).card := by omega
  have hlow := sum_le_sum (s := B \ M) fun e he =>
    (htype e (mem_filter.mp (mem_sdiff.mp he).1).1).elim (fun h => h.ge) (fun h => by omega)
  have hone : (B \ M).card ≤ ∑ e ∈ B \ M, p e := by
    simpa only [sum_const, smul_eq_mul, mul_one] using hlow
  omega

#print axioms retained_rate_boundary
#print axioms retained_rate_pair

variable {r : V} {L : Finset (SearchGroup V E)} {D B : Finset E}

theorem SpanningGroups.retained_quota (h : SpanningGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hall : L.biUnion SearchGroup.edges = A) (hd : SearchQuota g r L D)
    (hout : Aᶜ ⊆ D) (hr : ∀ v, (star g v ∩ A).card ≤ (star g r ∩ A).card) :
    ∃ B ⊆ D, Aᶜ ⊆ B ∧ 2 * (singles L).card + 2 ≤ B.card + Aᶜ.card ∧
      (star g r ⊆ A ∨ B = Aᶜ) := by
  have hcount := h.reserve hl (fun v => by rw [hg.degree]; decide) hall hout hd
  simp only [hg.degree,Nat.sub_self,sum_const_zero,add_zero] at hcount
  by_cases hs : star g r ⊆ A
  · exact ⟨D,Subset.refl _,hout,hcount,.inl hs⟩
  have hc : (star g r ∩ A).card ≤ 3 := by
    have ht := card_lt_card (show star g r ∩ A ⊂ star g r from
      ⟨inter_subset_left,fun hn => hs (hn.trans inter_subset_right)⟩)
    rw [hg.degree] at ht
    omega
  have hlow := h.cubic_low hall hd (fun v => (hr v).trans hc)
  have hD : D = Aᶜ ∪ D ∩ A := by
    ext e
    by_cases he : e ∈ A
    · simp [he]
    simp [he, hout (mem_compl.mpr he)]
  have := card_union_le Aᶜ (D ∩ A)
  rw [← hD] at this
  exact ⟨Aᶜ,hout,Subset.refl _,by omega, .inr rfl⟩

#print axioms SpanningGroups.retained_quota

/-- A high pair at a star leaves two units of rate on the other edges. -/
theorem SpanningGroups.retained_star (h : SpanningGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hall : L.biUnion SearchGroup.edges = A) (hd : SearchQuota g r L D)
    (hmin : ∀ v, 3 ≤ (star g v ∩ A).card)
    (hBD : B ⊆ D) (hBA : Aᶜ ⊆ B) (hr : star g r ⊆ A ∨ B = Aᶜ)
    (p : E → ℕ) (hp : ∀ e, p e = if e ∈ Aᶜ then 0 else if e ∈ B then 1 else 2)
    (M : Finset E) (v : V) (hm : M ⊆ star g v) (hs : M.card = 2)
    (hc : (∃ c ∈ L, c.center = v ∧ (M ⊆ c.edges ∨ c.edges.card + 1 = (star g v).card)) ∨
      (∃ e ∈ star g v \ M, p e = 2))
    (f : V → Bool) (hf : ∀ e ∈ M, f (g e).1 ≠ f (g e).2)
    (hflat : ∀ x y, x ≠ v → y ≠ v → f x = f y) :
    2 ≤ ∑ e ∈ univ \ M, p e * jump (f (g e).1) (f (g e).2) := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < M.card by omega)
  rw [sum_cut_rates,← star_of_constant_away hl v f ⟨_,_,hf e he⟩ hflat]
  rcases hr with hsA|heq
  · have hi (e) (he : e ∈ A) : 1 ≤ p e := by
      rw [hp,if_neg (show e ∉ Aᶜ by simpa using he)]
      split <;> decide
    refine h.rate_star (a := 1) hg hd hall p ?_ hi (fun _ t ht => hi t (hsA ht)) M v hm hs hc
    intro e he
    rw [hp,if_neg (fun h => he (hBD (hBA h))),if_neg (fun h => he (hBD h))]
  · have hex : ((star g v ∩ A) \ M).Nonempty := by
      apply sdiff_nonempty.mpr
      intro hsub
      have := card_le_card hsub
      have := hmin v
      omega
    obtain ⟨t,ht⟩ := hex
    obtain ⟨hts,htM⟩ := mem_sdiff.mp ht
    obtain ⟨htv,htA⟩ := mem_inter.mp hts
    have ht2 : p t = 2 := by simp [hp,heq,htA]
    exact ht2.ge.trans (single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨htv,htM⟩))

#print axioms SpanningGroups.retained_star

end
end RailBridge.Paired
