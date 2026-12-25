import CycleMidpoint.Blocks
import DoubleChoice
import EvenPairing
import PairBase
import Prescribed.Separators

/-!
# An orientation that survives each vertex deletion

Let a shore have four boundary edges, two of them at an external vertex.
Put these two edges in one pair at that vertex.
All such shores give the same partition of the four incident edges.
Two perfect matchings give each edge a tail and a head.
Each pair contains one edge in each direction.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {S T : Finset V}

omit [DecidableEq E] in
private theorem cut_lower (hg : Quartic g) (hs : S.Nonempty) (hr : r ∉ S) :
    4 ≤ (border g S).card := by
  obtain ⟨v,hv⟩ := hs
  rw [card_border_boundary]
  exact hg.cuts _ ⟨v,r,by simp [hv,hr]⟩

/-- Nested shores give the same pair. Incomparable shores give disjoint pairs. -/
private theorem tight_pairs (hg : Quartic g) (hs : r ∉ S) (ht : r ∉ T)
    (hS : (border g S).card = 4) (hT : (border g T).card = 4)
    (ha : (star g r ∩ border g S).card = 2) (hb : (star g r ∩ border g T).card = 2) :
    star g r ∩ border g T = star g r ∩ border g S ∨
    star g r ∩ border g T = star g r \ (star g r ∩ border g S) := by
  by_cases h : T ⊆ S
  · exact .inl (eq_of_subset_of_card_le (root_border_mono ht hs h) (by omega))
  by_cases k : S ⊆ T
  · exact .inl (eq_of_subset_of_card_le (root_border_mono hs ht k) (by omega)).symm
  have hd : Disjoint (star g r ∩ border g T) (star g r ∩ border g S) := by
    refine disjoint_left.mpr fun e he hf => ?_
    have hv : e ∈ border g {r} := by simpa [border,star] using (mem_inter.mp he).1
    have htip (A : Finset V) (hr : r ∉ A) (hc : e ∈ border g A) : tip g r e ∈ A := by
      rcases (tip_edge hv).2 with h'|h' <;> simpa [mem_border,h',hr] using hc
    have hstrict := border_posi hv hs ht (htip S hs (mem_inter.mp hf).2)
      (htip T ht (mem_inter.mp he).2)
    have hst := cut_lower hg (sdiff_nonempty.mpr k) (fun hx => hs (mem_sdiff.mp hx).1)
    have hts := cut_lower hg (sdiff_nonempty.mpr h) (fun hx => ht (mem_sdiff.mp hx).1)
    omega
  right
  apply eq_of_subset_of_card_le (subset_sdiff.mpr ⟨inter_subset_left,hd⟩)
  rw [card_sdiff inter_subset_left,hg.degree,ha,hb]

private theorem choose_pair (hg : Quartic g) (r : V) :
    ∃ A ⊆ star g r, A.card = 2 ∧ ∀ S : Finset V, r ∉ S →
      (border g S).card = 4 → (star g r ∩ border g S).card = 2 →
      star g r ∩ border g S = A ∨ star g r ∩ border g S = star g r \ A := by
  by_cases h : ∃ S : Finset V, r ∉ S ∧ (border g S).card = 4 ∧
      (star g r ∩ border g S).card = 2
  · obtain ⟨S,hs,hS,ha⟩ := h
    exact ⟨_,inter_subset_left,ha,fun _ ht hT hb => tight_pairs hg hs ht hS hT ha hb⟩
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq (show 2 ≤ (star g r).card by rw [hg.degree]; decide)
  exact ⟨A,hs,ha,fun S hr hS hb => (h ⟨S,hr,hS,hb⟩).elim⟩

variable [Fintype V]

/-- Each edge occurs in one pair at each end. A perfect matching chooses its tail. -/
private theorem assign_ends (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ t h : V × Bool ≃ E,
      (∀ e, g e = ((t.symm e).1,(h.symm e).1) ∨ g e = ((h.symm e).1,(t.symm e).1)) ∧
      ∀ r (S : Finset V), r ∉ S → (border g S).card = 4 →
        (star g r ∩ border g S).card = 2 → ∃ b, t (r,b) ∈ star g r ∩ border g S := by
  choose A ha hc hp using choose_pair hg
  let P (i : V × Bool) := if i.2 then A i.1 else star g i.1 \ A i.1
  have hrow : ∀ i, (P i).card = 2 := by
    rintro ⟨v,b⟩
    cases b <;> simp [P,card_sdiff (ha v),hg.degree,hc]
  have hcol (e : E) : (univ.filter fun i => e ∈ P i).card = 2 := by
    rw [card_filter,Fintype.sum_prod_type]
    have he (v : V) : (∑ b, if e ∈ P (v,b) then 1 else 0 : ℕ) =
        if e ∈ star g v then 1 else 0 := by
      rw [Fintype.sum_bool]
      by_cases hv : e ∈ A v
      · simp [P,hv,ha v hv]
      · simp [P,hv]
    simp_rw [he]
    rw [← sum_filter]
    have heq : (univ.filter fun v => e ∈ star g v) = {(g e).1,(g e).2} := by
      ext v
      simp [CycleMidpoint.star_iff hl,eq_comm]
    simp [heq,card_pair (hl e)]
  obtain ⟨t,h,ht,hh,hd⟩ := two_regular_choices P hrow hcol
  have hsub (i : V × Bool) : P i ⊆ star g i.1 := by
    unfold P
    split
    · exact ha _
    · exact sdiff_subset
  refine ⟨t,h,fun e => ?_,fun r S hr hS htwo => ?_⟩
  · have het : e ∈ P (t.symm e) := by simpa using ht (t.symm e)
    have heh : e ∈ P (h.symm e) := by simpa using hh (h.symm e)
    have hne : (t.symm e).1 ≠ (h.symm e).1 := by
      intro he
      have bit (i : V × Bool) (hi : e ∈ P i) : i.2 = decide (e ∈ A i.1) := by
        unfold P at hi
        split at hi
        next hb => simp [hi,hb]
        next hb => simp [(mem_sdiff.mp hi).2,hb]
      have he' : t.symm e = h.symm e := Prod.ext he (by rw [bit _ het,bit _ heh,he])
      apply hd (t.symm e)
      rw [t.apply_symm_apply,he',h.apply_symm_apply]
    rcases (CycleMidpoint.star_iff hl).mp (hsub _ het) with ht'|ht' <;>
      rcases (CycleMidpoint.star_iff hl).mp (hsub _ heh) with hh'|hh'
    · exact (hne (ht'.symm.trans hh')).elim
    · exact .inl (Prod.ext ht' hh')
    · exact .inr (Prod.ext hh' ht')
    · exact (hne (ht'.symm.trans hh')).elim
  · rcases hp r S hr hS htwo with hA|hA
    · rw [hA]
      exact ⟨true,ht (r,true)⟩
    · rw [hA]
      exact ⟨false,ht (r,false)⟩

omit [DecidableEq E] in
private theorem head_count (h : V × Bool ≃ E) (r : V) :
    (univ.filter fun e => (h.symm e).1 = r).card = 2 := by
  rw [card_filter, h.symm.sum_comp (fun i => if i.1 = r then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [sum_add_distrib]
  simp

omit [DecidableEq E] in
private theorem cut_balance (t h : V × Bool ≃ E)
    (he : ∀ e, g e = ((t.symm e).1,(h.symm e).1) ∨ g e = ((h.symm e).1,(t.symm e).1))
    (S : Finset V) :
    (border g S).card = 2 * (univ.filter fun e => (t.symm e).1 ∈ S ∧ (h.symm e).1 ∉ S).card := by
  let f (i : V × Bool) : ℕ := if i.1 ∈ S then 1 else 0
  apply Nat.add_right_cancel (m := ∑ i, f i)
  conv => lhs; rw [← t.symm.sum_comp f]
  conv => rhs; rw [← h.symm.sum_comp f]
  rw [border,card_filter,card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rcases he e with h'|h' <;> by_cases a : (t.symm e).1 ∈ S <;>
    by_cases b : (h.symm e).1 ∈ S <;> simp [h',f,a,b]

/-- If all exits end at the deleted vertex, the two incoming edges use one pair there. -/
private theorem survives (hg : Quartic g) (t h : V × Bool ≃ E)
    (he : ∀ e, g e = ((t.symm e).1,(h.symm e).1) ∨ g e = ((h.symm e).1,(t.symm e).1))
    (hp : ∀ r (S : Finset V), r ∉ S → (border g S).card = 4 →
      (star g r ∩ border g S).card = 2 → ∃ b, t (r,b) ∈ star g r ∩ border g S)
    (hs : S.Nonempty) (ht : S ⊂ univ.erase r) :
    ∃ e, (t.symm e).1 ∈ S ∧ (h.symm e).1 ∉ S ∧ (h.symm e).1 ≠ r := by
  have hr : r ∉ S := fun h' => (mem_erase.mp (ht.1 h')).1 rfl
  obtain ⟨v,hv,hvs⟩ := (ssubset_iff_of_subset ht.1).mp ht
  have hv' : v ∉ insert r S := by simp [(mem_erase.mp hv).1,hvs]
  let X := univ.filter fun e => (t.symm e).1 ∈ S ∧ (h.symm e).1 ∉ S
  apply Classical.byContradiction
  intro hnone
  have hx (e : E) (hx : e ∈ X) : (h.symm e).1 = r :=
    of_not_not fun hne => hnone ⟨e,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2,hne⟩
  have hle : X.card ≤ 2 := by
    rw [← head_count h r]
    exact card_le_card fun e hx' => mem_filter.mpr ⟨mem_univ _,hx e hx'⟩
  have hb : (border g S).card = 2 * X.card := cut_balance t h he S
  have hmin := cut_lower hg hs hr
  have h4 : (border g S).card = 4 := by omega
  have hsub : X ⊆ star g r ∩ border g S := by
    intro e heX
    have hi := (mem_filter.mp heX).2.1
    have hn : (t.symm e).1 ≠ r := ne_of_mem_of_not_mem hi hr
    rcases he e with h'|h' <;> simp [star,mem_border,h',hx e heX,hi,hr,hn]
  have heq : X = star g r ∩ border g S := by
    apply eq_of_subset_of_card_le hsub
    have hmin' := cut_lower hg (insert_nonempty r S) hv'
    have hmove := moved_border (g := g) S hr
    have hdeg := hg.degree r
    omega
  obtain ⟨b,hb'⟩ := hp r S hr h4 (by rw [← heq]; omega)
  have hx' : t (r,b) ∈ X := heq.symm ▸ hb'
  exact hr (by simpa using (mem_filter.mp hx').2.1)

/-- Two different successors at each vertex give a direction to each edge copy.
After each vertex deletion, each nonempty proper set has an exit. -/
theorem Quartic.successors (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : 3 ≤ Fintype.card V) :
    ∃ f k : V → V,
      (∀ v, v ≠ f v ∧ v ≠ k v ∧ f v ≠ k v) ∧
      (∀ v, (univ.filter fun i => f i = v).card + (univ.filter fun i => k i = v).card = 2) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (k i ∉ S ∧ k i ≠ r)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∑ v, (c v (f v) + c v (k v))) = ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨t,h,he,hp⟩ := assign_ends hg hl
  let p := t.trans h.symm
  let f (v : V) := (p (v,true)).1
  let k (v : V) := (p (v,false)).1
  have exit (r : V) (S : Finset V) (hs : S.Nonempty) (ht : S ⊂ univ.erase r) :
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (k i ∉ S ∧ k i ≠ r) := by
    obtain ⟨e,hi,ho,hr⟩ := survives hg t h he hp hs ht
    obtain ⟨⟨i,b⟩,rfl⟩ := t.surjective e
    rw [t.symm_apply_apply] at hi
    refine ⟨i,hi,?_⟩
    cases b
    · exact .inr ⟨ho,hr⟩
    · exact .inl ⟨ho,hr⟩
  refine ⟨f,k,?_,?_,exit,?_⟩
  · intro v
    have hne (b : Bool) : v ≠ (p (v,b)).1 := by
      have hu := hl (t (v,b))
      rcases he (t (v,b)) with ht|ht
      · simpa [ht,p] using hu
      · simpa [ht,p] using hu.symm
    refine ⟨hne true,hne false,?_⟩
    intro hfk
    have hsub : ({v} : Finset V) ⊂ univ.erase (f v) := by
      refine ⟨singleton_subset_iff.mpr (mem_erase.mpr ⟨hne true,mem_univ v⟩),fun h => ?_⟩
      have hle := card_le_card h
      rw [card_erase_of_mem (mem_univ _),card_univ,card_singleton] at hle
      omega
    obtain ⟨i,hi,hout⟩ := exit _ _ (singleton_nonempty v) hsub
    obtain rfl := mem_singleton.mp hi
    exact hout.elim (fun h' => h'.2 rfl) (fun h' => h'.2 hfk.symm)
  · intro v
    have hcount := head_count p.symm v
    rw [Equiv.symm_symm,card_filter,Fintype.sum_prod_type] at hcount
    simp_rw [Fintype.sum_bool] at hcount
    rw [card_filter,card_filter,← sum_add_distrib]
    exact hcount
  · intro c hc
    have cost (i : V × Bool) : c i.1 (p i).1 = c (g (t i)).1 (g (t i)).2 := by
      rcases he (t i) with ht|ht
      · simp [ht,p]
      · simpa [ht,p] using hc i.1 (p i).1
    rw [← t.sum_comp (fun e => c (g e).1 (g e).2)]
    simp_rw [← cost,Fintype.sum_prod_type,Fintype.sum_bool]
    rfl

#print axioms Quartic.successors

end RailBridge.Paired
