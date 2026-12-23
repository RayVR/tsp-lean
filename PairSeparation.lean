import MarkedAtoms
import JoinBits

/-!
# A simultaneous choice at each vertex of a quartic graph

Split each vertex into two pairs of incident edges. Join the two halves by one edge.
Its use records the difference of the two bits of the selected pair.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

/-- Join the two halves and keep the index of each old edge. -/
def halves (g : E → V × V) (M : V → Finset E) :
    E ⊕ V → (V × Bool) × (V × Bool)
  | .inl e => (((g e).1,decide (e ∈ M (g e).1)), ((g e).2,decide (e ∈ M (g e).2)))
  | .inr v => ((v,false),(v,true))

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem halves_loopless (hl : ∀ e, (g e).1 ≠ (g e).2)
    (M : V → Finset E) : ∀ e, (halves g M e).1 ≠ (halves g M e).2 := by
  rintro (e | v) h
  · exact hl e (congrArg Prod.fst h)
  · simp [halves] at h

omit [Fintype V] in
private theorem other_half (hg : Quartic g) (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (u : V) (b : Bool) :
    ((star g u).filter fun e => decide (e ∈ M u) ≠ b).card = 2 := by
  cases b
  · simpa only [ne_eq,decide_eq_false_iff_not,not_not,filter_mem_eq_inter,
      inter_eq_right.mpr (hm u).1] using (hm u).2
  · simp only [ne_eq,decide_eq_true_eq,← sdiff_eq_filter,card_sdiff (hm u).1,
      hg.degree,(hm u).2]


omit [Fintype V] in
private theorem incidence_tally {Y : V → Finset E}
    (hy : ∀ v, Y v ⊆ star g v) (v : V) :
    (∑ e, ((if (g e).1 = v ∧ e ∈ Y v then 1 else 0) +
      (if (g e).2 = v ∧ e ∈ Y v then 1 else 0))) = (Y v).card := by
  have h : (∑ e : E, if e ∈ Y v then 1 else 0) = (Y v).card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]
  refine Eq.trans (sum_congr rfl fun e _ => ?_) h
  by_cases he : e ∈ Y v
  · have hv := (mem_filter.mp (hy v he)).2
    by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;> simp_all
  simp [he]


private theorem tally (Y : V → Finset E) (hy : ∀ v, Y v ⊆ star g v) :
    (∑ e, ((if e ∈ Y (g e).1 then 1 else 0) +
      (if e ∈ Y (g e).2 then 1 else 0))) = ∑ v, (Y v).card := by
  simp_rw [← incidence_tally hy]
  rw [sum_comm (s := univ) (t := univ) (f := fun v e =>
    ((if (g e).1 = v ∧ e ∈ Y v then (1:ℕ) else 0) +
      (if (g e).2 = v ∧ e ∈ Y v then 1 else 0)))]
  refine sum_congr rfl fun e _ => ?_
  simp [sum_add_distrib,ite_and]

/-- Each connector in the cut accounts for at most two changes in the old cut. -/
theorem halves_compare (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (f : V × Bool → Bool) (b : V → Bool) :
    boundary g (fun v => f (v,b v)) ≤ boundary (halves g M) f +
      (univ.filter fun v => f (v,false) ≠ f (v,true)).card := by
  let Y (v : V) := (star g v).filter fun e => f (v,decide (e ∈ M v)) ≠ f (v,b v)
  have hy (v) : Y v ⊆ star g v := filter_subset _ _
  have hyc (v) : (Y v).card = 2 * jump (f (v,false)) (f (v,true)) := by
    by_cases h : f (v,false) = f (v,true)
    · have hh : ∀ i : Bool, f (v,i) = f (v,true) := by rintro (_|_) <;> simp [h]
      simp [Y,hh,jump]
    have hi : Function.Injective (fun i => f (v,i)) := by
      rintro (_|_) (_|_) <;> simp [h,Ne.symm h]
    rw [show Y v = (star g v).filter fun e => decide (e ∈ M v) ≠ b v from
      filter_congr fun e _ => not_congr hi.eq_iff,other_half hg hm,jump,if_neg h]
  have hp (e) :
      jump (f ((g e).1,b (g e).1)) (f ((g e).2,b (g e).2)) ≤
        jump (f (halves g M (.inl e)).1) (f (halves g M (.inl e)).2) +
        ((if e ∈ Y (g e).1 then 1 else 0) + (if e ∈ Y (g e).2 then 1 else 0)) := by
    simp only [Y,mem_filter,star,mem_univ,true_and,hl,Ne.symm (hl e)]
    simp [halves,hl e,Ne.symm (hl e)]
    exact (by decide : ∀ i j k l : Bool, jump i j ≤ jump k l +
      ((if k = i then 0 else 1) + (if l = j then 0 else 1))) _ _ _ _
  have h := sum_le_sum (s := univ) fun e _ => hp e
  rw [sum_add_distrib,tally Y hy] at h
  simp_rw [hyc,← mul_sum] at h
  rw [boundary,boundary,Fintype.sum_sum_type,card_filter]
  simpa only [halves,jump,ite_not,one_mul,two_mul,add_assoc] using h


omit [DecidableEq E] in
private theorem six_of_pairs (h6 : SixCuts g)
    (f : V → Bool) (u v a b : V) (hu : f u ≠ f a) (hv : f v ≠ f b)
    (hd : Disjoint ({u,v} : Finset V) {a,b})
    (h : u ≠ v) (h' : a ≠ b) : 6 ≤ boundary g f := by
  let S := univ.filter fun i => f i = true
  have hcard (c : Bool) : 2 ≤ (univ.filter fun i => f i = c).card := by
    have hc (x y : V) (hxy : f x ≠ f y) : ∃ z, (z = x ∨ z = y) ∧ f z = c := by
      by_cases hx : f x = c
      · exact ⟨x,Or.inl rfl,hx⟩
      exact ⟨y,Or.inr rfl,(by decide : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k) _ _ _ hxy hx⟩
    obtain ⟨p,hp,hc₁⟩ := hc u a hu
    obtain ⟨q,hq,hc₂⟩ := hc v b hv
    have hn : p ≠ q := by
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact h
      · intro he; exact disjoint_left.mp hd (by simp : p ∈ ({p,v} : Finset V)) (by simp [he])
      · intro he; exact disjoint_left.mp hd (by simp : q ∈ ({u,q} : Finset V)) (by simp [he])
      · exact h'
    rw [← card_pair hn]
    apply card_le_card
    simp [insert_subset_iff,hc₁,hc₂]
  have hT : Sᶜ = univ.filter fun i => f i = false := by ext; simp [S]
  have hS := h6 S (hcard true) (hT ▸ (hcard false))
  simpa [S] using hS

/-- Every cut of the split graph has at least three edges.
For two split vertices, each has a choice of side in the original graph. -/
theorem halves_three (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (f : V × Bool → Bool) (hf : PathSubtour.Nonconstant f) :
    3 ≤ boundary (halves g M) f := by
  let D := univ.filter fun v => f (v,false) ≠ f (v,true)
  have hD : D.card ≤ boundary (halves g M) f := by
    rw [boundary,Fintype.sum_sum_type]
    apply le_add_left
    simp only [D,card_filter,halves,jump,ite_not]
    exact le_rfl
  by_contra! hb
  have hsmall (b : V → Bool) : boundary g (fun v => f (v,b v)) ≤ 2 + D.card :=
    (halves_compare hg hl hm f b).trans (Nat.add_le_add_right (by omega) _)
  by_cases h1 : D.card ≤ 1
  · have h (b : V → Bool) (x y : V) : f (x,b x) = f (y,b y) := by
      by_contra hh
      have ht := hg.cuts (fun v => f (v,b v)) ⟨x,y,hh⟩
      have := hsmall b
      omega
    obtain ⟨⟨u,i⟩,⟨v,j⟩,huv⟩ := hf
    by_cases hne : v = u
    · subst v
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (({u} : Finset V)ᶜ).card by
        rw [card_compl,card_singleton]; omega)
      have hn : a ≠ u := by simpa using ha
      have h' (b : Bool) : f (u,b) = f (a,false) := by
        simpa [hn] using h (fun v => if v = u then b else false) u a
      exact huv ((h' i).trans (h' j).symm)
    exact huv (by simpa [hne] using h (fun x => if x = u then i else j) u v)
  obtain ⟨u,v,hne,hd⟩ := card_eq_two.mp (show D.card = 2 by omega)
  have hd' : 1 < (({u,v} : Finset V)ᶜ).card := by rw [card_compl,card_pair hne]; omega
  obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp hd'
  have had : a ∉ ({u,v} : Finset V) := mem_compl.mp ha
  have hbd : b ∉ ({u,v} : Finset V) := mem_compl.mp hb'
  have choose (x) (hx : x ∈ D) (y : V) : ∃ i, f (x,i) ≠ f (y,false) := by
    by_cases h : f (x,false) = f (y,false)
    · exact ⟨true,fun h' => (mem_filter.mp hx).2 (h.trans h'.symm)⟩
    exact ⟨false,h⟩
  obtain ⟨i,hi⟩ := choose u (by simp [hd]) a
  obtain ⟨j,hj⟩ := choose v (by simp [hd]) b
  let z (x : V) := if x = u then i else if x = v then j else false
  have hdis : Disjoint ({u,v} : Finset V) {a,b} := by
    rw [disjoint_comm,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨had,hbd⟩
  simp only [mem_insert,mem_singleton,not_or] at had hbd
  have hbig := six_of_pairs h6 (fun x => f (x,z x)) u v a b
    (by simpa [z,had] using hi) (by simpa [z,hbd,hne.symm] using hj) hdis hne hab
  have := hsmall z
  omega

#print axioms halves_three

end
end RailBridge.Paired
