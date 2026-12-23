import Prescribed.Ends
import SearchLaw.Deletion

/-!
# Cuts after removal of the root edges

Split only vertices that have no edge to the root.
Give the root each label in turn to bound the cuts on the interior.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}

/-- Delete the four root edges and split the vertices of A only.
The unused vertex halves have no edges. -/
def innerHalves (g : E → V × V) (r : V) (A : Finset V) (M : V → Finset E)
    (e : ↥((univ \ star g r).disjSum A)) : (V × Bool) × (V × Bool) :=
  halves g (fun v => if v ∈ A then M v else ∅) e.val

private def extendLabel (A : Finset V) (r : V) (f : V × Bool → Bool) (i : Bool)
    (p : V × Bool) : Bool :=
  if p.1 = r then i else f (p.1, if p.1 ∈ A then p.2 else false)

omit [Fintype V] in
theorem inner_count (g : E → V × V) (r : V) (A : Finset V) (M : V → Finset E)
    (f : V × Bool → Bool) :
    let h := halves g (fun v => if v ∈ A then M v else ∅)
    boundary (innerHalves g r A M) f =
      (∑ e ∈ univ \ star g r, jump (f (h (.inl e)).1) (f (h (.inl e)).2)) +
      (A.filter fun v => f (v,false) ≠ f (v,true)).card := by
  intro h
  change (∑ e : ↥((univ \ star g r).disjSum A), jump (f (h e.val).1) (f (h e.val).2)) = _
  rw [sum_coe_sort _ (fun e => jump (f (h e).1) (f (h e).2)),sum_disj_sum]
  simp only [h,halves,card_filter,jump,ite_not]

omit [Fintype V] in
private theorem on_inner (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset V) (M : V → Finset E)
    (f : V × Bool → Bool) (i : Bool) (e : E) (he : e ∈ univ \ star g r) :
    let h := halves g (fun v => if v ∈ A then M v else ∅)
    let z := extendLabel A r f i
    jump (z (halves g M (.inl e)).1) (z (halves g M (.inl e)).2) =
      jump (f (h (.inl e)).1) (f (h (.inl e)).2) := by
  obtain ⟨hu,hv⟩ := not_or.mp (mt (CycleMidpoint.star_iff hl).mpr (mem_sdiff.mp he).2)
  by_cases a : (g e).1 ∈ A <;> by_cases b : (g e).2 ∈ A <;>
    simp [halves,extendLabel,hu,hv,a,b]

private theorem split_labels (ha : r ∉ A) (f : V × Bool → Bool) (i : Bool) :
    let z := extendLabel A r f i
    (univ.filter fun v => z (v,false) ≠ z (v,true)) =
      A.filter fun v => f (v,false) ≠ f (v,true) := by
  intro z
  ext v
  by_cases h : v = r
  · simp [h,z,extendLabel,ha]
  by_cases hv : v ∈ A <;> simp [z,extendLabel,h,hv]

private def contactCount (g : E → V × V) (M : V → Finset E) (r : V)
    (A : Finset V) (f : V × Bool → Bool) (i : Bool) :=
  let z := extendLabel A r f i
  ∑ e ∈ star g r, jump (z (halves g M (.inl e)).1) (z (halves g M (.inl e)).2)

private theorem extension_count (hl : ∀ e, (g e).1 ≠ (g e).2) (ha : r ∉ A) (M : V → Finset E)
    (f : V × Bool → Bool) (i : Bool) :
    boundary (halves g M) (extendLabel A r f i) =
    boundary (innerHalves g r A M) f + contactCount g M r A f i := by
  rw [inner_count,boundary,Fintype.sum_sum_type,← sum_sdiff (subset_univ (star g r))]
  rw [← split_labels ha f i,sum_congr rfl (on_inner hl A M f i)]
  unfold contactCount
  simp only [halves,jump,ite_not,card_filter]
  ac_rfl

omit [Fintype V] in
private theorem both_contacts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (M : V → Finset E) (r : V) (A : Finset V) (f : V × Bool → Bool) :
    contactCount g M r A f false + contactCount g M r A f true = 4 := by
  have h : ∀ i : Bool, jump false i + jump true i = 1 := by decide
  have h' : ∀ i : Bool, jump i false + jump i true = 1 := by decide
  unfold contactCount
  rw [← sum_add_distrib,← hg.degree r,card_eq_sum_ones]
  apply sum_congr rfl
  intro e he
  rcases (CycleMidpoint.star_iff hl).mp he with hr|hr
  · simp [halves,extendLabel,hr,show (g e).2 ≠ r by rw [← hr]; exact (hl e).symm,h]
  simp [halves,extendLabel,hr,show (g e).1 ≠ r by rw [← hr]; exact hl e,h']

omit [Fintype V] in
private theorem unsplit_on_star (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : ∀ v ∈ A, ¬ Touch g r v) {e : E} (he : e ∈ star g r)
    (f : V × Bool → Bool) (i : Bool) :
    let z := extendLabel A r f i
    z ((g e).1,false) = z ((g e).1,true) ∧ z ((g e).2,false) = z ((g e).2,true) := by
  intro z
  have h v (hv : e ∈ star g v) : z (v,false) = z (v,true) := by
    by_cases heq : r = v
    · simp [z,extendLabel,heq]
    have hn : v ∉ A := fun h => ha v h ⟨heq,e,mem_inter.mpr ⟨he,hv⟩⟩
    simp [z,extendLabel,hn]
  exact ⟨h _ ((CycleMidpoint.star_iff hl).mpr (Or.inl rfl)),
    h _ ((CycleMidpoint.star_iff hl).mpr (Or.inr rfl))⟩

private theorem extending_four (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (f : V × Bool → Bool) (i : Bool)
    (hs : boundary (innerHalves g r A M) f ≤ 2)
    (hne : PathSubtour.Nonconstant (extendLabel A r f i)) :
    4 ≤ boundary (innerHalves g r A M) f + contactCount g M r A f i := by
  have hk := halves_three hg hl h6 hn hm _ hne
  have he := extension_count hl ha M f i
  rw [he] at hk
  by_contra! hlt
  have hs : 0 < contactCount g M r A f i := by omega
  obtain ⟨e,he',hne'⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have hv := unsplit_on_star hl ht he' f i
  have heq : boundary (halves g M) (extendLabel A r f i) = 3 := by omega
  have ht' : extendLabel A r f i (halves g M (.inl e)).1 ≠
      extendLabel A r f i (halves g M (.inl e)).2 := by
    intro eq
    exact hne' (by rw [eq]; simp [jump])
  exact (halves_tight_edge hg hl h6 hn hm e _ ht' heq).elim
    (fun h => h hv.1) (fun h => h hv.2)

private theorem two_contacts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (ht : ∀ v ∈ A, ¬ Touch g r v) (f : V × Bool → Bool) (i : Bool)
    (hc : contactCount g M r A f i = 2) :
    ∃ u v, Touch g r u ∧ Touch g r v ∧ f (u,false) ≠ i ∧ f (v,false) ≠ i ∧ u ≠ v := by
  let z := extendLabel A r f i
  let K := (star g r).filter fun e => z (halves g M (.inl e)).1 ≠ z (halves g M (.inl e)).2
  have hs : K.card = 2 := by
    simpa only [contactCount,K,z,card_filter,jump,ite_not] using hc
  have he (e) (he : e ∈ K) : ∃ u, Touch g r u ∧ f (u,false) ≠ i ∧ e ∈ star g r ∩ star g u := by
    obtain ⟨h,h'⟩ := mem_filter.mp he
    rcases (CycleMidpoint.star_iff hl).mp h with heq|heq
    · have hv : r ≠ (g e).2 := heq ▸ hl e
      have hi := mem_inter.mpr ⟨h,(CycleMidpoint.star_iff hl).mpr (Or.inr rfl)⟩
      have hh : Touch g r (g e).2 := ⟨hv,e,hi⟩
      refine ⟨_,hh,?_,hi⟩
      have hne : (g e).2 ∉ A := fun ha => ht _ ha hh
      simpa [z,extendLabel,halves,heq,hv.symm,hne] using Ne.symm h'
    have hv : r ≠ (g e).1 := heq ▸ (hl e).symm
    have hi := mem_inter.mpr ⟨h,(CycleMidpoint.star_iff hl).mpr (Or.inl rfl)⟩
    have hh : Touch g r (g e).1 := ⟨hv,e,hi⟩
    refine ⟨_,hh,?_,hi⟩
    have hne : (g e).1 ∉ A := fun ha => ht _ ha hh
    simpa [z,extendLabel,halves,heq,hv.symm,hne] using h'
  obtain ⟨e,j,hne,heq⟩ := card_eq_two.mp hs
  obtain ⟨u,hu,hui,he'⟩ := he e (by rw [heq]; simp)
  obtain ⟨v,hv,hvi,hj⟩ := he j (by rw [heq]; simp)
  exact ⟨u,v,hu,hv,hui,hvi,fun huv => hne (card_le_one.mp
    (SixCuts.simple hg h6 hn r u hu.1) e he' j (huv.symm ▸ hj))⟩

private theorem extension_six (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (ht : ∀ v ∈ A, ¬ Touch g r v) (f : V × Bool → Bool)
    (hc : ∀ i, contactCount g M r A f i = 2) :
    6 ≤ boundary g (fun v => extendLabel A r f false (v,false)) := by
  obtain ⟨u,v,hu,hv,hu',hv',hne⟩ := two_contacts hg hl h6 hn ht f false (hc false)
  obtain ⟨a,b,ha,hb,ha',hb',hne'⟩ := two_contacts hg hl h6 hn ht f true (hc true)
  have h₁ : f (u,false) = true := by cases h : f (u,false) <;> simp_all only [ne_eq,not_true_eq_false]
  have h₂ : f (v,false) = true := by cases h : f (v,false) <;> simp_all only [ne_eq,not_true_eq_false]
  have h₃ : f (a,false) = false := by cases h : f (a,false) <;> simp_all only [ne_eq,not_true_eq_false]
  have h₄ : f (b,false) = false := by cases h : f (b,false) <;> simp_all only [ne_eq,not_true_eq_false]
  exact six_of_pairs h6 _ u v a b (by simp [extendLabel,hu.1.symm,ha.1.symm,h₁,h₃])
    (by simp [extendLabel,hv.1.symm,hb.1.symm,h₂,h₄])
    (by
      rw [disjoint_left]
      intro w hw hw'
      have hw₁ : f (w,false) = true := by
        rcases mem_insert.mp hw with h|h
        · rwa [h]
        rwa [mem_singleton.mp h]
      rcases mem_insert.mp hw' with h|h
      · simp [h,h₃] at hw₁
      simp [mem_singleton.mp h,h₄] at hw₁) hne hne'

/-- A cut of size at most two has only connectors.
It has size zero or two. -/
theorem small_inner_cut (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (f : V × Bool → Bool) (hs : boundary (innerHalves g r A M) f ≤ 2) :
    let k := (A.filter fun v => f (v,false) ≠ f (v,true)).card
    boundary (innerHalves g r A M) f = k ∧ (k = 0 ∨ k = 2) := by
  intro k
  have hk : k ≤ boundary (innerHalves g r A M) f := by rw [inner_count]; exact Nat.le_add_left _ _
  by_cases hz : boundary (innerHalves g r A M) f = 0
  · omega
  have hne (i : Bool) : PathSubtour.Nonconstant (extendLabel A r f i) := by
    have he := extension_count hl ha M f i
    have hp : 0 < boundary (halves g M) (extendLabel A r f i) := by omega
    obtain ⟨e,_,h⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨_,_,show extendLabel A r f i (halves g M e).1 ≠ extendLabel A r f i (halves g M e).2
      from fun eq => h (by rw [eq]; simp [jump])⟩
  have hf := extending_four hg hl h6 hn hm ha ht f false hs (hne false)
  have hT := extending_four hg hl h6 hn hm ha ht f true hs (hne true)
  have hb := both_contacts hg hl M r A f
  have hc : ∀ i, contactCount g M r A f i = 2 := by rintro (_|_) <;> omega
  have hx := halves_compare hg hl hm (extendLabel A r f false) (fun _ => false)
  rw [extension_count hl ha,split_labels ha,hc] at hx
  have hh := extension_six hg hl h6 hn ht f hc
  unfold k at *
  omega

#print axioms small_inner_cut

theorem inner_edges_equal (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (f : V × Bool → Bool) (hs : boundary (innerHalves g r A M) f ≤ 2)
    (e : E) (he : e ∈ univ \ star g r) :
    let h := halves g (fun v => if v ∈ A then M v else ∅)
    f (h (.inl e)).1 = f (h (.inl e)).2 := by
  intro h
  have h' := (small_inner_cut hg hl h6 hn hm ha ht f hs).1
  rw [inner_count] at h'
  have hh := single_le_sum
    (f := fun i => jump (f (h (.inl i)).1) (f (h (.inl i)).2)) (fun _ _ => Nat.zero_le _) he
  by_contra heq
  change jump (f (h (.inl e)).1) (f (h (.inl e)).2) ≤ _ at hh
  rw [jump,if_neg heq] at hh
  exact Nat.not_lt_zero _ ((Nat.lt_of_succ_le hh).trans_eq (Nat.add_right_cancel
    (h'.trans (zero_add _).symm)))

/-- Each cut with two different contact labels and at most two edges gives a separator. -/
theorem separator_of_labels (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (f : V × Bool → Bool) (hs : boundary (innerHalves g r A M) f ≤ 2)
    (hx : Touch g r x) (hy : Touch g r y) (hd : f (x,false) ≠ f (y,false)) :
    ∃ Q K P, GateCut g r Q K P ∧ y ∈ Q ∧ x ∈ P ∧ K ⊆ A ∧
      ∀ v ∈ K, ∀ u ∈ Q, ∀ w ∈ P, (M v ∩ star g u).Nonempty →
        ¬ (M v ∩ star g w).Nonempty := by
  let K := A.filter fun v => f (v,false) ≠ f (v,true)
  have hne (i) : PathSubtour.Nonconstant (extendLabel A r f i) :=
    ⟨(x,false),(y,false),by simpa [extendLabel,hx.1.symm,hy.1.symm] using hd⟩
  have hk : K.card = 2 := by
    have h := extending_four hg hl h6 hn hm ha ht f false hs (hne false)
    have h' := extending_four hg hl h6 hn hm ha ht f true hs (hne true)
    have := both_contacts hg hl M r A f
    have hK : boundary (innerHalves g r A M) f = K.card :=
      (small_inner_cut hg hl h6 hn hm ha ht f hs).1
    omega
  let Q := univ.filter fun v => v ≠ r ∧ v ∉ K ∧ f (v,false) = f (y,false)
  let P := univ.filter fun v => v ≠ r ∧ v ∉ K ∧ f (v,false) ≠ f (y,false)
  have hu : y ∈ Q := by simp [Q,K,hy.1.symm,show y ∉ A from fun h => ht y h hy]
  have hv : x ∈ P := by simp [P,K,hx.1.symm,show x ∉ A from fun h => ht x h hx,hd]
  let t (v : V) (e : E) := f (v,decide (e ∈ if v ∈ A then M v else ∅))
  have hlabel (a : V) (h : a ∉ K) (e : E) : t a e = f (a,false) := by
    by_cases h' : a ∈ A
    · have eq : f (a,false) = f (a,true) := by simpa [K,h'] using h
      simp only [t,if_pos h']
      cases decide (e ∈ M a) <;> simp [eq]
    simp [t,h']
  have heq (v u : V) (hvr : v ≠ r) (hur : u ≠ r) (hvu : v ≠ u)
      (e : E) (he : e ∈ star g v ∩ star g u) : t v e = t u e := by
    rcases star_inter_ends hvu he with ⟨h,h'⟩|⟨h,h'⟩ <;>
      have hei : e ∈ univ \ star g r := by simp [star,h,h',hvr,hur]
    · simpa only [t,halves,h,h'] using inner_edges_equal hg hl h6 hn hm ha ht f hs e hei
    simpa only [t,halves,h,h'] using (inner_edges_equal hg hl h6 hn hm ha ht f hs e hei).symm
  refine ⟨Q,K,P,⟨hk,⟨y,hu⟩,⟨x,hv⟩,by simp [Q],by simp [K,ha],by simp [P],
    disjoint_left.mpr (fun _ h => (mem_filter.mp h).2.2.1),
    disjoint_left.mpr (fun _ h => (mem_filter.mp h).2.2.1),
    disjoint_left.mpr (fun _ h h' => (mem_filter.mp h').2.2.2 (mem_filter.mp h).2.2.2),
    ?_,?_⟩,hu,hv,filter_subset _ _,?_⟩
  · intro v
    simp [Q,P]
    tauto
  · intro v hv u hu htu
    obtain ⟨hvr,hvk,hvy⟩ := (mem_filter.mp hv).2
    obtain ⟨hur,huk,huy⟩ := (mem_filter.mp hu).2
    obtain ⟨e,he⟩ := htu.2
    have := heq v u hvr hur htu.1 e he
    rw [hlabel v hvk,hlabel u huk] at this
    exact huy (this.symm.trans hvy)
  intro v hv u hu w hw h₁ h₂
  have hva := (mem_filter.mp hv).1
  have same (a : V) (hr : a ≠ r) (hk : a ∉ K) (hn : (M v ∩ star g a).Nonempty) :
      f (v,true) = f (a,false) := by
    obtain ⟨e,he⟩ := hn
    obtain ⟨he₁,he₂⟩ := mem_inter.mp he
    have h := heq v a (ne_of_mem_of_not_mem hva ha) hr (ne_of_mem_of_not_mem hv hk)
      e (mem_inter.mpr ⟨(hm v).1 he₁,he₂⟩)
    rw [hlabel a hk] at h
    simpa only [t,if_pos hva,decide_eq_true he₁] using h
  obtain ⟨hur,huk,huy⟩ := (mem_filter.mp hu).2
  obtain ⟨hwr,hwk,hwy⟩ := (mem_filter.mp hw).2
  exact hwy ((same w hwr hwk h₂).symm.trans ((same u hur huk h₁).trans huy))

#print axioms separator_of_labels


/-- A small cut leaves an even number of the four contacts on either side. -/
theorem even_contact_labels (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (f : V × Bool → Bool) (hs : boundary (innerHalves g r A M) f ≤ 2) :
    (∑ v ∈ univ.filter (Touch g r), ((f (v,false)).toNat : ZMod 2)) = 0 := by
  have hsmall (i : Bool) : contactCount g M r A f i ≠ 0 → 2 ≤ contactCount g M r A f i := by
    intro hi
    have hn' : PathSubtour.Nonconstant (extendLabel A r f i) := by
      obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hi
      refine ⟨(halves g M (.inl e)).1,(halves g M (.inl e)).2,fun h => he ?_⟩
      rw [h]
      simp [jump]
    have := extending_four hg hl h6 hn hm ha ht f i hs hn'
    omega
  have heven : Even (contactCount g M r A f false) := by
    have := both_contacts hg hl M r A f
    have h₁ := hsmall false
    have h₂ := hsmall true
    rw [Nat.even_iff]
    omega
  rw [← contact_image hl r,sum_image (contact_inj hg hl h6 hn r)]
  refine Eq.trans ?_ (ZMod.eq_zero_iff_even.mpr heven)
  unfold contactCount
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro e he
  obtain ⟨hne,hi⟩ := other_inter hl he
  have hao : otherEnd g r e ∉ A := fun h => ht _ h ⟨hne,e,mem_inter.mpr ⟨he,hi⟩⟩
  rcases star_inter_ends hne (mem_inter.mpr ⟨he,hi⟩) with ⟨h,h'⟩|⟨h,h'⟩ <;>
    simp only [halves,extendLabel,h,h',hao,hne.symm,if_true,if_false,jump] <;>
    cases f (otherEnd g r e,false) <;> decide

#print axioms even_contact_labels

end
end RailBridge.Paired
