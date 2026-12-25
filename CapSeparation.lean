import CapDeletion
import OddChainCore
import OrbitChanges

/-!
# Cuts after a matching deletion

If all cut edges disappear, these edges use disjoint pairs of ports.
Each cycle has an even number of cut edges.
Thus a cycle of length L has at most 2 floor(L/4) such edges.
-/

namespace RailBridge.Subdivision.LineCore
open Finset RailBridge.Paired
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

omit [Fintype I] in
/-- A disconnected complement gives a cut with no consecutive changes. -/
theorem CapComplement.cut {F} (h : CapComplement R F)
    (hd : ¬ Connected (fun p => (p.1,(R p).1)) F) :
    ∃ f : I → Bool, PathSubtour.Nonconstant f ∧
      (∀ p ∈ F, f p.1 = f (R p).1) ∧
      ∀ p, f p.1 = f (R p).1 ∨ f (R.symm p).1 = f p.1 := by
  unfold Connected at hd
  push_neg at hd
  obtain ⟨f,hf,i,j,hij⟩ := hd
  refine ⟨f,⟨i,j,hij⟩,hf,fun p => ?_⟩
  by_cases hp : p ∈ F
  · exact Or.inl (hf p hp)
  have hm : R.symm p ∈ F := by
    by_contra hn
    have := h.1 p
    simp [portDegree,hp,hn] at this
  exact Or.inr (by simpa using hf _ hm)

omit [Fintype I] [DecidableEq I] in
private theorem same_neighbour (hR : ∀ p, p.1 ≠ (R p).1) {f : I → Bool}
    (h : ∀ p, f p.1 = f (R p).1 ∨ f (R.symm p).1 = f p.1) (i : I) :
    ∃ j, i ≠ j ∧ f i = f j := by
  rcases h (i,false) with hl|hr
  · exact ⟨_,hR (i,false),hl⟩
  · refine ⟨(R.symm (i,false)).1,?_,hr.symm⟩
    simpa using Ne.symm (hR (R.symm (i,false)))

theorem six_changes (hR : ∀ p, p.1 ≠ (R p).1)
    (h6 : SixCuts (fun p => (p.1,(R p).1))) {f : I → Bool}
    (hn : PathSubtour.Nonconstant f)
    (h : ∀ p, f p.1 = f (R p).1 ∨ f (R.symm p).1 = f p.1) :
    6 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card := by
  let S := univ.filter fun i => f i = true
  have hh (i) : decide (i ∈ S) = f i := by simp [S]
  have pair (b : Bool) : 2 ≤ (univ.filter fun i => f i = b).card := by
    obtain ⟨x,y,hxy⟩ := hn
    obtain ⟨i,hi⟩ : ∃ i, f i = b := by
      by_cases e : f x = b
      · exact ⟨x,e⟩
      exact ⟨y,by cases ex : f x <;> cases ey : f y <;> cases b <;> simp_all⟩
    obtain ⟨j,hne,hj⟩ := same_neighbour hR h i
    have hsub : {i,j} ⊆ univ.filter fun i => f i = b := by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [mem_singleton.mp hk]
      exact mem_filter.mpr ⟨mem_univ _,hj.symm.trans hi⟩
    have ht := card_le_card hsub
    rwa [card_pair hne] at ht
  have he : Sᶜ = univ.filter fun i => f i = false := by ext; simp [S]
  have hl := h6 S (pair true) (by rw [he]; exact pair false)
  simpa only [boundary,hh,card_filter,jump,ite_not] using hl

theorem change_capacity {V : Type} [Fintype V] [DecidableEq V]
    (site : I × Bool → V) (hs : ∀ i j, site i = site j ↔ R.SameCycle i j)
    {f : I → Bool} (h : ∀ p, f p.1 = f (R p).1 ∨ f (R.symm p).1 = f p.1) :
    (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card ≤
      2 * ∑ v, (univ.filter fun p => site p = v).card / 4 := by
  let K := univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1
  have he : (∑ v, (K.filter fun p => site p = v).card) = K.card := by
    simpa using sum_card_fiberwise_eq_card_filter K univ site
  change K.card ≤ _
  rw [← he,mul_sum]
  refine sum_le_sum fun v _ => ?_
  let A := K.filter fun p => site p = v
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have hv : site i = v := (mem_filter.mp hi).2
  have hore : A = (orbit R i).filter fun p => f (R p).1 ≠ f p.1 := by
    ext p
    simp [A,K,orbit,← hs,hv,eq_comm,and_comm]
  have hev : Even A.card := hore.symm ▸ even_changes R (fun p => f p.1) i
  have hd : Disjoint A (A.image R) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    rcases h (R q) with e|e
    · exact (mem_filter.mp (mem_filter.mp hp).1).2 e
    · exact (mem_filter.mp (mem_filter.mp hq).1).2 (by simpa using e)
  have hsub : A ∪ A.image R ⊆ univ.filter fun p => site p = v := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hp with ha|ha
    · exact (mem_filter.mp ha).2
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    rw [(hs _ _).mpr Equiv.Perm.SameCycle.rfl.apply_left]
    exact (mem_filter.mp hq).2
  have hl := card_le_card hsub
  rw [card_union_of_disjoint hd,card_image_of_injective _ R.injective] at hl
  obtain ⟨m,hm⟩ := hev
  omega

#print axioms change_capacity
end
end RailBridge.Subdivision.LineCore

/-!
# A cut obstruction for the split cover

Each odd cycle has a label with all four incident edges in the retained set.
No edge at such a label can connect two different components.
-/

namespace RailBridge.Subdivision.LineCore
open Finset RailBridge.Paired
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

omit [Fintype I] in
theorem CapComplement.full_port {F} (h : CapComplement R F)
    (p) (hp : ∃ n : ℕ, Odd n ∧ (R ^ n) p = p) :
    ∃ q, R.SameCycle p q ∧ ∀ b : Bool, (q.1,b) ∈ F ∧ R.symm (q.1,b) ∈ F := by
  have he (q : I × Bool) : ∀ b, portDegree R F (q.1,b) = portDegree R F q := by
    rcases q with ⟨i,s⟩
    intro b
    cases s <;> cases b <;> simp [h.2 i]
  by_contra hn
  have hs (q) (hq : R.SameCycle p q) : (q ∈ F ↔ R q ∉ F) := by
    have hu : portDegree R F (R q) ≠ 2 := by
      intro ht
      apply hn
      refine ⟨R q,hq.apply_right,fun b => ?_⟩
      have hd := (he (R q) b).trans ht
      simp only [portDegree] at hd
      split_ifs at hd <;> first | omega | exact ⟨by assumption, by assumption⟩
    have hl := h.1 (R q)
    simp only [portDegree,R.symm_apply_apply] at hu hl
    by_cases hx : q ∈ F <;> by_cases hy : R q ∈ F <;> simp [hx,hy] at hu hl ⊢
  have ht (j : ℕ) : (R ^ (2*j)) p ∈ F ↔ p ∈ F := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz : R.SameCycle p ((R ^ (2*j)) p) :=
        Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
      have hz' := (hs _ hz).trans ((not_congr (hs _ hz.apply_right)).trans not_not)
      rw [Nat.mul_succ,add_comm,pow_add,Equiv.Perm.mul_apply,pow_two,Equiv.Perm.mul_apply,← hz']
      exact ih
  obtain ⟨n,⟨m,hm⟩,hh⟩ := hp
  rw [hm,pow_succ',Equiv.Perm.mul_apply] at hh
  have hc := hs ((R ^ (2*m)) p) (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  rw [hh,ht] at hc
  exact iff_not_self hc

theorem cut_of_no_cover (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p)
    (hb : ¬ ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f) :
    ∃ f : I → Bool, PathSubtour.Nonconstant f ∧
      (∀ p, f p.1 = f (R p).1 ∨ f (R.symm p).1 = f p.1) ∧
      ∀ p, (∃ n : ℕ, Odd n ∧ (R ^ n) p = p) →
        ∃ q, R.SameCycle p q ∧ ∀ b : Bool, f q.1 = f (R (q.1,b)).1 ∧
          f q.1 = f (R.symm (q.1,b)).1 := by
  by_contra h
  apply hb
  apply split_of_cap_price hR
  intro w _
  obtain ⟨F,hF,_,hcost⟩ := cap_price hR h4 h2 w
  refine ⟨F,hF,?_,hcost⟩
  by_contra hd
  obtain ⟨f,hf,he,hs⟩ := hF.cut hd
  apply h
  refine ⟨f,hf,hs,fun p hp => ?_⟩
  obtain ⟨q,hq,hne⟩ := hF.full_port p hp
  exact ⟨q,hq,fun b => ⟨he _ (hne b).1,by simpa using (he _ (hne b).2).symm⟩⟩

/-- One unit of change capacity suffices with four-edge cuts.
If each larger cut has at least six edges, two units suffice. -/
theorem cover_of_cycle_lengths (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ e, R (R e) ≠ e)
    {V : Type} [Fintype V] [DecidableEq V]
    (site : I × Bool → V) (hs : ∀ i j, site i = site j ↔ R.SameCycle i j)
    (hl : (∑ v, (univ.filter fun p => site p = v).card / 4) ≤ 1 ∨
      (∑ v, (univ.filter fun p => site p = v).card / 4) ≤ 2 ∧
        SixCuts (fun p => (p.1,(R p).1))) :
    ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  by_contra hb
  obtain ⟨f,hf,h,_⟩ := cut_of_no_cover hR h4 h2 hb
  have hd := change_capacity site hs h
  rcases hl with h1|⟨h2',h6⟩
  · have := h4 f hf
    omega
  have := six_changes hR h6 hf h
  omega

#print axioms cut_of_no_cover
#print axioms cover_of_cycle_lengths
end
end RailBridge.Subdivision.LineCore
