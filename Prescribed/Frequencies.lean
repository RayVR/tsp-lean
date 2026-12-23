import Prescribed.Cut
import Prescribed.SmallCuts

/-!
# Edge frequencies for prescribed terminals after root deletion

Select a pair of incident edges at each vertex of A.
A marked pair at a separator can join its two sides.
The edge counts are free. Each selected pair has separation frequency two thirds.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem lift_mem {I : Type} [DecidableEq I] {D : Finset I} {e : I} (h : e ∈ D)
    (Y : Finset ↥D) :
    e ∈ Y.image Subtype.val ↔ (⟨e,h⟩ : D) ∈ Y := by
  rw [mem_image]
  exact ⟨by rintro ⟨⟨i,hi⟩,hmem,rfl⟩; exact hmem,fun he => ⟨_,he,rfl⟩⟩

/-- The terminal set must have even size on either side of each small cut. -/
theorem inner_counts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (T : Finset V) (ht' : Even T.card)
    (hc : ∀ f, boundary (innerHalves g r A M) f ≤ 2 →
      (∑ v ∈ T, ((f (v,false)).toNat : ZMod 2)) = 0)
    (b : E → ℕ) (hb : ∀ e, b e = 1 ∨ b e = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, Disjoint (X i) (star g r)) ∧
      (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = ∑ v ∈ T, z v) ∧
      (∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ v ∈ A, (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2 := by
  let L := (univ \ star g r).disjSum A
  let H := innerHalves g r A M
  let W (v) := if v ∈ A then M v else ∅
  let B (e : L) := Sum.elim b (fun _ => 2) e.val
  let S := T.image fun v => (v,false)
  have hi : Set.InjOn (fun v : V => (v,false)) T := fun _ _ _ _ heq => (Prod.mk.inj heq).1
  have heven : Even S.card := by simpa only [S,card_image_of_injOn hi] using ht'
  have hh : ∀ e, (H e).1 ≠ (H e).2 := fun e => halves_loopless hl W e.val
  have hb' : ∀ e, B e = 1 ∨ B e = 2 := by
    rintro ⟨e|v,_⟩
    · exact hb e
    exact Or.inr rfl
  have h₁ (f) : boundary H f ≠ 1 := by
    intro he
    obtain ⟨hk,h⟩ := small_inner_cut hg hl h6 hn hm ha ht f (he.le.trans (by decide))
    change boundary H f = _ at hk
    omega
  have h₂ (f : V × Bool → Bool) (hs : boundary H f ≤ 2) :
      (∑ e ∈ univ.filter (fun e => B e = 2),
        ((f (H e).1).toNat + (f (H e).2).toNat : ZMod 2)) =
        ∑ v ∈ S, ((f v).toNat : ZMod 2) := by
    obtain ⟨hk,h⟩ := small_inner_cut hg hl h6 hn hm ha ht f hs
    have hzero : ((boundary H f : ℕ) : ZMod 2) = 0 := by
      change boundary H f = _ at hk
      rcases h with h|h <;> rw [hk,h] <;> decide
    unfold S
    rw [sum_image hi,hc f hs]
    have hall := boundary_cast_two (g := H) univ f
    rw [show boundary (fun e : ↥(univ : Finset ↥L) => H e.val) f = boundary H f from
      sum_coe_sort _ (fun e => jump (f (H e).1) (f (H e).2)),hzero] at hall
    refine (sum_subset (filter_subset _ _) ?_).trans hall.symm
    rintro ⟨e|v,hmem⟩ hi hnot
    · have he : e ∈ univ \ star g r := by simpa [L] using hmem
      have heq : f (H ⟨Sum.inl e,hmem⟩).1 = f (H ⟨Sum.inl e,hmem⟩).2 :=
        inner_edges_equal hg hl h6 hn hm ha ht f hs e he
      rw [heq,show ∀ z : ZMod 2, z+z = 0 by decide]
    exact (hnot (mem_filter.mpr ⟨hi,rfl⟩)).elim
  obtain ⟨q,hq,Y,hY,hB⟩ := parity_counts_small hh S heven B hb' h₁ h₂
  let D i := (Y i).image Subtype.val
  let X i := univ.filter fun e => Sum.inl e ∈ D i
  have hp i (f : V × Bool → ZMod 2) :
      (∑ e ∈ D i, (f (halves g W e).1 + f (halves g W e).2)) =
        ∑ v ∈ T, f (v,false) := by
    unfold D
    rw [sum_image Subtype.val_injective.injOn]
    have hh := hY i f
    unfold S at hh
    rw [sum_image hi] at hh
    exact hh
  refine ⟨q,hq,X,?_,?_,?_,?_⟩
  · intro i
    rw [disjoint_left]
    intro e he her
    obtain ⟨j,_,heq⟩ := mem_image.mp (mem_filter.mp he).2
    have h : Sum.inl e ∈ L := heq ▸ j.property
    simp [L,her] at h
  · intro i z
    exact halves_project_edges _ g W _ (hp i) z
  · intro e he
    have hi : Sum.inl e ∈ L := by simp [L,he]
    exact (sum_congr rfl (fun i _ => if_congr
      (show e ∈ X i ↔ (⟨Sum.inl e,hi⟩ : L) ∈ Y i by
        simpa only [X,mem_filter,mem_univ,true_and] using lift_mem hi (Y i)) rfl rfl)).trans
      (hB ⟨_,hi⟩)
  intro v hv
  have hi : Sum.inr v ∈ L := by simp [L,hv]
  have sub (u) : W u ⊆ star g u := by unfold W; split; exact (hm u).1; exact empty_subset _
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hB ⟨_,hi⟩)
  have eq : Odd (X i ∩ M v).card ↔ Sum.inr v ∈ D i := by
    rw [← show W v = M v by simp [W,hv]]
    exact (halves_project_pair _ _ sub (hp i) v).symm
  exact if_congr (eq.trans (lift_mem hi (Y i))) rfl rfl

#print axioms inner_counts

/-- Prescribe the two odd terminals. No vertex of A is a contact.
If A contains a separator, a pair there must reach both sides. -/
theorem two_terminal_counts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ha : r ∉ A) (ht : ∀ v ∈ A, ¬ Touch g r v)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hc : ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P → K ⊆ A →
      ∃ v ∈ K, ∃ u ∈ Q, ∃ w ∈ P, (M v ∩ star g u).Nonempty ∧ (M v ∩ star g w).Nonempty)
    (b : E → ℕ) (hb : ∀ e, b e = 1 ∨ b e = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, Disjoint (X i) (star g r)) ∧
      (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z x + z y) ∧
      (∀ e ∉ star g r, (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ v ∈ A, (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2 := by
  have hc' (f) (hs : boundary (innerHalves g r A M) f ≤ 2) :
      (∑ v ∈ ({x,y} : Finset V), ((f (v,false)).toNat : ZMod 2)) = 0 := by
    have ht' : f (x,false) = f (y,false) := by
      by_contra hn'
      obtain ⟨Q,K,P,hh,hq,hp,hs',hblock⟩ := separator_of_labels hg hl h6 hn hm ha ht f hs hx hy hn'
      obtain ⟨v,hv,u,hu,w,hw,hu',hw'⟩ := hc _ _ _ hh hq hp hs'
      exact hblock v hv u hu w hw hu' hw'
    rw [sum_pair hxy,ht',show ∀ z : ZMod 2, z+z = 0 by decide]
  obtain ⟨q,hq,X,hr,he,hb,hs⟩ := inner_counts hg hl h6 hn hm ha ht {x,y}
    (by rw [card_pair hxy]; decide) hc' b hb
  exact ⟨q,hq,X,hr,fun i z => (he i z).trans (sum_pair hxy),hb,hs⟩

#print axioms two_terminal_counts

end
end RailBridge.Paired
