import CycleMidpoint.ShoreColors

/-!
# Contacts on the smaller part of the selected cycles
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r : V} {a b z : ↥P} {U : Finset V} {L M : Finset E} {k : ℕ}

omit [Fintype V] in
theorem shore_degrees (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset E) (U : Finset V) :
    ∑ u ∈ U, (A ∩ star g u).card =
    (A ∩ border g U).card + 2 * (A ∩ inside g U).card := by
  simp only [Paired.star, inside, border, inter_filter, inter_univ, card_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h (u : V) :
      (if decide ((g e).1 = u) ≠ decide ((g e).2 = u) then 1 else 0 : ℕ) =
      (if u = (g e).1 then 1 else 0) + (if u = (g e).2 then 1 else 0) := by
    by_cases h : u = (g e).1
    · simp [h, hl e, (hl e).symm]
    · simp [h,Ne.symm h,eq_comm]
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  by_cases h₁ : (g e).1 ∈ U <;> by_cases h₂ : (g e).2 ∈ U <;> simp [h₁,h₂]

omit [Fintype V] in
theorem shore_restrict (hl : ∀ e, (g e).1 ≠ (g e).2) (hAC : A ⊆ C) (U : Finset V) :
    ∑ u ∈ vertices g C ∩ U, (A ∩ star g u).card =
    (A ∩ border g U).card + 2 * (A ∩ inside g U).card := by
  rw [← shore_degrees hl]
  apply sum_subset inter_subset_right
  intro u hu hx
  rw [card_eq_zero, ← not_nonempty_iff_eq_empty, ← vertex_iff hl]
  exact fun h => hx (mem_inter.mpr ⟨vertices_mono hAC h,hu⟩)


omit [Fintype V] in
theorem Pattern.count (h : Pattern g C v k L) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : v ∈ vertices g C) (U : Finset V) :
    ((vertices g C ∩ U).erase v).card + (if v ∈ U then k else 0) =
      (L ∩ border g U).card + 2 * (L ∩ inside g U).card := by
  rw [← shore_restrict hl h.sub U]
  have hs : ∑ u ∈ (vertices g C ∩ U).erase v, (L ∩ star g u).card =
      ((vertices g C ∩ U).erase v).card := by
    convert sum_congr (s₁ := (vertices g C ∩ U).erase v) (f := fun u => (L ∩ star g u).card)
      (g := fun _ => 1) rfl (fun u hu => (h.deg u
        (mem_inter.mp (mem_erase.mp hu).2).1).trans (if_neg (mem_erase.mp hu).1)) using 1
    simp
  by_cases hU : v ∈ U
  · rw [← sum_erase_add _ _ (mem_inter.mpr ⟨hv,hU⟩), hs, h.deg v hv, if_pos rfl, if_pos hU]
  · have hmem : v ∉ vertices g C ∩ U := by simp [hU]
    rw [erase_eq_of_not_mem hmem] at hs
    rw [erase_eq_of_not_mem hmem, hs, if_neg hU, add_zero]


theorem Circuit.count (c : Circuit g A) (hl : ∀ e, (g e).1 ≠ (g e).2) (U : Finset V) :
    2 * (vertices g A ∩ U).card =
      (A ∩ border g U).card + 2 * (A ∩ inside g U).card := by
  rw [← shore_restrict hl (Subset.refl A)]
  calc
    _ = ∑ _ ∈ vertices g A ∩ U, 2 := by simp [mul_comm]
    _ = _ := sum_congr rfl fun x hx => (c.degree hl (mem_inter.mp hx).1).symm

/-- A shore cut with exactly two unchanged edges. -/
structure Obstruction (g : E → V × V) (r : V) {P : Finset (Finset E)}
    (a b z : ↥P) (v : V) (U : Finset V) : Prop extends Selected g r a b v where
  za : z ≠ a
  zb : z ≠ b
  large : 2 ≤ U.card
  other : 2 ≤ Uᶜ.card
  off : border g U \ (a.val ∪ b.val) ⊆ z.val
  two : (border g U \ (a.val ∪ b.val)).card = 2
  contacts : ∀ w ∈ U, w ∈ vertices g a.val ∪ vertices g b.val → w ≠ v → w ∈ vertices g z.val
  low : ∃ L, Pattern g a.val v 0 L ∧ Disjoint L (border g U)
  high : ∃ M, Pattern g b.val v 2 M ∧ Disjoint M (border g U)

theorem Obstruction.shared (p : Obstruction g r a b z v U) : v ∉ vertices g z.val :=
  p.no_third p.za p.zb


variable {d : ↥P}

theorem Obstruction.meet_eq (p : Obstruction g r a b z v U) (hd : d = a ∨ d = b) :
    (vertices g d.val ∩ U).erase v = vertices g d.val ∩ U ∩ vertices g z.val := by
  ext t
  simp only [mem_erase, mem_inter]
  constructor
  · rintro ⟨hne,ht,hu⟩
    refine ⟨⟨ht,hu⟩,p.contacts t hu ?_ hne⟩
    rcases hd with rfl|rfl
    · exact mem_union_left _ ht
    · exact mem_union_right _ ht
  · rintro ⟨ht,hz⟩
    exact ⟨fun he => p.shared (he ▸ hz),ht⟩

theorem Obstruction.bounds (p : Obstruction g r a b z v U)
    (hd : d = a ∨ d = b) (hn : d ≠ z) (hk : k = 0 ∨ k = 2)
    (pat : Pattern g d.val v k L) (hL : Disjoint L (border g U)) :
    ((vertices g d.val ∩ U ∩ vertices g z.val).card = 0 ∨
      (vertices g d.val ∩ U ∩ vertices g z.val).card = 2) ∧
    (d.val ∩ border g U).card ≤ (vertices g d.val ∩ U ∩ vertices g z.val).card +
      (if v ∈ U then 2 - k else 0) := by
  have hv : v ∈ vertices g d.val := hd.elim (fun h => h.symm ▸ p.left) (fun h => h.symm ▸ p.right)
  have htwo := p.best.contacts_le_two p.loopless d.prop z.prop (val_ne hn)
  have ht : (vertices g d.val ∩ U ∩ vertices g z.val).card ≤ 2 :=
    (card_le_card (inter_subset_inter_right inter_subset_left)).trans htwo
  have hl := pat.count p.loopless hv U
  have ht' := (pat.complement p.loopless (p.best.circuit d.prop)).count p.loopless hv U
  rw [p.meet_eq hd, disjoint_iff_inter_eq_empty.mp hL,card_empty] at hl
  rw [p.meet_eq hd] at ht'
  have hd' : d.val ∩ border g U ⊆ (d.val \ L) ∩ border g U := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₁,disjoint_right.mp hL h₂⟩,h₂⟩
  have hle := card_le_card hd'
  split_ifs at * <;> omega


theorem Obstruction.counts (p : Obstruction g r a b z v U) :
    let i := (vertices g a.val ∩ U ∩ vertices g z.val).card
    let j := (vertices g b.val ∩ U ∩ vertices g z.val).card
    (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) ∧
    (a.val ∩ border g U).card ≤ i + (if v ∈ U then 2 else 0) ∧
    (b.val ∩ border g U).card ≤ j ∧
    (z.val ∩ border g U).card = 2 ∧
    (border g U).card = (a.val ∩ border g U).card + (b.val ∩ border g U).card + 2 := by
  obtain ⟨L,hl,hL⟩ := p.low
  obtain ⟨M,hm,hM⟩ := p.high
  have h₁ := p.bounds (.inl rfl) p.za.symm (.inl rfl) hl hL
  have h₂ := p.bounds (.inr rfl) p.zb.symm (.inr rfl) hm hM
  refine ⟨h₁.1,h₂.1,h₁.2,by simpa using h₂.2,?_,?_⟩
  · rw [← p.two]
    congr 1
    exact Subset.antisymm
      (fun _ he => mem_sdiff.mpr ⟨(mem_inter.mp he).2, p.off_edge p.za p.zb (mem_inter.mp he).1⟩)
      (fun _ he => mem_inter.mpr ⟨p.off he,(mem_sdiff.mp he).1⟩)
  · have h := border_decomposition (g := g) (a.val ∪ b.val) U
    rw [p.two, union_border_decomposition (p.best.separate a.prop b.prop (val_ne p.ne)) rfl] at h
    exact h


theorem Obstruction.at_v (p : Obstruction g r a b z v U) (hv : v ∈ U) :
    b.val ∩ star g v ⊆ b.val ∩ inside g U := by
  obtain ⟨M,hm,hM⟩ := p.high
  have heq : M ∩ star g v = b.val ∩ star g v := by
    refine eq_of_subset_of_card_le (inter_subset_inter_right hm.sub) ?_
    rw [hm.deg v p.right, if_pos rfl, (p.best.circuit b.prop).degree p.loopless p.right]
  intro e he
  have h : e ∉ border g U := disjoint_left.mp hM (mem_inter.mp (heq.symm ▸ he :
    e ∈ M ∩ star g v)).1
  simp at h
  refine mem_inter.mpr ⟨(mem_inter.mp he).1, mem_inside.mpr ?_⟩
  rcases (star_iff p.loopless).mp (mem_inter.mp he).2 with hu|hu
  · exact ⟨hu.symm ▸ hv, h.mp (hu.symm ▸ hv)⟩
  · exact ⟨h.mpr (hu.symm ▸ hv), hu.symm ▸ hv⟩

theorem Obstruction.b_size (p : Obstruction g r a b z v U) :
    (vertices g b.val ∩ U ∩ vertices g z.val).card = 2 := by
  obtain ⟨hi,hj,hx,hy,_,hs⟩ := p.counts
  have h₆ := p.six U p.large p.other
  rcases hj with hj|hj
  · have hv : v ∈ U := by by_contra hn; rw [if_neg hn] at hx; omega
    have hc := (p.best.circuit b.prop).count p.loopless U
    have hh := card_le_card (p.at_v hv)
    rw [(p.best.circuit b.prop).degree p.loopless p.right] at hh
    rw [← p.meet_eq (.inr rfl), card_erase_of_mem (mem_inter.mpr ⟨p.right,hv⟩)] at hj
    omega
  · exact hj


theorem Obstruction.lone (p : Obstruction g r a b z v U)
    (h : (vertices g a.val ∩ U ∩ vertices g z.val).card = 0) :
    v ∈ U ∧ b.val ∩ inside g U = b.val ∩ star g v := by
  obtain ⟨_,hj,hx,hy,_,hs⟩ := p.counts
  have h₆ := p.six U p.large p.other
  have hv : v ∈ U := by by_contra hn; rw [if_neg hn] at hx; omega
  refine ⟨hv, (eq_of_subset_of_card_le (p.at_v hv) ?_).symm⟩
  rw [(p.best.circuit b.prop).degree p.loopless p.right]
  have hc := (p.best.circuit b.prop).count p.loopless U
  have hb := p.b_size
  rw [← p.meet_eq (.inr rfl), card_erase_of_mem (mem_inter.mpr ⟨p.right,hv⟩)] at hb
  rw [if_pos hv] at hx
  omega

end CycleMidpoint
