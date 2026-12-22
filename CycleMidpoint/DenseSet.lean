import CycleMidpoint.Minority
import CycleMidpoint.Single

/-!
# Two independent cycles on a small shore
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r : V} {U : Finset V} {a b z : ↥P}

omit [Fintype V] [DecidableEq E] in
theorem within (h : A ⊆ inside g U) : vertices g A ⊆ U := by
  intro x hx
  rcases mem_union.mp hx with h'|h'
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h'
    exact (mem_inside.mp (h he)).1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h'
    exact (mem_inside.mp (h he)).2

/-- Two distinct nonempty even subgraphs give one with even edge count. -/
theorem double_cycle (ha : A ⊆ inside g U) (hU : 1 ≤ U.card)
    (hsize : U.card < A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ EvenState g B ∧ Even B.card := by
  obtain ⟨X,hx,hX,hxe⟩ := exists_even_subset (g := g) (A := A)
    (card_pos.mp (by omega)) ((card_le_card (within ha)).trans hsize.le)
  obtain ⟨e,he⟩ := hX
  have hcard := card_erase_add_one (hx he)
  obtain ⟨Y,hy,hY,hye⟩ := exists_even_subset (g := g) (A := A.erase e)
    (card_pos.mp (by omega)) ((card_le_card (within ((erase_subset _ _).trans ha))).trans (by omega))
  have hy' := hy.trans (erase_subset _ _)
  by_cases hp : Even X.card
  · exact ⟨X,hx,⟨e,he⟩,hxe,hp⟩
  by_cases hq : Even Y.card
  · exact ⟨Y,hy',hY,hye,hq⟩
  refine ⟨symmDiff X Y, ?_, ⟨e, mem_symmDiff.mpr (.inl ⟨he,fun h =>
    not_mem_erase _ _ (hy h)⟩)⟩, ?_, ?_⟩
  · intro j hj
    exact (mem_symmDiff.mp hj).elim (fun h => hx h.1) (fun h => hy' h.1)
  · intro f
    rw [sum_symmDiff, hxe f, hye f, add_zero]
  · have odd (S : Finset E) (h : ¬Even S.card) : (S.card : ZMod 2) = 1 := by
      obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
      rw [hk]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2,zero_mul,zero_add]
    have h := sum_symmDiff X Y (fun _ => (1 : ZMod 2))
    simp [odd X hp,odd Y hq,CharTwo.add_self_eq_zero] at h
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)


omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem contains_circuit (ha : A.Nonempty) (he : EvenState g A) :
    ∃ X ⊆ A, Circuit g X := by
  classical
  let S := A.powerset.filter (fun B => B.Nonempty ∧ EvenState g B)
  obtain ⟨X,hx,hmin⟩ := exists_min_image S card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha,he⟩⟩
  obtain ⟨hxA,hxN,hxe⟩ := mem_filter.mp hx
  have hsub := mem_powerset.mp hxA
  refine ⟨X,hsub,hxN,hxe,?_⟩
  intro B hb hn he'
  exact eq_of_subset_of_card_le hb (hmin B (mem_filter.mpr
    ⟨mem_powerset.mpr (hb.trans hsub),hn,he'⟩))


/-- One more edge than vertices suffices on at most five vertices off the root. -/
theorem dense_change (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (hr : r ∉ U) (hu : 1 ≤ U.card) (hu' : U.card ≤ 5)
    (hd : U.card < (inside g U).card) : HasChange g r := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hd)
  obtain ⟨B,hb,hn,he,hpar⟩ := double_cycle ha hu (by omega)
  have hB := hb.trans ha
  have hsmall : B.card ≤ 6 := (card_le_card hb).trans (by omega)
  have hroot : Disjoint B (star g r) := by
    refine disjoint_left.mpr fun e heb hes => hr ?_
    exact within hB ((vertex_iff hl).mpr ⟨e,mem_inter.mpr ⟨heb,hes⟩⟩)
  by_cases h : Circuit g B
  · exact change_of_short_even_circuit hl hSix h hpar hsmall hroot
  obtain ⟨C,hC,hc⟩ := contains_circuit hn he
  have hdiff : (B \ C).Nonempty := by
    apply sdiff_nonempty.mpr
    exact fun h' => h ((Subset.antisymm hC h') ▸ hc)
  obtain ⟨D,hD,hd⟩ := contains_circuit hdiff (rest_even he hc.even hC)
  have hD' := hD.trans sdiff_subset
  have hdj : Disjoint C D := (sdiff_disjoint.mono_left hD).symm
  have hsub := union_subset hC hD'
  have hcd := card_le_card hsub
  rw [card_union_of_disjoint hdj] at hcd
  have h₁ := hc.three hl hs
  have h₂ := hd.three hl hs
  have h₃ := hc.card hl
  have h₄ := hd.card hl
  have hmeet : (vertices g C ∩ vertices g D).Nonempty := by
    have hm := card_le_card (within (hsub.trans hB))
    rw [vertices_union] at hm
    have := card_union_add_card_inter (vertices g C) (vertices g D)
    exact card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hmeet
  have hc3 : C.card = 3 := by omega
  have hd3 : D.card = 3 := by omega
  exact change_of_two_short_odd_circuits hl hSix hc hd hdj
    (mem_inter.mp hu).1 (mem_inter.mp hu).2 (hc3.symm ▸ (by decide : Odd 3))
    (hd3.symm ▸ (by decide : Odd 3)) (by omega) (hroot.mono_left hsub)


theorem Obstruction.total (p : Obstruction g r a b z v U)
    (h : U ⊆ vertices g a.val ∪ vertices g b.val) :
    U.card = (vertices g a.val ∩ U ∩ vertices g z.val).card +
      (vertices g b.val ∩ U ∩ vertices g z.val).card + (if v ∈ U then 1 else 0) := by
  let X := (vertices g a.val ∩ U).erase v
  let Y := (vertices g b.val ∩ U).erase v
  have hd : Disjoint X Y := by
    refine disjoint_left.mpr fun w hx hy => ?_
    exact (mem_erase.mp hx).1 (p.unique (mem_inter.mp (mem_erase.mp hx).2).1
      (mem_inter.mp (mem_erase.mp hy).2).1)
  have heq : X ∪ Y = U.erase v := by
    ext w
    simp only [X,Y,mem_union,mem_erase,mem_inter]
    have := fun hw : w ∈ U => mem_union.mp (h hw)
    tauto
  rw [← p.meet_eq (.inl rfl), ← p.meet_eq (.inr rfl), ← card_union_of_disjoint hd, heq]
  split
  · exact (card_erase_add_one (by assumption)).symm
  · rw [erase_eq_of_not_mem (by assumption),add_zero]

theorem Obstruction.chord (p : Obstruction g r a b z v U)
    (h : U ⊆ vertices g a.val ∪ vertices g b.val)
    (ht : (vertices g a.val ∩ U ∩ vertices g z.val).card = 0) :
    ∃ e ∈ z.val, (g e).1 ∈ vertices g b.val ∧ (g e).2 ∈ vertices g b.val := by
  have hsub : U ⊆ vertices g b.val := by
    intro x hx
    rcases mem_union.mp (h hx) with ha|hb
    · by_cases hv : x = v
      · exact hv.symm ▸ p.right
      have hm : x ∈ vertices g a.val ∩ U ∩ vertices g z.val :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hx⟩,p.contacts _ hx (h hx) hv⟩
      rw [card_eq_zero.mp ht] at hm
      exact (not_mem_empty _ hm).elim
    · exact hb
  have hle : 2 ≤ (vertices g z.val ∩ U).card := by
    rw [← p.b_size]
    apply card_le_card
    exact fun e he => mem_inter.mpr ⟨(mem_inter.mp he).2,(mem_inter.mp (mem_inter.mp he).1).2⟩
  have hc := (p.best.circuit z.prop).count p.loopless U
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (z.val ∩ inside g U).card by
    rw [p.counts.2.2.2.2.1] at hc; omega)
  obtain ⟨ha,hb⟩ := mem_inside.mp (mem_inter.mp he).2
  exact ⟨e,(mem_inter.mp he).1,hsub ha,hsub hb⟩


/-- A cut below the bound with no hidden vertex gives a chord or two independent cycles. -/
theorem Obstruction.visible (p : Obstruction g r a b z v U)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (h : U ⊆ vertices g a.val ∪ vertices g b.val) : HasChange g r := by
  obtain ⟨hi,_,hx,hy,_,hc⟩ := p.counts
  rcases hi with hi|hi
  · obtain ⟨e,he,hu,hv⟩ := p.chord h hi
    exact change_of_stable_odd_cycle_with_chord p.best.toMaximum p.quartic p.loopless p.six
      b p.stableB p.br p.bo e (disjoint_left.mp (p.best.separate z.prop b.prop
        (val_ne p.zb)) he) hu hv
  have hn : r ∉ U := fun hr => (mem_union.mp (h hr)).elim p.ar p.br
  have hdeg := shore_degrees p.loopless univ U
  simp only [univ_inter, p.quartic.degree, sum_const,smul_eq_mul] at hdeg
  have htot := p.total h
  have hj := p.b_size
  refine dense_change p.loopless hs p.six hn (le_trans (by decide : 1 ≤ 2) p.large)
    (by split_ifs at * <;> omega) ?_
  split_ifs at * <;> omega

end CycleMidpoint
