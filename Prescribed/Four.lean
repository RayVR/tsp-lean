import Prescribed.Charge
import Prescribed.Law
import Prescribed.Extra

/-!
# A walk with four boundary contacts

The two additional odd vertices can miss a search group.
Over three rows per unit of mass, one extra double edge suffices.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}


theorem four_terminal_atoms (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y) :
    ∃ q : ℕ, 0 < q ∧ ∃ X F : Fin (3*q) → Finset E,
      (∀ i, Disjoint (X i ∪ F i) (star g r)) ∧
      (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) =
        ∑ v ∈ univ.filter (Touch g r), z v) ∧
      (∀ i, Joins g (X i ∪ F i) (univ.erase r)) ∧
      (∑ i, ((X i).card + 2 * (F i).card)) ≤ q * (2 * (univ \ star g r).card + 1) ∧
      ∀ v ≠ r, (∑ i, portCharge ((X i ∩ star g v).card +
        if v ∈ univ.filter (Touch g r) then 1 else 0)) ≤ 3*q := by
  obtain ⟨L,h,hf,_⟩ := terminal_search hg hl h6 hn hx hy hxy
  have hz : y ∈ (univ.erase r).erase x := by simp [hy.1.symm,hxy.symm]
  have hu := insert_erase hz
  obtain ⟨D,hd,hdr,hdx⟩ := h.low_at_terminal hl hu
  obtain ⟨hcnt,_⟩ := h.terminal_count hg hl h6 hn hu (not_mem_erase _ _) hx hy hd hdr hdx
  obtain ⟨M,hm,hp⟩ := h.pairs hg hd
  let C := univ.filter (Touch g r)
  let A := univ.filter fun v => v ≠ r ∧ ¬ Touch g r v
  have ha : r ∉ A := by simp [A]
  have ht : ∀ v ∈ A, ¬ Touch g r v := fun _ hv => (mem_filter.mp hv).2.2
  have hC : Even C.card := by unfold C; rw [contacts_card hg hl h6 hn]; decide
  obtain ⟨q,hq,X,hr,he,hb,hs⟩ := inner_counts hg hl h6 hn hm ha ht C hC
    (even_contact_labels hg hl h6 hn hm ha ht) (fun e => if e ∈ D then 1 else 2)
    (fun e => by by_cases h : e ∈ D <;> simp [h])
  have ho i v : Odd (X i ∩ star g v).card ↔ Touch g r v := by
    simpa [C] using odd_iff_terminal (he i) v
  obtain ⟨R,hR,hRC,hhit⟩ := h.four_terminal_repair hg hl h6 hn hx hy hxy hu hf hd hdx hr hb ho
  have hsr : Disjoint (singles L ∪ D) (star g r) := by
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr fun e he => ?_,hdr⟩
    have he' := singles_subset L he
    rw [h.terminal_edges hl hu] at he'
    exact (mem_sdiff.mp (mem_sdiff.mp he').1).2
  let F (i) := (singles L \ X i) ∪ R i
  have hs' := fun v (hv : v ≠ r) (hnr : ¬ Touch g r v) =>
    hs v (mem_filter.mpr ⟨mem_univ _,hv,hnr⟩)
  refine ⟨q,hq,X,F,fun i => disjoint_union_left.mpr ⟨hr i,disjoint_union_left.mpr
    ⟨(disjoint_union_left.mp hsr).1.mono_left sdiff_subset,hR i⟩⟩,he,?_,?_,?_⟩
  · intro i
    have hmeet : ((X i ∪ R i) ∩ star g x).Nonempty := by
      obtain ⟨k,hk⟩ := (ho i x).mpr hx
      exact (card_pos.mp (show 0 < (X i ∩ star g x).card by omega)).mono
        (inter_subset_inter subset_union_left (Subset.refl _))
    have hits (c) (hc : c ∈ L) (hc' : 2 ≤ c.edges.card) :
        ((X i ∪ R i) ∩ c.edges).Nonempty := by
      by_cases hco : Touch g r c.center
      · exact hhit i c hc hco hc'
      obtain ⟨hce,hnr,_,_⟩ := h.without_two hl hu hc
      have hny : c.center ≠ y := fun h => hco (h.symm ▸ hy)
      have hi := h.marked_hit hg hc hc' hnr hco hm
        (hp c hc (.inl ((mem_insert.mp hce).resolve_left hny)) hc') hb
        (hs' c.center hnr hco) i (Nat.not_odd_iff_even.mp (mt (ho i _).mp hco))
      exact hi.mono (inter_subset_inter subset_union_left (Subset.refl _))
    refine joins_mono (h.terminal_join hl hu (disjoint_union_left.mpr ⟨hr i,hR i⟩) hmeet hits) ?_
    intro e hmem
    simp only [F,mem_union,mem_sdiff] at hmem ⊢
    tauto
  · have hc := interior_price hd.disjoint hsr hr hb (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,hcnt] at hc
    push_cast at hc
    have hbase : (∑ i, ((X i).card + 2 * (singles L \ X i).card)) + q =
        q * (2 * (univ \ star g r).card) := by
      apply Nat.cast_injective (R := ℝ)
      push_cast
      linarith only [hc]
    calc
      _ ≤ ∑ i, ((X i).card + 2 * (singles L \ X i).card + 2 * (R i).card) := by
        refine sum_le_sum fun i _ => ?_
        have := card_union_le (singles L \ X i) (R i)
        unfold F
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,Nat.mul_add q _ 1]
        omega
  · exact contact_fee_bound hg h6 hn C (fun _ hv => (mem_filter.mp hv).2) hm hr
      (fun i => odd_iff_terminal (he i)) hb hs'
      (fun v hv hv' => (hv' (mem_filter.mpr ⟨mem_univ _,hv⟩)).elim)

#print axioms four_terminal_atoms

end
end RailBridge.Paired
