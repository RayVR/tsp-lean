import CycleGirth
import ManyPairs.SixRates

/-!
# Cuts with at most two edges outside a matching

A short cut of this kind forces circuits on both sides.
Removal of the root adds at most four to the sum of two boundaries.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
open scoped symmDiff
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V} {M : V → Finset E} {N : Finset E}

omit [Fintype V] in
private theorem shore_after_root (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : V) {X : Finset E} (hX : Circuit g X) (hv : vertices g X ⊆ S) :
    ∃ A ⊆ S, u ∉ A ∧ Joins g univ A ∧ (∃ Y, Circuit g Y ∧ vertices g Y ⊆ insert u A) ∧
      A.Nonempty ∧ (border g A).card ≤ (border g S).card + if u ∈ S then 4 else 0 := by
  obtain ⟨d,hd⟩ := hX.ne
  have hh := ends_mem (g := g) hd
  obtain ⟨v,hv',hvd⟩ : ∃ v ∈ S.erase u, (g d).1 = v ∨ (g d).2 = v := by
    by_cases h : (g d).1 = u
    · exact ⟨_,mem_erase.mpr ⟨(hl d).symm.trans_eq h,hv hh.2⟩,.inr rfl⟩
    exact ⟨_,mem_erase.mpr ⟨h,hv hh.1⟩,.inl rfl⟩
  let Q := clusters g univ (S.erase u)
  let A := Q.part v
  obtain ⟨hn,ha,hj,hdis⟩ := mem_clusters.mp (show A ∈ Q.parts from Q.part_mem.mpr hv')
  have hu : u ∉ A := fun h => not_mem_erase _ _ (ha h)
  have hflat (e) (h₁ : (g e).1 ∈ S) (h₂ : (g e).2 ∈ S)
      (k₁ : (g e).1 ≠ u) (k₂ : (g e).2 ≠ u) : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
    not_not.mp fun h => disjoint_left.mp hdis (mem_univ e)
      (mem_across.mpr ⟨mem_erase.mpr ⟨k₁,h₁⟩,mem_erase.mpr ⟨k₂,h₂⟩,h⟩)
  refine ⟨A,ha.trans (erase_subset _ _),hu,hj,?_,hn,?_⟩
  · let Y := X.filter fun e => (g e).1 ∈ A ∨ (g e).2 ∈ A
    have hy : Y.Nonempty := by
      have h : v ∈ A := Q.mem_part_self.mpr hv'
      refine ⟨d,mem_filter.mpr ⟨hd,?_⟩⟩
      rcases hvd with h'|h' <;> simp [h',h]
    have hele (e) (he : e ∈ X) :
        ((g e).1 ∈ A ↔ (g e).2 ∈ A) ∨ (g e).1 = u ∨ (g e).2 = u := by
      by_cases h : (g e).1 = u ∨ (g e).2 = u
      · exact .inr h
      exact .inl (hflat _ (hv (ends_mem he).1) (hv (ends_mem he).2)
        (not_or.mp h).1 (not_or.mp h).2)
    have he : EvenState g Y := by
      intro z
      unfold Y
      rw [sum_filter]
      refine Eq.trans ?_ (hX.even (fun w => if w ∈ A then z w + z u else 0))
      refine sum_congr rfl fun e h => ?_
      rcases hele e h with he|he|he
      · by_cases h' : (g e).2 ∈ A <;> simp [he,h']
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
      · by_cases h' : (g e).2 ∈ A <;> simp [he,hu,h',add_comm]
      by_cases h' : (g e).1 ∈ A <;> simp [he,hu,h']
    have hY : Y ⊆ inside g (insert u A) := by
      intro e h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      rw [mem_inside,mem_insert,mem_insert]
      rcases hele e h₁ with hh|hh|hh
      · have ha' := h₂.elim hh.mp id
        exact ⟨.inr (hh.mpr ha'),.inr ha'⟩
      · exact ⟨.inl hh,.inr (h₂.resolve_left (hh.symm ▸ hu))⟩
      exact ⟨.inr (h₂.resolve_right (hh.symm ▸ hu)),.inl hh⟩
    obtain ⟨Z,hZ,hc⟩ := contains_circuit hy he
    exact ⟨Z,hc,within (hZ.trans hY)⟩
  have hsub : border g A ⊆ border g S ∪ (if u ∈ S then star g u else ∅) := by
    intro e he
    have hne := mem_border.mp he
    apply mem_union.mpr
    by_cases hb : e ∈ border g S
    · exact .inl hb
    have hh : (g e).1 ∈ S ↔ (g e).2 ∈ S := not_not.mp (mt mem_border.mpr hb)
    have has : (g e).1 ∈ S ∧ (g e).2 ∈ S := by
      have hx : A ⊆ S := ha.trans (erase_subset _ _)
      by_cases h : (g e).1 ∈ A
      · exact ⟨hx h,hh.mp (hx h)⟩
      have h' : (g e).2 ∈ A := not_not.mp fun k => hne (iff_of_false h k)
      exact ⟨hh.mpr (hx h'),hx h'⟩
    have he' : (g e).1 = u ∨ (g e).2 = u :=
      or_iff_not_imp_left.mpr fun h => not_not.mp fun k => hne (hflat e has.1 has.2 h k)
    have hu' : u ∈ S := he'.elim (fun h => h ▸ has.1) (fun h => h ▸ has.2)
    exact .inr (by rw [if_pos hu']; exact (star_iff hl).mpr he')
  refine (card_le_card hsub).trans ((card_union_le ..).trans ?_)
  split <;> simp [hg.degree]

/-- Two cyclic shores give two sets for the boundary condition.
Their total boundary increases by at most the four root edges. -/
theorem CircuitCuts.cyclic {K k : ℕ} (hc : CircuitCuts g u K k)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∃ X, Circuit g X ∧ vertices g X ⊆ S)
    (ht : ∃ X, Circuit g X ∧ vertices g X ⊆ Sᶜ) :
    K + 4 * k ≤ 2 * (border g S).card := by
  obtain ⟨X,hX,hx⟩ := hs
  obtain ⟨Y,hY,hy⟩ := ht
  obtain ⟨A,ha,hu,hj,h₁,hn,hb⟩ := shore_after_root hg hl u hX hx
  obtain ⟨B,hb',hv,hk,h₂,_,hb''⟩ := shore_after_root hg hl u hY hy
  have hd : Disjoint A B := disjoint_left.mpr fun _ h h' => mem_compl.mp (hb' h') (ha h)
  have hn' : A ≠ B := fun h => by
    obtain ⟨v,hv⟩ := hn
    exact disjoint_left.mp hd hv (h ▸ hv)
  have h := hc {A,B} (by rw [card_pair hn']) (by
    intro C hC D hD hne
    simp only [mem_coe,mem_insert,mem_singleton] at hC hD
    rcases hC with rfl|rfl <;> rcases hD with rfl|rfl
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    exact (hne rfl).elim) (by
      intro C hC
      rcases mem_insert.mp hC with rfl|hC
      · exact ⟨hu,hj,h₁⟩
      rw [mem_singleton.mp hC]
      exact ⟨hv,hk,h₂⟩)
  rw [card_pair hn',sum_pair hn'] at h
  have he : border g Sᶜ = border g S := by ext; simp only [mem_border,mem_compl,not_iff_not]
  rw [he] at hb''
  by_cases h' : u ∈ S <;> simp only [mem_compl,h',not_true_eq_false,not_false_eq_true,
    ↓reduceIte] at hb hb'' <;> omega

#print axioms CircuitCuts.cyclic

omit [Fintype V] in
/-- A family can have at most one boundary below fourteen.
The smallest boundary and one other boundary give the entire test. -/
theorem circuitCuts_iff_pair {K : ℕ} (hK : K = 13 ∨ K = 14)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (u : V) :
    CircuitCuts g u K 2 ↔
      ∀ A B : Finset V, Disjoint A B →
        (u ∉ A ∧ Joins g univ A ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u A) →
        (u ∉ B ∧ Joins g univ B ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u B) →
        26 ≤ (border g A).card + (border g B).card := by
  let d (A : Finset V) := (border g A).card
  have he (A : Finset V) : d A ≤ 12 ∨ 14 ≤ d A := by
    unfold d
    have := paid_counts hg hl A
    omega
  constructor
  · rintro hc A B hab hA hB
    have hn : A ≠ B := by
      rintro rfl
      have hz : A = ∅ := disjoint_self.mp hab
      obtain ⟨X,hX,hx⟩ := hA.2.2
      obtain ⟨e,he⟩ := hX.ne
      obtain ⟨h₁,h₂⟩ := ends_mem (g := g) he
      have hl' := hl e
      have h₁' := hx h₁
      have h₂' := hx h₂
      simp only [hz,insert_empty_eq,mem_singleton] at h₁' h₂'
      exact hl' (h₁'.trans h₂'.symm)
    have hh := hc {A,B} (by rw [card_pair hn]) (by
      intro S hS T hT hne
      simp only [mem_coe,mem_insert,mem_singleton] at hS hT
      rcases hS with rfl|rfl <;> rcases hT with rfl|rfl
      · exact (hne rfl).elim
      · exact hab
      · exact hab.symm
      exact (hne rfl).elim) (by
        intro S hS
        simp only [mem_insert,mem_singleton] at hS
        exact hS.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB))
    rw [card_pair hn,sum_pair hn] at hh
    have := paid_counts hg hl A
    have := paid_counts hg hl B
    omega
  intro h L hL hd hj
  obtain ⟨A,ha,hmin⟩ := exists_min_image L d (card_pos.mp (by omega))
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (L.erase A).card by rw [card_erase_of_mem ha]; omega)
  have hlow (D) (hD : D ∈ L.erase A) : 14 ≤ d D ∧ 26 ≤ d D + d A := by
    obtain ⟨hne,hD⟩ := mem_erase.mp hD
    have hpair : 26 ≤ d D + d A := h D A (hd hD ha hne) (hj D hD) (hj A ha)
    have := hmin D hD
    have := he D
    omega
  have hsum : 26 + 14 * ((L.erase A).erase B).card ≤ ∑ S ∈ L, d S := by
    rw [← sum_erase_add _ _ ha,← sum_erase_add _ _ hb]
    have h' := sum_le_sum (s := (L.erase A).erase B) fun S hS =>
      (hlow S (mem_of_mem_erase hS)).1
    rw [sum_const,smul_eq_mul,mul_comm] at h'
    have := (hlow B hb).2
    omega
  rw [card_erase_of_mem hb,card_erase_of_mem ha] at hsum
  change K * L.card + 4*2 + 4 ≤ (∑ S ∈ L, d S) + K
  rcases hK with rfl|rfl <;> omega

#print axioms circuitCuts_iff_pair

omit [Fintype V] in
/-- A failed test has two disjoint witnesses of total boundary at most 24. -/
theorem pair_of_failed_cuts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ¬ CircuitCuts g u 13 2) :
    ∃ A B : Finset V, Disjoint A B ∧
      (u ∉ A ∧ Joins g univ A ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u A) ∧
      (u ∉ B ∧ Joins g univ B ∧ ∃ X, Circuit g X ∧ vertices g X ⊆ insert u B) ∧
      (border g A).card + (border g B).card ≤ 24 := by
  rw [circuitCuts_iff_pair (.inl rfl) hg hl] at hc
  push_neg at hc
  obtain ⟨A,B,hd,ha,hb,hs⟩ := hc
  have := paid_counts hg hl A
  have := paid_counts hg hl B
  exact ⟨A,B,hd,ha,hb,by omega⟩

#print axioms pair_of_failed_cuts

omit [Fintype V] in
private theorem crossing_matching (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, (N ∩ star g v).card ≤ 1) (S : Finset V) :
    (border g S ∩ N).card ≤ S.card := by
  let v (e : E) := if (g e).1 ∈ S then (g e).1 else (g e).2
  have h (e) (he : e ∈ border g S ∩ N) : e ∈ N ∩ star g (v e) := by
    refine mem_inter.mpr ⟨(mem_inter.mp he).2,(star_iff hl).mpr ?_⟩
    unfold v
    split <;> simp
  refine card_le_card_of_injOn v ?_ ?_
  · intro e he
    have h' := mem_border.mp (mem_inter.mp he).1
    unfold v
    split
    · assumption
    exact not_not.mp fun h => h' (iff_of_false ‹_› h)
  intro e he d hd heq
  exact card_le_one.mp (hm _) _ (h e he) _ (heq.symm ▸ h d hd)

/-- A cut of size at least six has a circuit on each shore if at
most two cut edges lie outside a matching with one extra root edge. -/
theorem CircuitCuts.matching (hc : CircuitCuts g u 13 2)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, v ≠ u → (N ∩ star g v).card ≤ 1) (hu : (N ∩ star g u).card ≤ 2)
    (hn : 6 ≤ (border g S).card) (h : (border g S \ N).card ≤ 2) :
    12 ≤ (border g S).card := by
  have hbound (T : Finset V) : (border g T ∩ N).card ≤ T.card + 1 := by
    by_cases ht : (N ∩ star g u).Nonempty
    · obtain ⟨d,hd⟩ := ht
      have hM (v) : (N.erase d ∩ star g v).card ≤ 1 := by
        by_cases h : v = u
        · rw [h,show N.erase d ∩ star g u = (N ∩ star g u).erase d by
            ext; simp [and_assoc],card_erase_of_mem hd]
          omega
        exact (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (hm v h)
      have hh := crossing_matching hl hM T
      rw [show border g T ∩ N.erase d = (border g T ∩ N).erase d by
        ext; simp [and_left_comm]] at hh
      have := pred_card_le_card_erase (s := border g T ∩ N) (a := d)
      omega
    refine (crossing_matching hl (N := N) ?_ T).trans (Nat.le_succ _)
    intro v
    by_cases hv : v = u
    · rw [hv,not_nonempty_iff_eq_empty.mp ht,card_empty]
      decide
    exact hm v hv
  have he : border g Sᶜ = border g S := by ext; simp only [mem_border,mem_compl,not_iff_not]
  have h₁ := hbound S
  have h₂ := hbound Sᶜ
  rw [he] at h₂
  have hp := card_sdiff_add_card_inter (border g S) N
  have hh := hc.cyclic hg hl
    (circuit_of_deficit (S := S) hg hl (card_pos.mp (by omega)) (by omega))
    (circuit_of_deficit hg hl (card_pos.mp (by omega)) (by rw [he]; omega))
  have := paid_counts hg hl S
  omega

#print axioms CircuitCuts.matching

/-- The only edge of high frequency can be a connector. Collapse it
and change membership on its two incident physical edges. -/
theorem matching_split_width (hc : CircuitCuts g u 13 2)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, v ≠ u → (N ∩ star g v).card ≤ 1) (hr : (N ∩ star g u).card ≤ 2)
    (hM : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (f : V ⊕ V → Bool) :
    let d := manySplit g id M
    let B := univ.filter fun a => f (d a).1 ≠ f (d a).2
    let c := Sum.elim (fun _ : E => (1 : ℕ)) (fun _ : V => 2)
    6 ≤ (∑ a ∈ B, c a) → (B \ N.image Sum.inl).card ≤ 1 → 12 ≤ ∑ a ∈ B, c a := by
  intro d B c hbig hB
  let S := univ.filter fun x => f (.inl x) = true
  let P := univ.filter fun e => f (d (.inl e)).1 ≠ f (d (.inl e)).2
  let U := univ.filter fun v => f (.inl v) ≠ f (.inr v)
  have he : border g S = univ.filter fun e => f (.inl (g e).1) ≠ f (.inl (g e).2) := by
    ext e
    cases h : f (.inl (g e).1) <;> cases h' : f (.inl (g e).2) <;> simp [S,h,h']
  have hb : B = P.image Sum.inl ∪ U.image Sum.inr := by
    ext a
    cases a <;> simp [B,P,U,d,manySplit]
  have hw : (∑ a ∈ B, c a) = P.card + 2 * U.card := by
    rw [hb,sum_union (disjoint_left.mpr (by
      intro e h₁ h₂
      obtain ⟨i,_,hi⟩ := mem_image.mp h₁
      obtain ⟨j,_,hj⟩ := mem_image.mp h₂
      exact Sum.noConfusion (hi.trans hj.symm)))]
    simp [c,Nat.mul_comm]
  rw [hw] at hbig ⊢
  have hU (v) (hv : v ∈ U) : Sum.inr v ∈ B \ N.image Sum.inl :=
    mem_sdiff.mpr ⟨hb ▸ mem_union_right _ (mem_image_of_mem _ hv),by simp⟩
  have hP (e) (he : e ∈ P \ N) : Sum.inl e ∈ B \ N.image Sum.inl :=
    mem_sdiff.mpr ⟨hb ▸ mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mp he).1),
      by simp [(mem_sdiff.mp he).2]⟩
  by_cases hu : U = ∅
  · rw [hu,image_empty,union_empty] at hb
    have h : border g S = P := he.trans (lift_no_connector id M f P hb)
    have h' : (P \ N).card ≤ 1 := card_le_one.mpr fun e he d hd =>
      Sum.inl.inj (card_le_one.mp hB _ (hP e he) _ (hP d hd))
    rw [hu,card_empty] at hbig ⊢
    rw [← h] at hbig h' ⊢
    exact (hc.matching hg hl hm hr (S := S) (by omega) (by omega)).trans
      (Nat.le_add_right _ _)
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hu
  have hU' : U = {j} := eq_singleton_iff_unique_mem.mpr ⟨hj,fun v hv =>
    Sum.inr.inj (card_le_one.mp hB _ (hU v hv) _ (hU j hj))⟩
  have hsub : P ⊆ N := fun e he => not_not.mp fun h =>
    Sum.noConfusion (card_le_one.mp hB _ (hP e (mem_sdiff.mpr ⟨he,h⟩)) _ (hU j hj))
  have hb' : B = insert (.inr j) (P.image Sum.inl) := by
    rw [hb,hU',image_singleton]
    ext
    simp [or_comm]
  rw [hU',card_singleton] at hbig ⊢
  have hc' : border g S = P ∆ M j := he.trans (lift_one_connector hl id M hM
    (fun _ _ h h' => (h h').elim) f P j hb')
  have hsize : 6 ≤ (border g S).card := by
    have hem : (border g S).Nonempty := by
      rw [hc',nonempty_iff_ne_empty]
      intro h
      have := congrArg Finset.card (symmDiff_eq_empty.mp h)
      rw [(hM j).2] at this
      omega
    rw [he] at hem ⊢
    obtain ⟨e,he'⟩ := hem
    rcases cut_size_or_star h6 (fun x => f (.inl x))
      ⟨(g e).1,(g e).2,(mem_filter.mp he').2⟩ with hh|⟨v,hv⟩
    · exact hh
    have hP' : P = star g v ∆ M j := by
      rw [← hv,← he,hc',symmDiff_symmDiff_cancel_right]
    by_cases heq : v = j
    · have hp : P ⊆ star g j \ M j := by
        rw [hP',heq]
        intro e he'
        exact (mem_symmDiff.mp he').elim mem_sdiff.mpr
          (fun h => (h.2 ((hM j).1 h.1)).elim)
      have := card_le_card hp
      rw [card_sdiff (hM j).1,hg.degree,(hM j).2] at this
      omega
    have h₁ : (N ∩ star g v).card ≤ 2 := by
      by_cases h : v = u
      · exact h.symm ▸ hr
      exact (hm _ h).trans (by decide)
    have h₂ := h6.simple hg hn v j heq
    have hs : star g v ⊆ (N ∩ star g v) ∪ (star g v ∩ star g j) := by
      intro e h
      by_cases h' : e ∈ M j
      · exact mem_union_right _ (mem_inter.mpr ⟨h,(hM j).1 h'⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨hsub (by
        rw [hP']
        exact mem_symmDiff.mpr (.inl ⟨h,h'⟩)),h⟩)
    have := (card_le_card hs).trans (card_union_le ..)
    rw [hg.degree] at this
    omega
  have hsub' : border g S \ N ⊆ M j := by
    rw [hc']
    intro e h
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    exact (mem_symmDiff.mp h).elim (fun k => (h' (hsub k.1)).elim) And.left
  have h := hc.matching hg hl hm hr hsize ((card_le_card hsub').trans (hM j).2.le)
  have hs : border g S ⊆ P ∪ M j := by
    rw [hc']
    intro e he
    exact mem_union.mpr ((mem_symmDiff.mp he).imp And.left And.left)
  have := (card_le_card hs).trans (card_union_le ..)
  rw [(hM j).2] at this
  omega

#print axioms matching_split_width
end
end RailBridge.Paired
