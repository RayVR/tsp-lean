import MatchingCuts.Middle

/-!
# Count all omitted edges outside one exceptional child

At a child with all slots available, each omitted edge uses at
least one unit of slack. If the other children together have at
most one unit, their selected edges determine an active region.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

omit [Fintype V] in
private theorem omitted (hg : Quartic g) (F : Finset E) (X : Finset V) :
    load g F X + (contacts g X \ F).card ≤ 4 * X.card := by
  have h : contacts g X \ F ⊆ X.biUnion (fun v => star g v \ F) := by
    intro e he
    obtain ⟨hc,hn⟩ := mem_sdiff.mp he
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨he,hn⟩⟩
  refine (Nat.add_le_add_left ((card_le_card h).trans card_biUnion_le) _).trans ?_
  unfold load
  rw [← sum_add_distrib]
  have he (v) (_ : v ∈ X) : (F ∩ star g v).card + (star g v \ F).card = 4 := by
    rw [inter_comm,card_inter_add_card_sdiff,hg.degree]
  rw [sum_congr rfl he]
  simp [mul_comm]

variable {q : Finset V → ℕ → Finset E}

theorem slot_slack (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : X.card = 1 ∨ Direct g C X ∧ Room (border g X) (traceOn g C X) (q X))
    (F : Finset E) :
    let u := used (permits g q) F X
    let s := 2 * u - load g F X
    load g F X + s = 2 * u ∧
    ((F ∩ contacts g X).Nonempty → (contacts g X \ F).card ≤ s ∨ 2 ≤ s) ∧
    (u ≠ 2 * X.card → u < (F ∩ contacts g X).card →
      Direct g C X ∧ 2 ≤ s ∧ (s = 2 → Ends g F C X)) := by
  dsimp only
  by_cases hu : used (permits g q) F X = 2 * X.card
  · have := omitted hg F X
    exact ⟨by omega,fun _ => .inl (by omega),fun hh => (hh hu).elim⟩
  by_cases ht : (F ∩ contacts g X).Nonempty
  · obtain ⟨hd,hq⟩ := hx.resolve_left (all_or_room ht hu)
    obtain ⟨hl',he⟩ := short_slots hg hl hd.2.1 hq ht hu
    exact ⟨by omega,fun _ => .inr (by omega),fun _ hh =>
      ⟨hd,by omega,fun h => he hh (by omega)⟩⟩
  have hn := not_nonempty_iff_eq_empty.mp ht
  have he : load g F X = 0 := by
    refine sum_eq_zero fun v hv => card_eq_zero.mpr ?_
    exact subset_empty.mp (show F ∩ star g v ⊆ ∅ by
      rw [← hn]
      exact inter_subset_inter Subset.rfl (subset_biUnion_of_mem _ hv))
  exact ⟨by omega,fun h => (ht h).elim,fun _ h => by simp [hn] at h⟩

omit [Fintype V] in
theorem active_region (P : Finpartition C) (hx : X ∈ P.parts) (s : Finset V → ℕ)
    (hp : ∀ Y ∈ P.parts, (F ∩ contacts g Y).Nonempty →
      (contacts g Y \ F).card ≤ s Y ∨ 2 ≤ s Y)
    (hs : ∑ Y ∈ P.parts.erase X, s Y ≤ 1) :
    ∃ A, Active g F C X A ∧ (contacts g A \ F).card ≤ ∑ Y ∈ P.parts.erase X, s Y := by
  let H := (P.parts.erase X).filter fun Y => (F ∩ contacts g Y).Nonempty
  have hh : H ⊆ P.parts.erase X := filter_subset _ _
  let A := H.biUnion id
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨Y,hy,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hne,hy'⟩ := mem_erase.mp (hh hy)
    exact mem_sdiff.mpr ⟨P.subset hy' hv,fun ht => hne (P.eq_of_mem_parts hy' hx hv ht)⟩
  · intro v hv hn e he ht
    obtain ⟨Y,hy,hv'⟩ := P.exists_mem hv
    have hne : Y ≠ X := fun h => hn (h ▸ hv')
    exact mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,
      ⟨e,mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨v,hv',ht⟩⟩⟩⟩,hv'⟩
  have hsub : contacts g A \ F ⊆ H.biUnion (fun Y => contacts g Y \ F) := by
    intro e he
    obtain ⟨hc,hn⟩ := mem_sdiff.mp he
    obtain ⟨v,hv,hs⟩ := mem_biUnion.mp hc
    obtain ⟨Y,hy,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨Y,hy,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,hv,hs⟩,hn⟩⟩
  refine ((card_le_card hsub).trans card_biUnion_le).trans
    ((sum_le_sum ?_).trans (sum_le_sum_of_subset hh))
  intro Y hy
  have hle : s Y ≤ 1 := (single_le_sum (fun _ _ => Nat.zero_le _) (hh hy)).trans hs
  exact (hp Y (mem_of_mem_erase (hh hy)) (mem_filter.mp hy).2).resolve_right (by omega)

#print axioms active_region

/-- If Hall's inequality failed, a single exceptional child would
leave at most one unit of slack for all the other children. -/
theorem reserved_hall (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C)
    (ht : T ⊆ border g C) (ht' : T.card = 5)
    (P : Finpartition C) (hp : ∀ X ∈ P.parts,
      X.card = 1 ∨ Direct g C X ∧ Room (border g X) (traceOn g C X) (q X))
    (hf : F ⊆ inside g C ∪ T) :
    F.card ≤ ∑ X ∈ P.parts, used (permits g q) F X := by
  let u := used (permits g q) F
  let s (X) := 2 * u X - load g F X
  by_contra! hbad
  have hsmall : (F ∩ border g C).card ≤ 5 := by
    suffices hh : F ∩ border g C ⊆ T from (card_le_card hh).trans_eq ht'
    intro e he
    obtain ⟨he,hb⟩ := mem_inter.mp he
    exact (mem_union.mp (hf he)).resolve_left
      (fun hi => disjoint_left.mp (border_disjoint g C) hi hb)
  have hslot (X) (hx : X ∈ P.parts) := slot_slack hg hl (hp X hx) F
  obtain ⟨X,hx,hu,hx'⟩ : ∃ X ∈ P.parts, u X ≠ 2 * X.card ∧
      u X < (F ∩ contacts g X).card := by
    by_contra! h
    apply not_le.mpr hbad
    apply ordinary_count hg hl hw ht (.inr ⟨hc.large hl hm,ht'⟩) P hf
    exact fun X hx => or_iff_not_imp_left.mpr (h X hx)
  obtain ⟨hd,hs,he⟩ := (hslot X hx).2.2 hu hx'
  have hsum : (∑ Y ∈ P.parts, load g F Y) + ∑ Y ∈ P.parts, s Y =
      2 * ∑ Y ∈ P.parts, used (permits g q) F Y := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun Y hy => (hslot Y hy).1
  have hload := load_count hl P ht hf
  have hrest := sum_erase_add P.parts s hx
  change 2 ≤ s X at hs
  obtain ⟨A,ha,hj⟩ := active_region (g := g) (F := F) P hx s
    (fun Y hy => (hslot Y hy).2.1) (by omega)
  apply ha.enough hl hd hc hsmall (by omega)
  intro hj'
  apply he
  change s X = 2
  omega

#print axioms reserved_hall

end
end RailBridge.Paired.Ten
