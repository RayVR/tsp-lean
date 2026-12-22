import Graft.Frame

/-!
# Row coloring for two adjoining orders

The slot incidences form a regular bipartite multigraph. Its edge colors give
the required rows.
-/

namespace Graft.Layout

open Finset
open scoped Classical

noncomputable section

variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E]

private abbrev SideSlot (D : Layout I E) (s : Bool) :=
  {p : I × Bool // D.side p.1 = s}

private abbrev Vertex (D : Layout I E) (s : Bool) := SideSlot D s ⊕ Bool

private def slotColor (D : Layout I E) (i : I) (c : Bool) : Bool :=
  if D.last i then D.arm i else if c then !D.arm i else D.arm i

private def color (D : Layout I E) (s : Bool) : Vertex D s → Bool
  | .inl p => slotColor D p.1.1 p.1.2
  | .inr t => !t

private def incident (D : Layout I E) (s : Bool) (v : Vertex D s) (e : E) : Prop :=
  match v with
  | .inl p => D.slot p.1.1 p.1.2 e
  | .inr t => D.across s t e

omit [Fintype I] [Fintype E] in
private lemma slot_inc {D : Layout I E} {i : I} {c : Bool} {e : E}
    (h : D.slot i c e) : D.inc i e := by
  unfold slot at h
  split at h
  · rcases h with h | h
    · exact .inl (congrArg (fun p => p.1) h)
    · exact .inr (congrArg (fun p => p.1) h)
  · split at h
    · exact .inl h.1
    · exact h.1

omit [Fintype I] [Fintype E] in
private lemma unique_slot (D : Layout I E) (i : I) (e : E) (hi : D.inc i e) :
    ∃! c, D.slot i c e := by
  by_cases hl : D.last i
  · rcases hi with ha | hb
    · refine ⟨(D.a e).2, ?_, ?_⟩
      · simp [slot, hl, port, Prod.ext_iff, ha]
      · intro c hc
        simp only [slot, hl, if_pos, port] at hc
        rcases hc with hca | hcb
        · exact (congrArg (fun p => p.2) hca).symm
        · have heq : (D.a e).1 = (D.b e).1 := ha.trans (congrArg (fun p => p.1) hcb).symm
          exact False.elim ((ne_of_lt (D.lt e)) heq)
    · refine ⟨(D.b e).2, ?_, ?_⟩
      · simp [slot, hl, port, Prod.ext_iff, hb]
      · intro c hc
        simp only [slot, hl, if_pos, port] at hc
        rcases hc with hca | hcb
        · have heq : (D.a e).1 = (D.b e).1 :=
            (congrArg (fun p => p.1) hca).trans hb.symm
          exact False.elim ((ne_of_lt (D.lt e)) heq)
        · exact (congrArg (fun p => p.2) hcb).symm
  · by_cases ho : D.out i e
    · refine ⟨true, by simp [slot, hl, ho], ?_⟩
      intro c hc
      cases c <;> simp_all [slot, hl, ho]
    · refine ⟨false, by simp [slot, hl, ho, hi], ?_⟩
      intro c hc
      cases c <;> simp_all [slot, hl, ho]

omit [Fintype I] [Fintype E] in
private lemma slot_color_eq {D : Layout I E} {i : I} {c : Bool} {e : E}
    (h : D.slot i c e) :
    slotColor D i c = if D.out i e then !D.arm i else D.arm i := by
  by_cases ho : D.out i e
  · have hn : ¬ D.last i := by
      rintro hl
      exact hl ⟨(D.b e).1, ho.2, ho.1 ▸ D.lt e⟩
    cases c <;> simp_all [slot, slotColor, hn, ho]
  · by_cases hl : D.last i
    · simp [slotColor, hl, ho]
    · cases c <;> simp_all [slot, slotColor, hl, ho]

omit [Fintype I] [Fintype E] in
private lemma incident_touches {D : Layout I E} {s : Bool} {v : Vertex D s} {e : E}
    (h : incident D s v e) : D.touches s e := by
  rcases v with p | t
  · have hi := slot_inc h
    rcases hi with hi | hi
    · exact .inl (hi.symm ▸ p.2)
    · exact .inr (hi.symm ▸ p.2)
  · rcases h with h | h
    · exact .inl h.1
    · exact .inr h.1

omit [Fintype I] [Fintype E] in
private lemma incident_pair (D : Layout I E) (s : Bool) (e : E) (he : D.touches s e) :
    ∃ v w : Vertex D s,
      v ≠ w ∧ incident D s v e ∧ incident D s w e ∧
      (∀ u, incident D s u e ↔ u = v ∨ u = w) ∧ color D s v ≠ color D s w := by
  let ia := (D.a e).1
  let ib := (D.b e).1
  have hiab : ia ≠ ib := ne_of_lt (D.lt e)
  by_cases ha : D.side ia = s
  · obtain ⟨ca, hca, hca_unique⟩ := unique_slot D ia e (.inl rfl)
    let va : Vertex D s := .inl ⟨(ia, ca), ha⟩
    by_cases hb : D.side ib = s
    · obtain ⟨cb, hcb, hcb_unique⟩ := unique_slot D ib e (.inr rfl)
      let vb : Vertex D s := .inl ⟨(ib, cb), hb⟩
      refine ⟨va, vb, ?_, hca, hcb, ?_, ?_⟩
      · intro hv
        exact hiab (congrArg (fun v => v.elim (fun p => p.1.1) fun _ => ia) hv)
      · intro u
        rcases u with p | t
        · constructor
          · intro hu
            rcases slot_inc hu with hua | hub
            · left
              have hp : p = ⟨(ia, ca), ha⟩ := by
                apply Subtype.ext
                apply Prod.ext
                · simpa [ia] using hua.symm
                · have hs : D.slot ia p.1.2 e := by
                    rw [show ia = p.1.1 by simpa [ia] using hua]
                    exact hu
                  exact hca_unique p.1.2 hs
              simpa [va] using congrArg (Sum.inl : SideSlot D s → Vertex D s) hp
            · right
              have hp : p = ⟨(ib, cb), hb⟩ := by
                apply Subtype.ext
                apply Prod.ext
                · simpa [ib] using hub.symm
                · have hs : D.slot ib p.1.2 e := by
                    rw [show ib = p.1.1 by simpa [ib] using hub]
                    exact hu
                  exact hcb_unique p.1.2 hs
              simpa [vb] using congrArg (Sum.inl : SideSlot D s → Vertex D s) hp
          · rintro (hu | hu)
            · have hp : p = ⟨(ia, ca), ha⟩ := by simpa [va] using hu
              subst p
              exact hca
            · have hp : p = ⟨(ib, cb), hb⟩ := by simpa [vb] using hu
              subst p
              exact hcb
        · constructor
          · intro hu
            rcases hu with hu | hu
            · exact False.elim (hu.2.2 hb)
            · exact False.elim (hu.2.2 ha)
          · rintro (h | h) <;> contradiction
      · have hoa : D.out ia e ↔ D.same ia ib := by simp [out, ia, ib]
        have hob : ¬ D.out ib e := by
          intro h
          exact hiab (by simpa [ia, ib] using h.1)
        rw [color, color, slot_color_eq hca, slot_color_eq hcb]
        by_cases hs : D.same ia ib
        · rw [if_pos (hoa.mpr hs), if_neg hob]
          have hn : (!D.arm ia) ≠ D.arm ia := by cases D.arm ia <;> decide
          exact fun h => hn (h.trans hs.2.symm)
        · rw [if_neg (fun h => hs (hoa.mp h)), if_neg hob]
          have harms : D.arm ia ≠ D.arm ib := fun h => hs ⟨ha.trans hb.symm, h⟩
          cases hia : D.arm ia <;> cases hib : D.arm ib <;> simp_all
    · let vd : Vertex D s := .inr (D.arm ia)
      refine ⟨va, vd, by simp [va, vd], hca, ?_, ?_, ?_⟩
      · exact .inl ⟨ha, rfl, hb⟩
      · intro u
        rcases u with p | t
        · constructor
          · intro hu
            rcases slot_inc hu with hua | hub
            · left
              have hp : p = ⟨(ia, ca), ha⟩ := by
                apply Subtype.ext
                apply Prod.ext
                · simpa [ia] using hua.symm
                · have hs : D.slot ia p.1.2 e := by
                    rw [show ia = p.1.1 by simpa [ia] using hua]
                    exact hu
                  exact hca_unique p.1.2 hs
              simpa [va] using congrArg (Sum.inl : SideSlot D s → Vertex D s) hp
            · apply False.elim
              apply hb
              calc
                D.side ib = D.side p.1.1 := congrArg D.side (by simpa [ib] using hub)
                _ = s := p.2
          · rintro (hu | hu)
            · have hp : p = ⟨(ia, ca), ha⟩ := by simpa [va] using hu
              subst p
              exact hca
            · contradiction
        · constructor
          · intro hu
            right
            rcases hu with hu | hu
            · have ht : t = D.arm ia := hu.2.1.symm
              simpa [vd] using congrArg (Sum.inr : Bool → Vertex D s) ht
            · exact False.elim (hb hu.1)
          · rintro (h | hu)
            · contradiction
            · have ht : t = D.arm ia := by simpa [vd] using hu
              subst t
              exact .inl ⟨ha, rfl, hb⟩
      · have hoa : ¬ D.out ia e := by
          intro ho
          apply hb
          calc
            D.side ib = D.side ia := ho.2.1.symm
            _ = s := ha
        rw [color, color, slot_color_eq hca, if_neg hoa]
        cases D.arm ia <;> decide
  · have hb : D.side ib = s := he.resolve_left ha
    obtain ⟨cb, hcb, hcb_unique⟩ := unique_slot D ib e (.inr rfl)
    let vb : Vertex D s := .inl ⟨(ib, cb), hb⟩
    let vd : Vertex D s := .inr (D.arm ib)
    refine ⟨vb, vd, by simp [vb, vd], hcb, ?_, ?_, ?_⟩
    · exact .inr ⟨hb, rfl, ha⟩
    · intro u
      rcases u with p | t
      · constructor
        · intro hu
          rcases slot_inc hu with hua | hub
          · apply False.elim
            apply ha
            calc
              D.side ia = D.side p.1.1 := congrArg D.side (by simpa [ia] using hua)
              _ = s := p.2
          · left
            have hp : p = ⟨(ib, cb), hb⟩ := by
              apply Subtype.ext
              apply Prod.ext
              · simpa [ib] using hub.symm
              · have hs : D.slot ib p.1.2 e := by
                  rw [show ib = p.1.1 by simpa [ib] using hub]
                  exact hu
                exact hcb_unique p.1.2 hs
            simpa [vb] using congrArg (Sum.inl : SideSlot D s → Vertex D s) hp
        · rintro (hu | hu)
          · have hp : p = ⟨(ib, cb), hb⟩ := by simpa [vb] using hu
            subst p
            exact hcb
          · contradiction
      · constructor
        · intro hu
          right
          rcases hu with hu | hu
          · exact False.elim (ha hu.1)
          · have ht : t = D.arm ib := hu.2.1.symm
            simpa [vd] using congrArg (Sum.inr : Bool → Vertex D s) ht
        · rintro (h | hu)
          · contradiction
          · have ht : t = D.arm ib := by simpa [vd] using hu
            subst t
            exact .inr ⟨hb, rfl, ha⟩
    · have hob : ¬ D.out ib e := fun ho => hiab (by simpa [ia, ib] using ho.1)
      rw [color, color, slot_color_eq hcb, if_neg hob]
      cases D.arm ib <;> decide

omit [Fintype I] [Fintype E] in
private lemma unique_color_incident (D : Layout I E) (s : Bool) (e : E)
    (he : D.touches s e) (z : Bool) :
    ∃! v : Vertex D s, incident D s v e ∧ color D s v = z := by
  obtain ⟨v, w, hvw, hv, hw, hall, hc⟩ := incident_pair D s e he
  by_cases hz : color D s v = z
  · refine ⟨v, ⟨hv, hz⟩, ?_⟩
    intro u hu
    rcases (hall u).mp hu.1 with rfl | rfl
    · rfl
    · exact False.elim (hc (hz.trans hu.2.symm))
  · have hwz : color D s w = z := by
      cases hcv : color D s v <;> cases hcw : color D s w <;> cases z <;> simp_all
    refine ⟨w, ⟨hw, hwz⟩, ?_⟩
    intro u hu
    rcases (hall u).mp hu.1 with rfl | rfl
    · exact False.elim (hz hu.2)
    · rfl

omit [Fintype I] in
private lemma slot_card (D : Layout I E) {q : ℕ} (h : D.Counts q) (i : I) (c : Bool) :
    (univ.filter (D.slot i c)).card = q := by
  by_cases hl : D.last i
  · have hslot : D.slot i c = D.port (i, c) := by
      funext e
      simp [Graft.Layout.slot, hl]
    rw [hslot]
    exact h.ports (i, c)
  · cases c
    · have hout : univ.filter (D.out i) ⊆ univ.filter (D.inc i) := by
        intro e he
        exact mem_filter.mpr ⟨mem_univ _, .inl (mem_filter.mp he).2.1⟩
      have hset : univ.filter (D.slot i false) =
          univ.filter (D.inc i) \ univ.filter (D.out i) := by
        ext e
        simp [slot, hl]
      rw [hset, card_sdiff hout, D.port_count, h.ports, h.ports, h.later i hl]
      omega
    · have hslot : D.slot i true = D.out i := by
        funext e
        simp [Graft.Layout.slot, hl]
      rw [hslot]
      exact h.later i hl

omit [Fintype I] in
private lemma vertex_degree (D : Layout I E) {q : ℕ} (h : D.Counts q) (s : Bool)
    (v : Vertex D s) : (univ.filter fun e => incident D s v e).card = q := by
  rcases v with p | t
  · exact slot_card D h p.1.1 p.1.2
  · exact h.cross s t

private abbrev Touch (D : Layout I E) (s : Bool) := {e : E // D.touches s e}

private abbrev ColorVertex (D : Layout I E) (s z : Bool) :=
  {v : Vertex D s // color D s v = z}

private def endpoint (D : Layout I E) (s z : Bool) (e : Touch D s) :
    ColorVertex D s z :=
  ⟨Classical.choose (unique_color_incident D s e.1 e.2 z),
    (Classical.choose_spec (unique_color_incident D s e.1 e.2 z)).1.2⟩

omit [Fintype I] [Fintype E] in
private lemma endpoint_incident (D : Layout I E) (s z : Bool) (e : Touch D s) :
    incident D s (endpoint D s z e).1 e.1 :=
  (Classical.choose_spec (unique_color_incident D s e.1 e.2 z)).1.1

omit [Fintype I] [Fintype E] in
private lemma endpoint_eq_iff (D : Layout I E) (s z : Bool) (e : Touch D s)
    (v : ColorVertex D s z) : endpoint D s z e = v ↔ incident D s v.1 e.1 := by
  constructor
  · intro he
    rw [← he]
    exact endpoint_incident D s z e
  · intro he
    apply Subtype.ext
    exact ((Classical.choose_spec (unique_color_incident D s e.1 e.2 z)).2 v.1
      ⟨he, v.2⟩).symm

omit [Fintype I] in
private lemma endpoint_fibers (D : Layout I E) {q : ℕ} (h : D.Counts q) (s z : Bool)
    (v : ColorVertex D s z) :
    (univ.filter fun e => endpoint D s z e = v).card = q := by
  calc
    _ = (univ.filter fun e : E => incident D s v.1 e).card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, (endpoint_eq_iff D s z e v).mp (mem_filter.mp he).2⟩
      · intro e _ f _ hef
        exact Subtype.ext hef
      · intro e he
        have hi : incident D s v.1 e := (mem_filter.mp he).2
        let et : Touch D s := ⟨e, incident_touches hi⟩
        refine ⟨et, mem_filter.mpr ⟨mem_univ _, (endpoint_eq_iff D s z et v).mpr hi⟩, rfl⟩
    _ = q := vertex_degree D h s v.1

/-- The contacts on one side give one edge at each slot in each row. -/
theorem coloring {I E : Type} [Fintype I] [LinearOrder I] [Fintype E]
    (D : Layout I E) {q : ℕ} (h : D.Counts q) (s : Bool) :
    ∃ X : Fin q → Finset E,
      (∀ r, D.Pick s (X r)) ∧ ∀ e, D.touches s e → ∃! r, e ∈ X r := by
  obtain ⟨c, hcFalse, hcTrue⟩ := CutParityLaw.regular_coloring q
    (endpoint D s false) (endpoint D s true)
    (endpoint_fibers D h s false) (endpoint_fibers D h s true)
  let X : Fin q → Finset E := fun r =>
    (univ.filter fun e : Touch D s => c e = r).image Subtype.val
  have hX (r : Fin q) (e : E) : e ∈ X r ↔ ∃ he : D.touches s e, c ⟨e, he⟩ = r := by
    constructor
    · intro he
      obtain ⟨et, het, hval⟩ := mem_image.mp he
      subst e
      exact ⟨et.2, (mem_filter.mp het).2⟩
    · rintro ⟨he, hc⟩
      exact mem_image.mpr ⟨⟨e, he⟩, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
  have hrowColor (z : Bool) (v : ColorVertex D s z)
      (hm : ∀ r, ∃! e : Touch D s, endpoint D s z e = v ∧ c e = r)
      (r : Fin q) : ∃! e : E, incident D s v.1 e ∧ e ∈ X r := by
    obtain ⟨et, ⟨het, hcet⟩, huet⟩ := hm r
    refine ⟨et.1, ⟨(endpoint_eq_iff D s z et v).mp het, hX r et.1 |>.mpr ⟨et.2, hcet⟩⟩, ?_⟩
    intro e he
    obtain ⟨heTouch, hce⟩ := (hX r e).mp he.2
    let et' : Touch D s := ⟨e, heTouch⟩
    have heq : et' = et := huet et' ⟨(endpoint_eq_iff D s z et' v).mpr he.1, hce⟩
    exact congrArg Subtype.val heq
  have hrow (v : Vertex D s) (r : Fin q) :
      ∃! e : E, incident D s v e ∧ e ∈ X r := by
    cases hz : color D s v
    · let vz : ColorVertex D s false := ⟨v, hz⟩
      exact hrowColor false vz (hcFalse vz) r
    · let vz : ColorVertex D s true := ⟨v, hz⟩
      exact hrowColor true vz (hcTrue vz) r
  refine ⟨X, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨het, _⟩ := (hX r e).mp he
      exact het
    · intro i hi t
      let v : Vertex D s := .inl ⟨(i, t), hi⟩
      obtain ⟨e, he, hue⟩ := hrow v r
      have hset : (X r).filter (D.slot i t) = {e} := by
        ext f
        simp only [mem_filter, mem_singleton]
        constructor
        · intro hf
          exact hue f ⟨hf.2, hf.1⟩
        · intro hf
          subst f
          exact ⟨he.2, he.1⟩
      rw [hset, card_singleton]
    · intro t
      let v : Vertex D s := .inr t
      obtain ⟨e, he, hue⟩ := hrow v r
      have hset : (X r).filter (D.across s t) = {e} := by
        ext f
        simp only [mem_filter, mem_singleton]
        constructor
        · intro hf
          exact hue f ⟨hf.2, hf.1⟩
        · intro hf
          subst f
          exact ⟨he.2, he.1⟩
      rw [hset, card_singleton]
  · intro e he
    let et : Touch D s := ⟨e, he⟩
    refine ⟨c et, (hX (c et) e).mpr ⟨he, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨he', hc'⟩ := (hX r e).mp hr
    calc
      r = c ⟨e, he'⟩ := hc'.symm
      _ = c et := congrArg c (Subtype.ext rfl)

#print axioms coloring

end

end Graft.Layout
