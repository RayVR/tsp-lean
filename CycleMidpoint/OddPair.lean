import CycleMidpoint.Breaks

/-!
# A cut that obstructs a change on two odd cycles
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r : V} {a b z : ↥P} {U : Finset V}

/-- The choice of two odd cycles and their common vertex. -/
structure Selected (g : E → V × V) (r : V) {P : Finset (Finset E)}
    (a b : ↥P) (v : V) : Prop where
  best : Best g r P
  quartic : Quartic g
  loopless : ∀ e, (g e).1 ≠ (g e).2
  six : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card
  long : LongCycles g r
  ne : a ≠ b
  left : v ∈ vertices g a.val
  right : v ∈ vertices g b.val
  ao : a.val.card % 2 = 1
  bo : b.val.card % 2 = 1
  ar : r ∉ vertices g a.val
  br : r ∉ vertices g b.val
  stableA : Stable (meet g P) a
  stableB : Stable (meet g P) b
  pair : StablePair (meet g P) a b

theorem Selected.reverse (p : Selected g r a b v) : Selected g r b a v := by
  refine ⟨p.best, p.quartic, p.loopless, p.six, p.long, p.ne.symm, p.right, p.left,
    p.bo, p.ao, p.br, p.ar, p.stableB, p.stableA, ?_⟩
  intro z f h x hx y hy h₁ h₂ hdiff
  rw [insert_comm b a] at h hx hy
  obtain ⟨ax, bx, ay, by', h'⟩ := p.pair z f h x hx y hy h₁.symm h₂.symm hdiff
  refine ⟨bx, ax, by', ay, fun u hu => ?_⟩
  rcases h' u hu.symm with ha|hb|hc
  · exact .inr (.inl ha)
  · exact .inl hb
  · exact .inr (.inr hc)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem val_ne {d e : ↥P} (h : d ≠ e) : d.val ≠ e.val := fun q => h (Subtype.ext q)

theorem Selected.unique (p : Selected g r a b v) (hx : w ∈ vertices g a.val)
    (hy : w ∈ vertices g b.val) : w = v :=
  card_le_one.mp (p.best.odd_contacts a.prop b.prop (val_ne p.ne) p.ao p.bo)
    w (mem_inter.mpr ⟨hx,hy⟩) v (mem_inter.mpr ⟨p.left,p.right⟩)

theorem Selected.no_third (p : Selected g r a b v) (ha : z ≠ a) (hb : z ≠ b) :
    v ∉ vertices g z.val := fun hz =>
  (p.best.only_two p.quartic p.loopless a.prop b.prop z.prop (val_ne p.ne)
    p.left p.right hz).elim (val_ne ha) (val_ne hb)

/-- One matching on an odd circuit. Its complement has two edges at the common vertex. -/
structure Pattern (g : E → V × V) (C : Finset E) (v : V) (k : ℕ) (L : Finset E) : Prop where
  sub : L ⊆ C
  deg : ∀ x ∈ vertices g C, (L ∩ star g x).card = if x = v then k else 1

variable {k : ℕ} {L M : Finset E}

omit [Fintype V] in
theorem Pattern.zero (p : Pattern g C v k L) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : w ∉ vertices g C) : (L ∩ star g w).card = 0 := by
  rw [card_eq_zero, ← not_nonempty_iff_eq_empty, ← vertex_iff hl]
  exact fun h => hx (vertices_mono p.sub h)

theorem Pattern.complement (p : Pattern g C v k L) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : Circuit g C) : Pattern g C v (2 - k) (C \ L) := by
  refine ⟨sdiff_subset, fun x hx => ?_⟩
  have h := degree_union (show Disjoint L (C \ L) from disjoint_left.mpr fun _ he hg => (mem_sdiff.mp hg).2 he) g x
  rw [union_sdiff_of_subset p.sub, hc.degree hl hx, p.deg x hx] at h
  split_ifs at * <;> omega


theorem Circuit.pattern (c : Circuit g C) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : v ∈ vertices g C) (ho : C.card % 2 = 1) :
    ∃ L H, Disjoint L H ∧ L.Nonempty ∧ L ∪ H = C ∧
      Pattern g C v 0 L ∧ Pattern g C v 2 H := by
  obtain ⟨L, H, hd, hn, hu, hbal⟩ := odd_circuit_signs c hl hv (Nat.odd_iff.mpr ho)
  refine ⟨L, H, hd, hn, hu, ⟨hu ▸ subset_union_left, ?_⟩, ⟨hu ▸ subset_union_right, ?_⟩⟩ <;>
    intro x hx <;>
    have h := degree_union hd g x <;>
    rw [hu, c.degree hl hx, hbal x] at h
  · split_ifs at * <;> omega
  · rw [hbal x]
    split_ifs at * <;> omega


omit [Fintype V] [Fintype E] in
theorem Maximum.labels (h : Maximum g P) (f : V → Bool) :
    ∃ F : ↥P → Bool, ∀ d : ↥P,
      (∀ e ∈ d.val, f (g e).1 = f (g e).2) →
      ∀ x ∈ vertices g d.val, F d = f x := by
  have hv (d : ↥P) : (vertices g d.val).Nonempty := by
    obtain ⟨e,he⟩ := (h.circuit d.prop).ne
    exact ⟨_,(ends_mem he).1⟩
  choose u hu using hv
  exact ⟨fun d => f (u d), fun d hd _ hx => (h.circuit d.prop).constant f hd (hu d) hx⟩

omit [Fintype V] [DecidableEq E] in
theorem edge_flat {e : E} (h : e ∉ border g U) :
    decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) := by
  simp at h
  simp [h]


theorem Selected.partner (p : Selected g r a b v) {x : V}
    (hx : x ∈ vertices g a.val) (hne : x ≠ v) :
    ∃ u : ↥P, meet g P a u ∧ u ≠ b ∧ x ∈ vertices g u.val := by
  obtain ⟨X,hX,hn,hm⟩ := p.best.partner p.quartic p.loopless a.prop hx
  refine ⟨⟨X,hX⟩, ⟨fun h => hn (congrArg Subtype.val h), x, mem_inter.mpr ⟨hx, hm⟩⟩,
    ?_, hm⟩
  intro he
  exact hne (p.unique hx ((congrArg Subtype.val he : X = b.val) ▸ hm))

theorem Selected.off_edge (p : Selected g r a b v) {u : ↥P} (hua : u ≠ a) (hub : u ≠ b)
    {e : E} (he : e ∈ u.val) : e ∉ a.val ∪ b.val := by
  rw [mem_union]
  exact not_or.mpr ⟨disjoint_left.mp (p.best.separate u.prop a.prop (val_ne hua)) he,
    disjoint_left.mp (p.best.separate u.prop b.prop (val_ne hub)) he⟩


theorem Selected.common (p : Selected g r a b v) (f : V → Bool)
    (hc : ∀ e ∉ a.val ∪ b.val, f (g e).1 = f (g e).2)
    {x y : V} (hx : x ∈ vertices g a.val) (hy : y ∈ vertices g a.val)
    (hxe : x ≠ v) (hye : y ≠ v) : f x = f y := by
  obtain ⟨F, hF⟩ := p.best.labels f
  have hf (d : ↥P) (hda : d ≠ a) (hdb : d ≠ b) :=
    hF d (fun e he => hc e (p.off_edge hda hdb he))
  obtain ⟨s, hs, hsb, hxs⟩ := p.partner hx hxe
  obtain ⟨t, ht, htb, hyt⟩ := p.partner hy hye
  rw [← hf s hs.1.symm hsb x hxs, ← hf t ht.1.symm htb y hyt]
  apply p.stableA b F _ s t hs ht hsb htb
  intro u hu d hd hum
  simp only [mem_insert, mem_singleton, not_or] at hu hd
  obtain ⟨w, hw⟩ := hum.2
  exact (hf u hu.1 hu.2 w (mem_inter.mp hw).1).trans (hf d hd.1 hd.2 w (mem_inter.mp hw).2).symm


theorem Selected.has_split (p : Selected g r a b v)
    (h6 : 6 ≤ (border g U).card) : (border g U \ (a.val ∪ b.val)).Nonempty := by
  by_contra hn
  have hs := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
  let f := fun x => decide (x ∈ U)
  have hflat : ∀ e ∉ a.val ∪ b.val, f (g e).1 = f (g e).2 :=
    fun _ h => edge_flat (fun h' => h (hs h'))
  have hsub : border g U ⊆ star g v := by
    intro e he
    by_contra hne
    rw [star_iff p.loopless, not_or] at hne
    have heq : f (g e).1 = f (g e).2 := by
      rcases mem_union.mp (hs he) with ha|hb
      · exact p.common f hflat (ends_mem ha).1 (ends_mem ha).2 hne.1 hne.2
      · rw [union_comm] at hflat
        exact p.reverse.common f hflat (ends_mem hb).1 (ends_mem hb).2 hne.1 hne.2
    exact mem_border.mp he (by simpa [f] using heq)
  have hlt := card_le_card hsub
  rw [p.quartic.degree] at hlt
  omega


/-- An insufficient cut must split one other cycle. The doubled edges cannot cross. -/
theorem Selected.split (p : Selected g r a b v) (h6 : 6 ≤ (border g U).card)
    (h : (border g U \ (a.val ∪ b.val)).card + 2 * (L ∩ border g U).card ≤ 2) :
    ∃ z : ↥P, z ≠ a ∧ z ≠ b ∧ border g U \ (a.val ∪ b.val) ⊆ z.val ∧
      (border g U \ (a.val ∪ b.val)).card = 2 ∧ Disjoint L (border g U) := by
  obtain ⟨e,he⟩ := p.has_split h6
  obtain ⟨heU,heN⟩ := mem_sdiff.mp he
  have hcov : e ∈ P.biUnion id := by
    rw [p.best.cover (quartic_even p.quartic)]
    exact mem_univ _
  obtain ⟨X,hX,heX⟩ := mem_biUnion.mp hcov
  let z : ↥P := ⟨X,hX⟩
  have ha : z ≠ a := fun h => heN (mem_union_left _ ((congrArg Subtype.val h) ▸
    (show e ∈ z.val from heX)))
  have hb : z ≠ b := fun h => heN (mem_union_right _ ((congrArg Subtype.val h) ▸
    (show e ∈ z.val from heX)))
  have hsub : z.val ∩ border g U ⊆ border g U \ (a.val ∪ b.val) :=
    fun _ hg => mem_sdiff.mpr ⟨(mem_inter.mp hg).2, p.off_edge ha hb (mem_inter.mp hg).1⟩
  have htwo := split_crossings_two (p.best.circuit z.prop) (U := U)
    ⟨e, mem_inter.mpr ⟨heX,heU⟩⟩
  have hle := card_le_card hsub
  have heq := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨z, ha, hb, heq ▸ inter_subset_left, by omega,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

end CycleMidpoint
