import SixPorts.Sides

namespace RailBridge.Trail.Ports

/-- A link is a matched pin that is not a stub. -/
abbrev Link {V : Type} (G : Ports V) : Type := {p : Pin V // G.rev p ≠ p}

/-- The other end of a link. -/
def mate {V : Type} (G : Ports V) (p : G.Link) : G.Link :=
  ⟨G.rev p.1, fun e => p.2 (G.rev.injective e)⟩

@[simp] theorem mate_val {V : Type} (G : Ports V) (p : G.Link) :
    (G.mate p).1 = G.rev p.1 := rfl

@[simp] theorem mate_mate {V : Type} (G : Ports V) (p : G.Link) :
    G.mate (G.mate p) = p :=
  Subtype.ext (G.invol p.1)

/-- The map `mate` is an involution. -/
theorem mate_involutive {V : Type} (G : Ports V) : Function.Involutive G.mate :=
  G.mate_mate

/-- The sites of the split graph: the corners, and one center if `T` is not empty. -/
abbrev Site (V : Type) (T : Finset (Fin 6)) : Type :=
  (V × Bool) ⊕ Subtype (fun _ : Unit => T.Nonempty)

/-- The darts of the split graph.

The first summand contains the links. The second summand contains the vertical darts: the dart
`(v, b)` goes out of the corner `(v, b)`. The third summand contains the spoke darts of the
stubs in `T`: the bit `false` is the end at the corner and the bit `true` is the end at the
center. -/
abbrev Dart {V : Type} (G : Ports V) (T : Finset (Fin 6)) : Type :=
  G.Link ⊕ ((V × Bool) ⊕ (↥T × Bool))

/-- The site that a dart goes out of. -/
def site {V : Type} (G : Ports V) (T : Finset (Fin 6)) : Dart G T → Site V T
  | Sum.inl p => Sum.inl (corner p.1)
  | Sum.inr (Sum.inl c) => Sum.inl c
  | Sum.inr (Sum.inr (t, false)) => Sum.inl (corner (G.stub t.1))
  | Sum.inr (Sum.inr (t, true)) => Sum.inr ⟨(), ⟨t.1, t.2⟩⟩

/-- The reverse of a dart: the mate of a link, or the same edge with the opposite bit. -/
def revD {V : Type} (G : Ports V) (T : Finset (Fin 6)) : Dart G T → Dart G T
  | Sum.inl p => Sum.inl (G.mate p)
  | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl (c.1, !c.2))
  | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr (s.1, !s.2))

@[simp] theorem site_link {V : Type} (G : Ports V) (T : Finset (Fin 6)) (p : G.Link) :
    site G T (Sum.inl p) = Sum.inl (corner p.1) := rfl

@[simp] theorem site_vert {V : Type} (G : Ports V) (T : Finset (Fin 6)) (c : V × Bool) :
    site G T (Sum.inr (Sum.inl c)) = Sum.inl c := rfl

@[simp] theorem site_spoke_corner {V : Type} (G : Ports V) (T : Finset (Fin 6)) (t : ↥T) :
    site G T (Sum.inr (Sum.inr (t, false))) = Sum.inl (corner (G.stub t.1)) := rfl

@[simp] theorem site_spoke_center {V : Type} (G : Ports V) (T : Finset (Fin 6)) (t : ↥T) :
    site G T (Sum.inr (Sum.inr (t, true))) = Sum.inr ⟨(), ⟨t.1, t.2⟩⟩ := rfl

@[simp] theorem revD_link {V : Type} (G : Ports V) (T : Finset (Fin 6)) (p : G.Link) :
    revD G T (Sum.inl p) = Sum.inl (G.mate p) := rfl

@[simp] theorem revD_vert {V : Type} (G : Ports V) (T : Finset (Fin 6)) (v : V) (b : Bool) :
    revD G T (Sum.inr (Sum.inl (v, b))) = Sum.inr (Sum.inl (v, !b)) := rfl

@[simp] theorem revD_spoke {V : Type} (G : Ports V) (T : Finset (Fin 6)) (t : ↥T) (b : Bool) :
    revD G T (Sum.inr (Sum.inr (t, b))) = Sum.inr (Sum.inr (t, !b)) := rfl

private theorem bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-- The reverse map of the split graph is an involution. -/
theorem revD_involutive {V : Type} (G : Ports V) (T : Finset (Fin 6)) :
    Function.Involutive (revD G T) := by
  rintro (p | ⟨v, b⟩ | ⟨t, b⟩)
  · exact congrArg (fun q => (Sum.inl q : Dart G T)) (G.mate_mate p)
  · cases b <;> exact rfl
  · cases b <;> exact rfl

/-- A dart of the split graph and its reverse go out of different sites. -/
theorem site_ne_site_revD {V : Type} [Fintype V] {G : Ports V} (h : G.Regular)
    (T : Finset (Fin 6)) (a : Dart G T) :
    site G T a ≠ site G T (revD G T a) := by
  rcases a with p | ⟨v, b⟩ | ⟨t, b⟩
  · intro e
    have e0 : (Sum.inl (corner p.1) : Site V T) = Sum.inl (corner (G.rev p.1)) := e
    have e1 : corner p.1 = corner (G.rev p.1) := Sum.inl.inj e0
    exact h.loopless p.1 p.2 (congrArg Prod.fst e1).symm
  · intro e
    have e0 : (Sum.inl (v, b) : Site V T) = Sum.inl (v, !b) := e
    have e1 : b = !b := congrArg Prod.snd (Sum.inl.inj e0)
    exact bool_ne_not b e1
  · cases b
    · intro e
      have e0 : (Sum.inl (corner (G.stub t.1)) : Site V T) = Sum.inr ⟨(), ⟨t.1, t.2⟩⟩ := e
      exact Sum.inl_ne_inr e0
    · intro e
      have e0 : (Sum.inr ⟨(), ⟨t.1, t.2⟩⟩ : Site V T) = Sum.inl (corner (G.stub t.1)) := e
      exact Sum.inr_ne_inl e0

end RailBridge.Trail.Ports

/-!
# The split graph has no bridge

For a site set given by `f`, the number of darts that go from a `true` site to a `false`
site is not one. The stub set `T` is empty or has three elements.
-/

namespace RailBridge.Trail.Ports

private theorem bool_ne_cases : ∀ s t : Bool, s ≠ t →
    (s = true ∧ t = false) ∨ (s = false ∧ t = true) := by decide

private theorem bool_eq_of_not : ∀ s t : Bool, ¬(s = true ∧ t = false) →
    ¬(t = true ∧ s = false) → s = t := by decide

private theorem bool_not_out : ∀ s t : Bool, s = t → ¬(s = true ∧ t = false) := by decide

/-- If no link goes from `true` to `false`, the two ends of each pin have the same value. -/
theorem link_eq {V : Type} {G : Ports V} {T : Finset (Fin 6)} (f : Site V T → Bool)
    (hlink : ∀ p : G.Link,
      ¬(f (G.site T (Sum.inl p)) = true ∧ f (G.site T (G.revD T (Sum.inl p))) = false))
    (p : Pin V) : f (Sum.inl (corner p)) = f (Sum.inl (corner (G.rev p))) := by
  by_cases hp : G.rev p = p
  · rw [hp]
  · refine bool_eq_of_not _ _ ?_ ?_
    · exact hlink ⟨p, hp⟩
    · intro hh
      refine hlink (G.mate ⟨p, hp⟩) ⟨hh.1, ?_⟩
      show f (Sum.inl (corner (G.rev (G.rev p)))) = false
      rw [G.invol p]
      exact hh.2

/-- If the two corners of each vertex agree, a pin that goes out of the vertex set is a
link, and its dart is the only dart from `true` to `false`. -/
theorem pin_out {V : Type} {G : Ports V} {T : Finset (Fin 6)} (f : Site V T → Bool)
    (a : G.Dart T)
    (hcorner : ∀ (v : V) (b : Bool), f (Sum.inl (v, b)) = f (Sum.inl (v, false)))
    (huniq : ∀ b : G.Dart T,
      f (G.site T b) = true ∧ f (G.site T (G.revD T b)) = false → b = a)
    (p : Pin V)
    (hp : f (Sum.inl (p.1, false)) = true ∧ f (Sum.inl ((G.rev p).1, false)) = false) :
    ∃ hne : G.rev p ≠ p, (Sum.inl ⟨p, hne⟩ : G.Dart T) = a := by
  have hne : G.rev p ≠ p := by
    intro e
    rw [e] at hp
    exact absurd (hp.1.symm.trans hp.2) (by decide)
  refine ⟨hne, huniq _ ⟨?_, ?_⟩⟩
  · show f (Sum.inl (p.1, p.2.1)) = true
    rw [hcorner p.1 p.2.1]
    exact hp.1
  · show f (Sum.inl ((G.rev p).1, (G.rev p).2.1)) = false
    rw [hcorner (G.rev p).1 (G.rev p).2.1]
    exact hp.2

/-- A stub set with zero or three elements does not have exactly one element. -/
theorem stub_card_contra {T : Finset (Fin 6)} (hT : T.card = 0 ∨ T.card = 3) (t0 : ↥T)
    (key : ∀ t : ↥T, t = t0) : False := by
  have hle : T.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    have ex := congrArg Subtype.val (key ⟨x, hx⟩)
    have ey := congrArg Subtype.val (key ⟨y, hy⟩)
    exact ex.trans ey.symm
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨t0.1, t0.2⟩
  rcases hT with h0 | h3 <;> omega

/-- A dart from `true` to `false` is not the only such dart. -/
theorem no_bridge_aux {V : Type} [Fintype V] [DecidableEq V] {G : Ports V} (h : G.Regular)
    (T : Finset (Fin 6)) (hT : T.card = 0 ∨ T.card = 3) (f : Site V T → Bool)
    (a : G.Dart T) (ha : f (G.site T a) = true ∧ f (G.site T (G.revD T a)) = false)
    (huniq : ∀ b : G.Dart T,
      f (G.site T b) = true ∧ f (G.site T (G.revD T b)) = false → b = a) : False := by
  by_cases hw : ∃ w : V, f (Sum.inl (w, false)) ≠ f (Sum.inl (w, true))
  · obtain ⟨w, hw⟩ := hw
    have hav : ∃ b : Bool, a = Sum.inr (Sum.inl (w, b)) := by
      rcases bool_ne_cases _ _ hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, (huniq (Sum.inr (Sum.inl (w, false))) ⟨h1, h2⟩).symm⟩
      · exact ⟨true, (huniq (Sum.inr (Sum.inl (w, true))) ⟨h2, h1⟩).symm⟩
    obtain ⟨b0, rfl⟩ := hav
    have hC := link_eq f (fun p hp => Sum.inl_ne_inr (huniq (Sum.inl p) hp))
    have hv : ∀ v, v ≠ w → f (Sum.inl (v, false)) = f (Sum.inl (v, true)) := by
      intro v hvw
      by_contra hne
      rcases bool_ne_cases _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e := huniq (Sum.inr (Sum.inl (v, false))) ⟨h1, h2⟩
        exact hvw (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj e)))
      · have e := huniq (Sum.inr (Sum.inl (v, true))) ⟨h2, h1⟩
        exact hvw (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj e)))
    exact hw (h.corner_const (fun c => f (Sum.inl c)) hC w hv (w, false) (w, true))
  · push_neg at hw
    have hcorner : ∀ (v : V) (b : Bool), f (Sum.inl (v, b)) = f (Sum.inl (v, false)) := by
      intro v b
      cases b
      · rfl
      · exact (hw v).symm
    by_cases hg : ∃ u v : V, f (Sum.inl (u, false)) ≠ f (Sum.inl (v, false))
    · have h3 := h.cuts (fun v => f (Sum.inl (v, false))) hg
      have h1 : (Finset.filter (fun p : Pin V => f (Sum.inl (p.1, false)) = true ∧
          f (Sum.inl ((G.rev p).1, false)) = false) Finset.univ).card ≤ 1 := by
        refine Finset.card_le_one.2 fun p hp q hq => ?_
        obtain ⟨_, e1⟩ := pin_out f a hcorner huniq p (Finset.mem_filter.1 hp).2
        obtain ⟨_, e2⟩ := pin_out f a hcorner huniq q (Finset.mem_filter.1 hq).2
        exact congrArg Subtype.val (Sum.inl.inj (e1.trans e2.symm))
      exact absurd (le_trans h3 h1) (by decide)
    · push_neg at hg
      have hall : ∀ c c' : V × Bool, f (Sum.inl c) = f (Sum.inl c') := by
        rintro ⟨u, b⟩ ⟨v, b'⟩
        rw [hcorner u b, hcorner v b']
        exact hg u v
      rcases a with p | c | ⟨t0, b0⟩
      · exact bool_not_out _ _ (hall (corner p.1) (corner (G.rev p.1))) ha
      · exact bool_not_out _ _ (hall c (c.1, !c.2)) ha
      · cases b0
        · exact stub_card_contra hT t0 fun t => congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj
            (huniq (Sum.inr (Sum.inr (t, false)))
              ⟨(hall (corner (G.stub t.1)) (corner (G.stub t0.1))).trans ha.1, ha.2⟩)))
        · exact stub_card_contra hT t0 fun t => congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj
            (huniq (Sum.inr (Sum.inr (t, true)))
              ⟨ha.1, (hall (corner (G.stub t.1)) (corner (G.stub t0.1))).trans ha.2⟩)))

/-- The number of darts from the `true` sites to the `false` sites is not one. -/
theorem no_bridge {V : Type} [Fintype V] [DecidableEq V] {G : Ports V} (h : G.Regular)
    (T : Finset (Fin 6)) (hT : T.card = 0 ∨ T.card = 3) (f : Site V T → Bool) :
    (Finset.univ.filter fun a : G.Dart T =>
      f (G.site T a) = true ∧ f (G.site T (G.revD T a)) = false).card ≠ 1 := by
  intro hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ b : G.Dart T,
      (f (G.site T b) = true ∧ f (G.site T (G.revD T b)) = false) ↔ b = a := by
    intro b
    have hb := Finset.ext_iff.1 ha b
    rw [Finset.mem_filter, Finset.mem_singleton] at hb
    exact ⟨fun hx => hb.1 ⟨Finset.mem_univ b, hx⟩, fun hx => (hb.2 hx).2⟩
  exact no_bridge_aux h T hT f a ((hmem a).2 rfl) fun b hb => (hmem b).1 hb

end RailBridge.Trail.Ports

#print axioms RailBridge.Trail.Ports.no_bridge
