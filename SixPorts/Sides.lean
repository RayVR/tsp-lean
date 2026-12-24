import SixPorts.Linear

namespace RailBridge.Trail.Ports

variable {V : Type}

/-- The regularity conditions on a pin matching with six stubs. -/
structure Regular [Fintype V] (G : Ports V) : Prop where
  /-- The six stubs are at six different vertices. -/
  distinct : Function.Injective (fun i => (G.stub i).1)
  /-- A matched pin that is not a stub goes to a different vertex. -/
  loopless : ∀ p : Pin V, G.rev p ≠ p → (G.rev p).1 ≠ p.1
  /-- Each proper vertex set has a minimum of three pins that go out of it. -/
  cuts : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
    3 ≤ (Finset.filter (fun p : Pin V => f p.1 = true ∧ f (G.rev p).1 = false)
      Finset.univ).card

/-- The corner of a pin is its vertex and its pair flag. -/
def corner (p : Pin V) : V × Bool := (p.1, p.2.1)

private theorem bool_false_or_true (s : Bool) : s = false ∨ s = true := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Each corner has a pin that is not a stub. -/
theorem Regular.exists_nonfixed [Fintype V] {G : Ports V} (h : G.Regular) (c : V × Bool) :
    ∃ p : Pin V, corner p = c ∧ G.rev p ≠ p := by
  obtain ⟨v, b⟩ := c
  by_contra hne
  have h0 : G.rev (v, b, false) = (v, b, false) := by
    by_contra k0
    exact hne ⟨(v, b, false), rfl, k0⟩
  have h1 : G.rev (v, b, true) = (v, b, true) := by
    by_contra k1
    exact hne ⟨(v, b, true), rfl, k1⟩
  obtain ⟨i, hi⟩ := (G.fixed _).1 h0
  obtain ⟨j, hj⟩ := (G.fixed _).1 h1
  have hfst : (G.stub i).1 = (G.stub j).1 :=
    (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
  have hij : i = j := h.distinct hfst
  subst hij
  have hpins : ((v, b, false) : Pin V) = (v, b, true) := hi.symm.trans hj
  have hft : false = true := congrArg (fun p : Pin V => p.2.2) hpins
  exact Bool.noConfusion hft

/-- The two corners of the special vertex cannot have different colors.

The corner `(w, b)` is the corner with the color `true`. The hypothesis `hu` says that it is
the only corner of `w` with that color. -/
theorem Regular.split_false [Fintype V] [DecidableEq V] {G : Ports V} (h : G.Regular)
    (C : V × Bool → Bool)
    (hC : ∀ p : Pin V, C (corner p) = C (corner (G.rev p)))
    (w : V) (hw : ∀ v, v ≠ w → C (v, false) = C (v, true))
    (b : Bool) (hb : C (w, b) = true) (hu : ∀ c, C (w, c) = true → c = b) : False := by
  -- A corner at a vertex other than `w` has the color of the `false` corner.
  have hcor : ∀ p : Pin V, p.1 ≠ w → C (corner p) = C (p.1, false) := by
    intro p hp
    obtain ⟨v, c, s⟩ := p
    cases c
    · exact rfl
    · exact (hw v hp).symm
  -- The `true` corner at `w` has a neighbor at a different vertex.
  obtain ⟨p0, hp0, hne0⟩ := h.exists_nonfixed (w, b)
  have hp0w : p0.1 = w := congrArg Prod.fst hp0
  have hq0 : (G.rev p0).1 ≠ w := fun e => h.loopless p0 hne0 (e.trans hp0w.symm)
  have hcq0 : C (corner (G.rev p0)) = true := (hC p0).symm.trans ((congrArg C hp0).trans hb)
  -- The vertex set: `w` is out, each other vertex has the color of its corners.
  obtain ⟨f, hf⟩ : ∃ f : V → Bool, ∀ v, f v = if v = w then false else C (v, false) :=
    ⟨fun v => if v = w then false else C (v, false), fun _ => rfl⟩
  have hfw : f w = false := (hf w).trans (if_pos rfl)
  have hfn : ∀ v, v ≠ w → f v = C (v, false) := fun v hvw => (hf v).trans (if_neg hvw)
  have hfu : f (G.rev p0).1 = true :=
    (hfn _ hq0).trans ((hcor (G.rev p0) hq0).symm.trans hcq0)
  have hnonconst : f (G.rev p0).1 ≠ f w :=
    fun e => Bool.noConfusion (hfw.symm.trans (e.symm.trans hfu))
  have hcut := h.cuts f ⟨(G.rev p0).1, w, hnonconst⟩
  -- Each pin that goes out of the set is matched to a pin of the `true` corner at `w`.
  have hsub : Finset.filter (fun p : Pin V => f p.1 = true ∧ f (G.rev p).1 = false)
      Finset.univ ⊆ ({G.rev (w, b, false), G.rev (w, b, true)} : Finset (Pin V)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.1 hp).2
    have hpw : p.1 ≠ w :=
      fun e => Bool.noConfusion (hfw.symm.trans ((congrArg f e).symm.trans hp1))
    have hcp : C (corner p) = true := (hcor p hpw).trans ((hfn p.1 hpw).symm.trans hp1)
    have hcq : C (corner (G.rev p)) = true := (hC p).symm.trans hcp
    have hqw : (G.rev p).1 = w := by
      by_contra hqw
      exact Bool.noConfusion
        (((hfn (G.rev p).1 hqw).symm.trans hp2).symm.trans
          ((hcor (G.rev p) hqw).symm.trans hcq))
    have hkey : C (w, (G.rev p).2.1) = true := by
      rw [← hqw]
      exact hcq
    have hqb : (G.rev p).2.1 = b := hu (G.rev p).2.1 hkey
    have hq : G.rev p = (w, b, (G.rev p).2.2) := Prod.ext hqw (Prod.ext hqb rfl)
    have hrr : G.rev (G.rev p) = G.rev (w, b, (G.rev p).2.2) :=
      congrArg (fun q : Pin V => G.rev q) hq
    have hpp : p = G.rev (w, b, (G.rev p).2.2) := (G.invol p).symm.trans hrr
    rcases bool_false_or_true (G.rev p).2.2 with e | e
    · exact Finset.mem_insert.2 (Or.inl
        (hpp.trans (congrArg (fun s : Bool => G.rev ((w, b, s) : Pin V)) e)))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
        (hpp.trans (congrArg (fun s : Bool => G.rev ((w, b, s) : Pin V)) e))))
  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
  exact absurd (hcut.trans hle) (by decide)

/-- A corner coloring is constant if matched pins have equal corner colors and the two corners
of each vertex, with one possible exception `w`, have equal colors. -/
theorem Regular.corner_const [Fintype V] [DecidableEq V] {G : Ports V} (h : G.Regular)
    (C : V × Bool → Bool)
    (hC : ∀ p : Pin V, C (corner p) = C (corner (G.rev p)))
    (w : V) (hw : ∀ v, v ≠ w → C (v, false) = C (v, true)) (c d : V × Bool) :
    C c = C d := by
  -- The two corners of `w` have equal colors.
  have hww : C (w, false) = C (w, true) := by
    by_contra hne
    rcases bool_false_or_true (C (w, false)) with h0 | h0
    · rcases bool_false_or_true (C (w, true)) with h1 | h1
      · exact hne (h0.trans h1.symm)
      · refine Regular.split_false h C hC w hw true h1 (fun x hx => ?_)
        cases x
        · exact Bool.noConfusion (h0.symm.trans hx)
        · rfl
    · rcases bool_false_or_true (C (w, true)) with h1 | h1
      · refine Regular.split_false h C hC w hw false h0 (fun x hx => ?_)
        cases x
        · rfl
        · exact Bool.noConfusion (h1.symm.trans hx)
      · exact hne (h0.trans h1.symm)
  have hvert : ∀ v, C (v, false) = C (v, true) := by
    intro v
    by_cases e : v = w
    · subst e
      exact hww
    · exact hw v e
  have hall : ∀ x : V × Bool, C x = C (x.1, false) := by
    rintro ⟨v, s⟩
    cases s
    · exact rfl
    · exact (hvert v).symm
  have hcor : ∀ p : Pin V, C (corner p) = C (p.1, false) := fun p => hall (corner p)
  -- The color of a vertex is a vertex set without a pin that goes out of it.
  have hconst : ∀ u v, C (u, false) = C (v, false) := by
    intro u v
    by_contra hne
    obtain ⟨f, hf⟩ : ∃ f : V → Bool, ∀ x, f x = C (x, false) :=
      ⟨fun x => C (x, false), fun _ => rfl⟩
    have hnonconst : f u ≠ f v := fun e => hne ((hf u).symm.trans (e.trans (hf v)))
    have hcut := h.cuts f ⟨u, v, hnonconst⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcut)
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.1 hp).2
    have hA : C (corner p) = true := (hcor p).trans ((hf p.1).symm.trans hp1)
    have hB : C (corner (G.rev p)) = false :=
      (hcor (G.rev p)).trans ((hf (G.rev p).1).symm.trans hp2)
    exact Bool.noConfusion (hB.symm.trans ((hC p).symm.trans hA))
  exact (hall c).trans ((hconst c.1 d.1).trans (hall d).symm)

#print axioms Regular.exists_nonfixed
#print axioms Regular.corner_const

end RailBridge.Trail.Ports

namespace RailBridge.Trail.Ports

variable {V : Type} (G : Ports V)

private theorem two_cancel : (2 : ZMod 2) = 0 := by decide

/-- A slot permutation that keeps `(false, false)`. The tag `none` gives the identity,
`some false` swaps `(false, true)` with `(true, false)`, and `some true` swaps
`(false, true)` with `(true, true)`. -/
def turnSlot : Option Bool → Bool × Bool → Bool × Bool
  | none, s => s
  | some false, (false, true) => (true, false)
  | some false, (true, false) => (false, true)
  | some true, (false, true) => (true, true)
  | some true, (true, true) => (false, true)
  | some _, s => s

theorem turnSlot_turnSlot (k : Option Bool) (s : Bool × Bool) :
    turnSlot k (turnSlot k s) = s := by
  rcases k with _ | (_ | _) <;> rcases s with ⟨_ | _, _ | _⟩ <;> rfl

/-- A slot permutation does not change the sum on the four slots. -/
theorem turnSlot_sum (k : Option Bool) (g : Bool × Bool → ZMod 2) :
    g (turnSlot k (false, false)) + g (turnSlot k (false, true)) +
        g (turnSlot k (true, false)) + g (turnSlot k (true, true)) =
      g (false, false) + g (false, true) + g (true, false) + g (true, true) := by
  rcases k with _ | (_ | _)
  · rfl
  · show g (false, false) + g (true, false) + g (false, true) + g (true, true) = _
    ring
  · show g (false, false) + g (true, true) + g (true, false) + g (false, true) = _
    ring

/-- The pin permutation that applies the slot permutation with tag `m v` at each vertex `v`. -/
def turnPin (m : V → Option Bool) (p : Pin V) : Pin V := (p.1, turnSlot (m p.1) p.2)

theorem turnPin_turnPin (m : V → Option Bool) (p : Pin V) : turnPin m (turnPin m p) = p :=
  congrArg (Prod.mk p.1) (turnSlot_turnSlot (m p.1) p.2)

theorem turnPin_injective (m : V → Option Bool) : Function.Injective (turnPin m) := by
  intro p q h
  have h2 := congrArg (turnPin m) h
  rwa [turnPin_turnPin, turnPin_turnPin] at h2

theorem remark_invol (m : V → Option Bool) (p : Pin V) :
    turnPin m (G.rev (turnPin m (turnPin m (G.rev (turnPin m p))))) = p := by
  rw [turnPin_turnPin, G.invol (turnPin m p), turnPin_turnPin]

/-- The matching with the pins of each vertex permuted by `turnPin m`. -/
def remark (m : V → Option Bool) : Ports V where
  rev := ⟨fun p => turnPin m (G.rev (turnPin m p)), fun p => turnPin m (G.rev (turnPin m p)),
    G.remark_invol m, G.remark_invol m⟩
  invol := G.remark_invol m
  stub := ⟨fun j => turnPin m (G.stub j),
    fun _ _ h => G.stub.injective (turnPin_injective m h)⟩
  fixed := fun p => by
    show turnPin m (G.rev (turnPin m p)) = p ↔ ∃ i, turnPin m (G.stub i) = p
    constructor
    · intro h
      have h' : G.rev (turnPin m p) = turnPin m p :=
        (turnPin_turnPin m (G.rev (turnPin m p))).symm.trans (congrArg (turnPin m) h)
      obtain ⟨i, hi⟩ := (G.fixed (turnPin m p)).mp h'
      exact ⟨i, by rw [hi, turnPin_turnPin]⟩
    · rintro ⟨i, rfl⟩
      rw [turnPin_turnPin, (G.fixed (G.stub i)).mpr ⟨i, rfl⟩]

theorem turnPin_mem_rows (m : V → Option Bool) (r : (G.remark m).rows) :
    (fun p => r.1 (turnPin m p)) ∈ G.rows :=
  G.mem_rows.mpr ⟨fun p => by
      have h : r.1 (turnPin m (G.rev (turnPin m (turnPin m p)))) = r.1 (turnPin m p) :=
        (G.remark m).rev_eq r (turnPin m p)
      rw [turnPin_turnPin] at h
      exact h,
    fun v => (turnSlot_sum (m v) fun s => r.1 (v, s)).trans ((G.remark m).vertex_sum r v)⟩

/-- The row of `G` that a row of `G.remark m` gives. -/
def remarkRow (m : V → Option Bool) (r : (G.remark m).rows) : G.rows :=
  ⟨fun p => r.1 (turnPin m p), G.turnPin_mem_rows m r⟩

variable [Fintype V]

theorem remark_regular (m : V → Option Bool) (hG : G.Regular) : (G.remark m).Regular := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact hG.distinct h
  · intro p hp
    have h1 : G.rev (turnPin m p) ≠ turnPin m p := fun h => hp (by
      show turnPin m (G.rev (turnPin m p)) = p
      rw [h, turnPin_turnPin])
    exact hG.loopless (turnPin m p) h1
  · intro f hf
    refine (hG.cuts f hf).trans
      ((Finset.card_map ⟨turnPin m, turnPin_injective m⟩).symm.le.trans
        (Finset.card_le_card fun q hq => ?_))
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    have h := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, ?_⟩
    show f (G.rev (turnPin m (turnPin m p))).1 = false
    rw [turnPin_turnPin]
    exact h.2.2

/-- Re-marking: each choice of `d`, `y` or `y + d` at each vertex is the `d` of a regular
matching with the same stub bits. -/
theorem exists_remark (hG : G.Regular) (e : V → G.rows →ₗ[ZMod 2] ZMod 2)
    (he : ∀ i, e i = G.d i ∨ e i = G.y i ∨ e i = G.y i + G.d i) :
    ∃ G' : Ports V, G'.Regular ∧ ∃ R : G'.rows → G.rows,
      (∀ r, G'.x r = G.x (R r)) ∧ ∀ i r, G'.d i r = e i (R r) := by
  have hk : ∀ i, ∃ k : Option Bool, (k = none ∧ e i = G.d i) ∨
      (k = some false ∧ e i = G.y i) ∨ (k = some true ∧ e i = G.y i + G.d i) := by
    intro i
    rcases he i with h | h | h
    · exact ⟨none, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨some false, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨some true, Or.inr (Or.inr ⟨rfl, h⟩)⟩
  choose m hm using hk
  refine ⟨G.remark m, G.remark_regular m hG, G.remarkRow m, fun r => rfl, fun i r => ?_⟩
  rcases hm i with ⟨hi, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩
  · have h1 : G.d i (G.remarkRow m r) =
        r.1 (i, turnSlot (m i) (false, false)) + r.1 (i, turnSlot (m i) (false, true)) := rfl
    rw [h, h1, hi]
    rfl
  · have h1 : G.y i (G.remarkRow m r) =
        r.1 (i, turnSlot (m i) (false, false)) + r.1 (i, turnSlot (m i) (true, false)) := rfl
    rw [h, h1, hi]
    rfl
  · have h1 : (G.y i + G.d i) (G.remarkRow m r) =
        (r.1 (i, turnSlot (m i) (false, false)) + r.1 (i, turnSlot (m i) (true, false))) +
        (r.1 (i, turnSlot (m i) (false, false)) + r.1 (i, turnSlot (m i) (false, true))) := rfl
    rw [h, h1, hi]
    show r.1 (i, false, false) + r.1 (i, false, true) =
      (r.1 (i, false, false) + r.1 (i, true, false)) +
        (r.1 (i, false, false) + r.1 (i, true, true))
    linear_combination (G.remark m).vertex_sum r i -
      (r.1 (i, false, false) + r.1 (i, true, false) + r.1 (i, true, true)) * two_cancel

end RailBridge.Trail.Ports
