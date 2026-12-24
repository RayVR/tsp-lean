import SixPorts.Split

namespace RailBridge.Trail.Ports

/-- The pin at the corner end of a link or a spoke. Other darts have no pin. -/
def pin {V : Type} (G : Ports V) (T : Finset (Fin 6)) : Dart G T → Option (Pin V)
  | Sum.inl p => some p.1
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr (t, false)) => some (G.stub t.1)
  | Sum.inr (Sum.inr (_, true)) => none

/-- The selection bit of a pin: the value of `X` on the dart of the pin, or `false` if the pin
has no dart. -/
noncomputable def pinBit {V : Type} (G : Ports V) (T : Finset (Fin 6)) (X : Dart G T → Bool)
    (p : Pin V) : Bool :=
  @decide (∃ a : Dart G T, pin G T a = some p ∧ X a = true) (Classical.propDecidable _)

theorem pinBit_eq_true_iff {V : Type} (G : Ports V) (T : Finset (Fin 6)) (X : Dart G T → Bool)
    (p : Pin V) :
    pinBit G T X p = true ↔ ∃ a : Dart G T, pin G T a = some p ∧ X a = true := by
  unfold pinBit
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

private theorem none_eq_some_false {α : Type} {x : α} (h : (none : Option α) = some x) :
    False :=
  Option.noConfusion h

private theorem bool_ext {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x
  · cases y
    · rfl
    · exact h.2 rfl
  · cases y
    · exact (h.1 rfl).symm
    · rfl

/-- Two darts with the same pin are equal. -/
theorem pin_inj {V : Type} (G : Ports V) (T : Finset (Fin 6)) {a a' : Dart G T} {p : Pin V}
    (ha : pin G T a = some p) (ha' : pin G T a' = some p) : a = a' := by
  rcases a with q | c | ⟨t, s⟩
  · rcases a' with q' | c' | ⟨t', s'⟩
    · have e : q.1 = q'.1 := (Option.some.inj ha).trans (Option.some.inj ha').symm
      have eq : q = q' := Subtype.ext e
      exact congrArg (fun x => (Sum.inl x : Dart G T)) eq
    · exact (none_eq_some_false ha').elim
    · cases s'
      · have e : q.1 = G.stub t'.1 := (Option.some.inj ha).trans (Option.some.inj ha').symm
        exact (q.2 ((G.fixed q.1).2 ⟨t'.1, e.symm⟩)).elim
      · exact (none_eq_some_false ha').elim
  · exact (none_eq_some_false ha).elim
  · cases s
    · rcases a' with q' | c' | ⟨t', s'⟩
      · have e : q'.1 = G.stub t.1 := (Option.some.inj ha').trans (Option.some.inj ha).symm
        exact (q'.2 ((G.fixed q'.1).2 ⟨t.1, e.symm⟩)).elim
      · exact (none_eq_some_false ha').elim
      · cases s'
        · have e : G.stub t.1 = G.stub t'.1 :=
            (Option.some.inj ha).trans (Option.some.inj ha').symm
          have et : t = t' := Subtype.ext (G.stub.injective e)
          exact congrArg (fun x => (Sum.inr (Sum.inr (x, false)) : Dart G T)) et
        · exact (none_eq_some_false ha').elim
    · exact (none_eq_some_false ha).elim

/-- The selection bit of a pin is the value of `X` on a dart with that pin. -/
theorem pinBit_of_pin {V : Type} (G : Ports V) (T : Finset (Fin 6)) (X : Dart G T → Bool)
    {p : Pin V} (d : Dart G T) (hd : pin G T d = some p) : pinBit G T X p = X d := by
  refine bool_ext ((pinBit_eq_true_iff G T X p).trans ⟨?_, fun hx => ⟨d, hd, hx⟩⟩)
  rintro ⟨a, ha, hXa⟩
  have e : a = d := pin_inj G T ha hd
  exact (congrArg X e).symm.trans hXa

@[simp] theorem pinBit_link {V : Type} (G : Ports V) (T : Finset (Fin 6))
    (X : Dart G T → Bool) (p : Pin V) (h : G.rev p ≠ p) :
    pinBit G T X p = X (Sum.inl ⟨p, h⟩) :=
  pinBit_of_pin G T X (Sum.inl ⟨p, h⟩) rfl

@[simp] theorem pinBit_stub_mem {V : Type} (G : Ports V) (T : Finset (Fin 6))
    (X : Dart G T → Bool) (i : Fin 6) (hi : i ∈ T) :
    pinBit G T X (G.stub i) = X (Sum.inr (Sum.inr (⟨i, hi⟩, false))) :=
  pinBit_of_pin G T X (Sum.inr (Sum.inr (⟨i, hi⟩, false))) rfl

@[simp] theorem pinBit_stub_not_mem {V : Type} (G : Ports V) (T : Finset (Fin 6))
    (X : Dart G T → Bool) (i : Fin 6) (hi : i ∉ T) :
    pinBit G T X (G.stub i) = false := by
  cases hb : pinBit G T X (G.stub i)
  · rfl
  · exfalso
    obtain ⟨a, ha, -⟩ := (pinBit_eq_true_iff G T X (G.stub i)).1 hb
    rcases a with q | c | ⟨t, s⟩
    · have e : q.1 = G.stub i := Option.some.inj ha
      exact q.2 ((G.fixed q.1).2 ⟨i, e.symm⟩)
    · exact none_eq_some_false ha
    · cases s
      · have e : G.stub t.1 = G.stub i := Option.some.inj ha
        have ht : t.1 = i := G.stub.injective e
        exact hi (Eq.mp (congrArg (fun j => j ∈ T) ht) t.2)
      · exact none_eq_some_false ha

private theorem corner_eq_iff {V : Type} (p : Pin V) (v : V) (b : Bool) :
    corner p = (v, b) ↔ p = (v, b, false) ∨ p = (v, b, true) := by
  obtain ⟨u, c, s⟩ := p
  constructor
  · intro h
    have hu : u = v := congrArg Prod.fst h
    have hc : c = b := congrArg Prod.snd h
    subst hu hc
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact congrArg corner h
    · exact congrArg corner h

/-- The darts at a corner are the vertical dart and the darts of the two pins. -/
theorem site_eq_corner_iff {V : Type} (G : Ports V) (T : Finset (Fin 6)) (a : Dart G T)
    (v : V) (b : Bool) :
    site G T a = Sum.inl (v, b) ↔
      a = Sum.inr (Sum.inl (v, b)) ∨ pin G T a = some (v, b, false) ∨
        pin G T a = some (v, b, true) := by
  rcases a with q | c | ⟨t, s⟩
  · constructor
    · intro h
      have h' : corner q.1 = (v, b) := Sum.inl.inj ((site_link G T q).symm.trans h)
      rcases (corner_eq_iff q.1 v b).1 h' with e | e
      · exact Or.inr (Or.inl (congrArg some e))
      · exact Or.inr (Or.inr (congrArg some e))
    · rintro (h | h | h)
      · exact Sum.noConfusion h
      · exact congrArg (fun x => (Sum.inl x : Site V T))
          ((corner_eq_iff q.1 v b).2 (Or.inl (Option.some.inj h)))
      · exact congrArg (fun x => (Sum.inl x : Site V T))
          ((corner_eq_iff q.1 v b).2 (Or.inr (Option.some.inj h)))
  · constructor
    · intro h
      have h' : c = (v, b) := Sum.inl.inj ((site_vert G T c).symm.trans h)
      exact Or.inl (congrArg (fun x => (Sum.inr (Sum.inl x) : Dart G T)) h')
    · rintro (h | h | h)
      · have h' : c = (v, b) := Sum.inl.inj (Sum.inr.inj h)
        exact congrArg (fun x => (Sum.inl x : Site V T)) h'
      · exact (none_eq_some_false h).elim
      · exact (none_eq_some_false h).elim
  · cases s
    · constructor
      · intro h
        have h' : corner (G.stub t.1) = (v, b) :=
          Sum.inl.inj ((site_spoke_corner G T t).symm.trans h)
        rcases (corner_eq_iff (G.stub t.1) v b).1 h' with e | e
        · exact Or.inr (Or.inl (congrArg some e))
        · exact Or.inr (Or.inr (congrArg some e))
      · rintro (h | h | h)
        · exact Sum.noConfusion (Sum.inr.inj h)
        · exact congrArg (fun x => (Sum.inl x : Site V T))
            ((corner_eq_iff (G.stub t.1) v b).2 (Or.inl (Option.some.inj h)))
        · exact congrArg (fun x => (Sum.inl x : Site V T))
            ((corner_eq_iff (G.stub t.1) v b).2 (Or.inr (Option.some.inj h)))
    · constructor
      · intro h
        exact Sum.noConfusion ((site_spoke_center G T t).symm.trans h)
      · rintro (h | h | h)
        · exact Sum.noConfusion (Sum.inr.inj h)
        · exact (none_eq_some_false h).elim
        · exact (none_eq_some_false h).elim

private theorem ind_pos {R : Prop} [Decidable R] (h : R) : (if R then 1 else 0 : ℕ) = 1 :=
  if_pos h

private theorem ind_neg {R : Prop} [Decidable R] (h : ¬R) : (if R then 1 else 0 : ℕ) = 0 :=
  if_neg h

private theorem sum_three {x a b c x' a' b' c' : ℕ} (hx : x = x') (ha : a = a') (hb : b = b')
    (hc : c = c') (h : x' = a' + b' + c') : x = a + b + c := by
  subst hx ha hb hc
  exact h

private theorem ite_split (P A B C Q : Prop) [Decidable P] [Decidable A] [Decidable B]
    [Decidable C] [Decidable Q] (h : P ↔ A ∨ B ∨ C) (hAB : A → ¬B) (hAC : A → ¬C)
    (hBC : B → ¬C) :
    (if P ∧ Q then 1 else 0 : ℕ) =
      (if A ∧ Q then 1 else 0) + (if B ∧ Q then 1 else 0) + (if C ∧ Q then 1 else 0) := by
  by_cases hQ : Q
  · by_cases hA : A
    · exact sum_three (ind_pos (And.intro (h.2 (Or.inl hA)) hQ)) (ind_pos (And.intro hA hQ))
        (ind_neg (fun k : B ∧ Q => hAB hA k.1)) (ind_neg (fun k : C ∧ Q => hAC hA k.1)) rfl
    · by_cases hB : B
      · exact sum_three (ind_pos (And.intro (h.2 (Or.inr (Or.inl hB))) hQ))
          (ind_neg (fun k : A ∧ Q => hA k.1)) (ind_pos (And.intro hB hQ))
          (ind_neg (fun k : C ∧ Q => hBC hB k.1)) rfl
      · by_cases hC : C
        · exact sum_three (ind_pos (And.intro (h.2 (Or.inr (Or.inr hC))) hQ))
            (ind_neg (fun k : A ∧ Q => hA k.1)) (ind_neg (fun k : B ∧ Q => hB k.1))
            (ind_pos (And.intro hC hQ)) rfl
        · exact sum_three
            (ind_neg (fun k : P ∧ Q => (h.1 k.1).elim hA (fun j => j.elim hB hC)))
            (ind_neg (fun k : A ∧ Q => hA k.1)) (ind_neg (fun k : B ∧ Q => hB k.1))
            (ind_neg (fun k : C ∧ Q => hC k.1)) rfl
  · exact sum_three (ind_neg (fun k : P ∧ Q => hQ k.2)) (ind_neg (fun k : A ∧ Q => hQ k.2))
      (ind_neg (fun k : B ∧ Q => hQ k.2)) (ind_neg (fun k : C ∧ Q => hQ k.2)) rfl

private theorem card_split {D : Type} [Fintype D] (P A B C Q : D → Prop) [DecidablePred P]
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred Q]
    (h : ∀ a, P a ↔ A a ∨ B a ∨ C a) (hAB : ∀ a, A a → ¬B a) (hAC : ∀ a, A a → ¬C a)
    (hBC : ∀ a, B a → ¬C a) :
    (Finset.univ.filter fun a => P a ∧ Q a).card =
      (Finset.univ.filter fun a => A a ∧ Q a).card +
        (Finset.univ.filter fun a => B a ∧ Q a).card +
        (Finset.univ.filter fun a => C a ∧ Q a).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl
    (fun a _ => ite_split _ _ _ _ _ (h a) (hAB a) (hAC a) (hBC a))

private theorem card_unique {D : Type} [Fintype D] (R : D → Prop) [DecidablePred R]
    (huniq : ∀ a a', R a → R a' → a = a') (bit : Bool) (hbit : bit = true ↔ ∃ a, R a) :
    (Finset.univ.filter R).card = bit.toNat := by
  have hle : (Finset.univ.filter R).card ≤ 1 :=
    Finset.card_le_one.2 (fun a ha a' ha' =>
      huniq a a' (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 ha').2)
  cases bit
  · have hno : ¬∃ a, R a := fun k => Bool.noConfusion (hbit.2 k)
    exact Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 (fun a _ ha => hno ⟨a, ha⟩))
  · obtain ⟨a, ha⟩ := hbit.1 rfl
    have hpos : 0 < (Finset.univ.filter R).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
    have h1 : (Finset.univ.filter R).card = 1 := Nat.le_antisymm hle hpos
    exact h1

/-- The number of selected darts of a pin is the selection bit of the pin. -/
theorem card_pin {V : Type} [Fintype V] [DecidableEq V] (G : Ports V) (T : Finset (Fin 6))
    (X : Dart G T → Bool) (p : Pin V) :
    (Finset.univ.filter fun a : Dart G T => pin G T a = some p ∧ X a = true).card =
      (pinBit G T X p).toNat :=
  card_unique (fun a : Dart G T => pin G T a = some p ∧ X a = true)
    (fun _ _ h h' => pin_inj G T h.1 h'.1) (pinBit G T X p) (pinBit_eq_true_iff G T X p)

private theorem card_vert {V : Type} [Fintype V] [DecidableEq V] (G : Ports V)
    (T : Finset (Fin 6)) (X : Dart G T → Bool) (v : V) (b : Bool) :
    (Finset.univ.filter fun a : Dart G T =>
        a = Sum.inr (Sum.inl (v, b)) ∧ X a = true).card =
      (X (Sum.inr (Sum.inl (v, b)))).toNat :=
  card_unique (fun a : Dart G T => a = Sum.inr (Sum.inl (v, b)) ∧ X a = true)
    (fun _ _ h h' => h.1.trans h'.1.symm) (X (Sum.inr (Sum.inl (v, b))))
    ⟨fun h => ⟨Sum.inr (Sum.inl (v, b)), rfl, h⟩,
      fun ⟨_, ha, hx⟩ => (congrArg X ha).symm.trans hx⟩

/-- The number of selected darts at a corner is the sum of the vertical bit and the selection
bits of the two pins of the corner. -/
theorem card_corner {V : Type} [Fintype V] [DecidableEq V] (G : Ports V) (T : Finset (Fin 6))
    (X : Dart G T → Bool) (v : V) (b : Bool) :
    (Finset.univ.filter fun a => site G T a = Sum.inl (v, b) ∧ X a = true).card =
      (X (Sum.inr (Sum.inl (v, b)))).toNat + (pinBit G T X (v, b, false)).toNat +
        (pinBit G T X (v, b, true)).toNat := by
  refine (card_split (fun a : Dart G T => site G T a = Sum.inl (v, b))
    (fun a => a = Sum.inr (Sum.inl (v, b)))
    (fun a => pin G T a = some (v, b, false)) (fun a => pin G T a = some (v, b, true))
    (fun a => X a = true) (fun a => site_eq_corner_iff G T a v b) ?_ ?_ ?_).trans ?_
  · intro a h k
    exact none_eq_some_false ((congrArg (pin G T) h).symm.trans k)
  · intro a h k
    exact none_eq_some_false ((congrArg (pin G T) h).symm.trans k)
  · intro a h k
    have e : ((v, b, false) : Pin V) = (v, b, true) := Option.some.inj (h.symm.trans k)
    have hft : false = true := congrArg (fun p : Pin V => p.2.2) e
    exact Bool.noConfusion hft
  · exact congrArg₂ (fun m n : ℕ => m + n)
      (congrArg₂ (fun m n : ℕ => m + n) (card_vert G T X v b)
        (card_pin G T X (v, b, false)))
      (card_pin G T X (v, b, true))

end RailBridge.Trail.Ports

/-!
# The degrees of the split graph

Each site of the split graph has two or three darts that go out of it.

* A corner has one vertical dart and either one or two other darts.
* The center has one spoke dart for each stub in `T`, and `T` has three elements.
-/

namespace RailBridge.Trail.Ports

private theorem bool_sum : ∀ s t : Bool, s = true ∨ t = true →
    (true.toNat + s.toNat + t.toNat = 2 ∨ true.toNat + s.toNat + t.toNat = 3) := by decide

/-- Each site of the split graph has two or three darts that go out of it. -/
theorem split_degree {V : Type} [Fintype V] [DecidableEq V] {G : Ports V} (h : G.Regular)
    (T : Finset (Fin 6)) (hT : T.card = 0 ∨ T.card = 3)
    (v : Site V T) :
    (Finset.univ.filter (fun z => G.site T z = v)).card = 2 ∨
      (Finset.univ.filter (fun z => G.site T z = v)).card = 3 := by
  let pin := G.pinBit T (fun _ => true)
  have hpin : ∀ p, G.rev p ≠ p → pin p = true :=
    fun p hp => G.pinBit_link T (fun _ => true) p hp
  have hcount := G.card_corner T (fun _ => true)
  rcases v with ⟨u, b⟩ | c
  · have hor : pin (u, b, false) = true ∨ pin (u, b, true) = true := by
      obtain ⟨p, hp, hne⟩ := h.exists_nonfixed (u, b)
      have hpt := hpin p hne
      obtain ⟨p1, p2, p3⟩ := p
      have h1 : p1 = u := congrArg Prod.fst hp
      have h2 : p2 = b := congrArg Prod.snd hp
      rw [h1, h2] at hpt
      cases p3
      · exact Or.inl hpt
      · exact Or.inr hpt
    have H : ∀ z ∈ (Finset.univ : Finset (G.Dart T)),
        G.site T z = Sum.inl (u, b) ↔ (G.site T z = Sum.inl (u, b) ∧ true = true) :=
      fun z _ => ⟨fun hz => ⟨hz, rfl⟩, fun hz => hz.1⟩
    have hc : (Finset.univ.filter (fun z : G.Dart T => G.site T z = Sum.inl (u, b))).card
        = (true : Bool).toNat + (pin (u, b, false)).toNat + (pin (u, b, true)).toNat :=
      (congrArg Finset.card (Finset.filter_congr H)).trans (hcount u b)
    rw [hc]
    exact bool_sum _ _ hor
  · refine Or.inr (Eq.trans (Eq.symm (Finset.card_bij (s := (Finset.univ : Finset ↥T))
      (fun t _ => Sum.inr (Sum.inr (t, true))) ?_ ?_ ?_)) ?_)
    · intro t _
      have e : (⟨(), ⟨t.1, t.2⟩⟩ : Subtype (fun _ : Unit => T.Nonempty)) = c :=
        Subtype.ext (Subsingleton.elim _ _)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Sum.inr e⟩
    · intro t1 _ t2 _ e
      exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj e))
    · intro z hz
      have hs := (Finset.mem_filter.1 hz).2
      rcases z with p | c' | ⟨t, bb⟩
      · have hs' : (Sum.inl (corner p.1) : Site V T) = Sum.inr c := hs
        exact absurd hs' Sum.inl_ne_inr
      · have hs' : (Sum.inl c' : Site V T) = Sum.inr c := hs
        exact absurd hs' Sum.inl_ne_inr
      · cases bb
        · have hs' : (Sum.inl (corner (G.stub t.1)) : Site V T) = Sum.inr c := hs
          exact absurd hs' Sum.inl_ne_inr
        · exact ⟨t, Finset.mem_univ t, rfl⟩
    · have hpos : 0 < T.card := Finset.card_pos.2 c.2
      rw [Finset.card_univ, Fintype.card_coe]
      rcases hT with h0 | h3 <;> omega

end RailBridge.Trail.Ports

#print axioms RailBridge.Trail.Ports.split_degree

namespace RailBridge.Trail.Ports

private theorem zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide

private theorem zmod2_solve : ∀ x a b : ZMod 2, x + a + b = 0 → a + b = x := by decide

private theorem even_cast (n : ℕ) (h : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_add]
  exact zmod2_add_self _

private theorem bits (x a b : ℕ) (h : Even (x + a + b)) :
    (a : ZMod 2) + (b : ZMod 2) = (x : ZMod 2) := by
  have hz := even_cast _ h
  rw [Nat.cast_add, Nat.cast_add] at hz
  exact zmod2_solve _ _ _ hz

/-- A selection of darts that agrees on reversed darts and has even degree at each site gives a
row. The row is the selection bit of each pin, and its value at a vertex is the bit of the
vertical edge. -/
theorem exists_readout {V : Type} [Fintype V] [DecidableEq V] (G : Ports V)
    (T : Finset (Fin 6)) (X : G.Dart T → Bool)
    (hr : ∀ a, X (G.revD T a) = X a)
    (he : ∀ v, Even ((Finset.univ.filter fun a => G.site T a = v ∧ X a = true).card)) :
    ∃ r : G.rows, (∀ p, r.val p = ((G.pinBit T X p).toNat : ZMod 2)) ∧
      ∀ v, G.d v r = ((X (Sum.inr (Sum.inl (v, false)))).toNat : ZMod 2) := by
  -- The selection bit agrees on matched pins.
  have hrev : ∀ p : Pin V,
      ((G.pinBit T X (G.rev p)).toNat : ZMod 2) = ((G.pinBit T X p).toNat : ZMod 2) := by
    intro p
    by_cases h : G.rev p = p
    · rw [h]
    · have h' : G.rev (G.rev p) ≠ G.rev p := fun e => h (G.rev.injective e)
      have hb : G.pinBit T X (G.rev p) = G.pinBit T X p :=
        (pinBit_link G T X (G.rev p) h').trans
          ((hr (Sum.inl ⟨p, h⟩)).trans (pinBit_link G T X p h).symm)
      rw [hb]
  -- The two pin bits of a corner add to the bit of the vertical dart.
  have hpair : ∀ (v : V) (b : Bool),
      ((G.pinBit T X (v, b, false)).toNat : ZMod 2) +
          ((G.pinBit T X (v, b, true)).toNat : ZMod 2) =
        ((X (Sum.inr (Sum.inl (v, b)))).toNat : ZMod 2) :=
    fun v b => bits _ _ _
      (Eq.mp (congrArg Even (card_corner G T X v b)) (he (Sum.inl (v, b))))
  -- The two vertical darts of a vertex have the same bit.
  have hx : ∀ v : V, X (Sum.inr (Sum.inl (v, true))) = X (Sum.inr (Sum.inl (v, false))) :=
    fun v => hr (Sum.inr (Sum.inl (v, false)))
  have hrow : ∀ v : V,
      ((G.pinBit T X (v, false, false)).toNat : ZMod 2) +
            ((G.pinBit T X (v, false, true)).toNat : ZMod 2) +
          ((G.pinBit T X (v, true, false)).toNat : ZMod 2) +
        ((G.pinBit T X (v, true, true)).toNat : ZMod 2) = 0 := by
    intro v
    have h1 := (hpair v true).trans (congrArg (fun y : Bool => (y.toNat : ZMod 2)) (hx v))
    exact (add_assoc _ _ _).trans
      ((congrArg₂ (fun m n : ZMod 2 => m + n) (hpair v false) h1).trans (zmod2_add_self _))
  refine ⟨⟨fun p => ((G.pinBit T X p).toNat : ZMod 2), G.mem_rows.mpr ⟨hrev, hrow⟩⟩,
    fun p => rfl, fun v => ?_⟩
  rw [d_apply]
  exact hpair v false

end RailBridge.Trail.Ports
