import TourArcs

namespace SelectedCutTours
open TSPRealTours

variable {V : Type*}

/-- Count the oriented false-to-true edges on a path, including its last edge. -/
def up (s : V → Bool) (a : V) : List V → V → Nat
  | [], z => if !s a && s z then 1 else 0
  | b :: l, z => (if !s a && s b then 1 else 0) + up s b l z

def crossing (s : V → Bool) (a : V) : List V → V → Nat
  | [], z => if s a != s z then 1 else 0
  | b :: l, z => (if s a != s b then 1 else 0) + crossing s b l z

private theorem balance (s : V → Bool) (a : V) (l : List V) (z : V) :
    (crossing s a l z : Int) =
      2 * (up s a l z : Int) + (if s a then 1 else 0) - (if s z then 1 else 0) := by
  induction l generalizing a with
  | nil => cases ha : s a <;> cases hz : s z <;> simp [crossing, up, ha, hz]
  | cons b l ih =>
    have h := ih b
    cases ha : s a <;> cases hb : s b <;> cases hz : s z <;>
      simp [crossing, up, ha, hb, hz] at h ⊢ <;> omega

theorem closed_crossing (s : V → Bool) (a : V) (l : List V) :
    crossing s a l a = 2 * up s a l a := by
  have h := balance s a l a
  omega

theorem crossing_compl (s : V → Bool) (a z : V) (l : List V) :
    crossing sᶜ a l z = crossing s a l z := by
  induction l generalizing a with
  | nil => cases ha : s a <;> cases hz : s z <;> simp [crossing,Bool.compl_eq_bnot,ha,hz]
  | cons b l ih =>
    cases ha : s a <;> cases hb : s b <;>
      simp [crossing,Bool.compl_eq_bnot,ha,hb,ih b]

section
variable [DecidableEq V]

/-- Arcs that enter the true side of the cut. -/
def entries (s : V → Bool) (r : V) (l : List V) : Finset (V × V) :=
  (arcs r l r).toFinset.filter (fun e => (!s e.1 && s e.2) = true)

@[simp] theorem mem_entries {s : V → Bool} {r : V} {l : List V} {e : V × V} :
    e ∈ entries s r l ↔ e ∈ arcs r l r ∧ s e.1 = false ∧ s e.2 = true := by
  simp [entries]

theorem card_entries (s : V → Bool) {r : V} {l : List V} (ht : IsTour r l) :
    (entries s r l).card = up s r l r := by
  have hn := List.Nodup.of_map _ (arcs_nodup ht).1
  let p := fun e : V × V => !s e.1 && s e.2
  change ((arcs r l r).toFinset.filter (fun e => p e = true)).card = _
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter p)]
  suffices ∀ (a z : V) (m : List V), ((arcs a m z).filter p).length = up s a m z from
    this r r l
  intro a z m
  induction m generalizing a with
  | nil => cases ha : s a <;> cases hz : s z <;> simp [up,p,ha,hz]
  | cons b m ih =>
    rw [arcs_cons, List.filter_cons, up]
    by_cases h : (!s a && s b) = true
    · rw [if_pos (show p (a,b) = true from h), if_pos h, List.length_cons, ih, Nat.add_comm]
    · rw [if_neg (show ¬p (a,b) = true from h), if_neg h, ih, zero_add]

/-- Two different entries have four different endpoints. -/
theorem entries_disjoint {s : V → Bool} {r : V} {l : List V} (ht : IsTour r l)
    {e f : V × V} (he : e ∈ entries s r l) (hf : f ∈ entries s r l) (hne : e ≠ f) :
    e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 := by
  obtain ⟨he,ha,hb⟩ := mem_entries.mp he
  obtain ⟨hf,hx,hy⟩ := mem_entries.mp hf
  refine ⟨fun h => hne (List.inj_on_of_nodup_map (arcs_nodup ht).1 he hf h),
    fun h => hne (List.inj_on_of_nodup_map (arcs_nodup ht).2 he hf h), ?_, ?_⟩
  · intro eq
    simp [eq,hy] at ha
  · intro eq
    simp [eq,hx] at hb

/-- At most one entry can use each dirty vertex. -/
theorem dirty_entries_le (s : V → Bool) {r : V} {l : List V} (ht : IsTour r l)
    (D : Finset V) :
    ((entries s r l).filter (fun e => e.1 ∈ D ∨ e.2 ∈ D)).card ≤ D.card := by
  apply Finset.card_le_card_of_injOn (fun e => if e.1 ∈ D then e.1 else e.2)
  · intro e he
    split
    · assumption
    · exact (Finset.mem_filter.mp he).2.resolve_left (by assumption)
  · intro e he f hf h
    by_contra hne
    obtain ⟨h₁,h₂,h₃,h₄⟩ := entries_disjoint ht
      (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hne
    dsimp only at h
    split_ifs at h <;> contradiction

/-- A strict 2-opt margin permits at most one clean entry in any optimum. -/
theorem clean_entries_le_one (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l) (D : Finset V)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ∉ D → b ∉ D → x ∉ D → y ∉ D →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    ((entries s r l).filter (fun e => e.1 ∉ D ∧ e.2 ∉ D)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hne
  obtain ⟨he,da,db⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,dx,dy⟩ := Finset.mem_filter.mp hf
  obtain ⟨hax,hby,hay,hbx⟩ := entries_disjoint ht he hf hne
  obtain ⟨he,ha,hb⟩ := mem_entries.mp he
  obtain ⟨hf,hx,hy⟩ := mem_entries.mp hf
  obtain ⟨l',ht',hlt⟩ := improve_pair c hs ht he hf hax hbx hay
    (hg _ _ _ _ ha hx hb hy da db dx dy hax hby)
  exact (not_lt_of_ge (ho l' ht')) hlt

/-- At most two arcs of an optimum cross the cut without a dirty endpoint. -/
theorem clean_crossings_le_two (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l) (D : Finset V)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ∉ D → b ∉ D → x ∉ D → y ∉ D →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => s e.1 ≠ s e.2 ∧ e.1 ∉ D ∧ e.2 ∉ D)).card ≤ 2 := by
  let clean := fun e : V × V => e.1 ∉ D ∧ e.2 ∉ D
  have hin := clean_entries_le_one c hs s r l ht D hg ho
  have hout : ((entries sᶜ r l).filter clean).card ≤ 1 := by
    refine clean_entries_le_one c hs sᶜ r l ht D ?_ ho
    intro a b x y ha hx hb hy da db dx dy hax hby
    simp at ha hx hb hy
    rw [add_comm (c a x), hs a b, hs x y]
    exact hg b a y x hb hy ha hx db da dy dx hby hax
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le
    ((entries s r l).filter clean) ((entries sᶜ r l).filter clean)).trans (Nat.add_le_add hin hout))
  intro e
  cases ha : s e.1 <;> cases hb : s e.2 <;> simp [ha,hb,clean]

end

/-- Every optimum crosses the cut at most twice per dirty vertex plus twice more.
The anchor can be on either side and can belong to the dirty set. -/
theorem crossing_bound (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l) (D : Finset V)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ∉ D → b ∉ D → x ∉ D → y ∉ D →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r ≤ 2 * D.card + 2 := by
  classical
  have h₁ := clean_entries_le_one c hs s r l ht D hg ho
  have h₂ := dirty_entries_le s ht D
  have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun e : V × V => e.1 ∈ D ∨ e.2 ∈ D) (entries s r l))
  rw [show entries s r l \ (entries s r l).filter (fun e => e.1 ∈ D ∨ e.2 ∈ D) =
    (entries s r l).filter (fun e => e.1 ∉ D ∧ e.2 ∉ D) by ext; simp; tauto] at h
  rw [closed_crossing, ← card_entries s ht]
  omega

/-- More than two crossings plus two per dirty vertex give a strict improvement. -/
theorem improve_with_exceptions (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l) (D : Finset V)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ∉ D → b ∉ D → x ∉ D → y ∉ D →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (hcross : 2 * D.card + 2 < crossing s r l r) :
    ∃ l', IsTour r l' ∧ pathCost c r l' r < pathCost c r l r := by
  by_contra! h
  exact (not_lt_of_ge (crossing_bound c hs s r l ht D hg h)) hcross

/-- List each bad edge once, in either direction.
Its first endpoint excludes it from the removed edges and the new edges. -/
theorem crossing_bound_of_bad_edges (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l) (E : Finset (V × V))
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ≠ x → b ≠ y →
      (∀ i j, (i,j) ∈ E → i ∈ ({a,b,x,y} : Set V) → j ∉ ({a,b,x,y} : Set V)) →
      c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r ≤ 2 * E.card + 2 := by
  classical
  have hcard : (E.image Prod.fst).card ≤ E.card := Finset.card_image_le
  apply le_trans (crossing_bound c hs s r l ht (E.image Prod.fst) ?_ ho) (by omega)
  intro a b x y ha hx hb hy da db dx dy hax hby
  apply hg a b x y ha hx hb hy hax hby
  intro i j hij hi
  have h : i ∈ E.image Prod.fst := Finset.mem_image_of_mem Prod.fst hij
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl <;> contradiction

/-- Four crossings suffice if every pair of upward crossings admits a strict improvement. -/
theorem improve_four (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (hcross : 4 ≤ crossing s r l r) :
    ∃ l', IsTour r l' ∧ pathCost c r l' r < pathCost c r l r := by
  exact improve_with_exceptions c hs s r l ht ∅
    (fun a b x y ha hx hb hy _ _ _ _ => hg a b x y ha hx hb hy)
    (by simp; omega)

private theorem find_up_of_true (s : V → Bool) (a : V) (l : List V) (z : V)
    (ha : s a = false) (h : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    cases hb : s b
    · have h' : ∃ x ∈ l, s x = true := by
        obtain ⟨v,hv,hv'⟩ := h
        rcases List.mem_cons.mp hv with rfl|hv
        · simp [hb] at hv'
        · exact ⟨v,hv,hv'⟩
      simpa [up,ha,hb] using ih b hb h'
    · simp [up,ha,hb]

/-- Every optimal tour crosses the certified proper cut exactly twice.
This controls each tour, not the union of their supports. -/
theorem exactly_two (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (hr : s r = false) (hn : ∃ v, s v = true)
    (hg : ∀ a b x y, s a = false → s x = false → s b = true → s y = true →
      a ≠ x → b ≠ y → c a x + c b y < c a b + c x y)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r = 2 := by
  obtain ⟨v,hv⟩ := hn
  have hvne : v ≠ r := by intro h; subst v; simp [hr] at hv
  have hul := find_up_of_true s r l r hr ⟨v,(ht.2.2 v).resolve_left hvne, hv⟩
  by_contra hne
  have hcross : 4 ≤ crossing s r l r := by have := closed_crossing s r l; omega
  obtain ⟨l',ht',hlt⟩ := improve_four c hs s r l ht hg hcross
  exact (not_lt_of_ge (ho l' ht')) hlt

#print axioms closed_crossing
#print axioms dirty_entries_le
#print axioms clean_entries_le_one
#print axioms clean_crossings_le_two
#print axioms crossing_compl
#print axioms improve_with_exceptions
#print axioms crossing_bound
#print axioms crossing_bound_of_bad_edges
#print axioms improve_four
#print axioms exactly_two

end SelectedCutTours
