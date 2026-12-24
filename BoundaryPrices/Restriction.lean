import BoundaryPrices.Glue

namespace RailBridge.ShorePrice

open Finset Paired Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {S U : Finset V} {r s : Row E}

def takeEdges (I : Finset E) (r : Row E) : Row E :=
  ⟨fun e => if e ∈ I then r.x e else false, r.H ∩ I⟩

theorem take_border :
    takeEdges (border g S) r = takeEdges (border g S) s ↔ Same g S r s := by
  constructor
  · intro h e he
    have hx := congrArg Row.x h
    have hH := congrArg Row.H h
    refine ⟨?_, ?_⟩
    · have heq := congrFun hx e
      change (if e ∈ border g S then r.x e else false) =
        (if e ∈ border g S then s.x e else false) at heq
      simpa only [if_pos he] using heq
    · have heq := Finset.ext_iff.mp hH e
      change e ∈ r.H ∩ border g S ↔ e ∈ s.H ∩ border g S at heq
      simpa only [mem_inter, he, and_true] using heq
  · intro h
    change Row.mk _ _ = Row.mk _ _
    rw [Row.mk.injEq]
    constructor
    · funext e
      by_cases he : e ∈ border g S
      · simp [takeEdges, he, (h e he).1]
      · simp [takeEdges, he]
    · ext e
      by_cases he : e ∈ border g S
      · simp [takeEdges, he, (h e he).2]
      · simp [takeEdges, he]

def Selected [DecidableEq (Row E)] (g : E → V × V)
    (T : Finset V → Row E → Finset (Row E)) (S : Finset V) (r : Row E) : Prop :=
  takeEdges (inside g S) r ∈ T S (takeEdges (border g S) r)

omit [DecidableEq E] in
private theorem inside_mono (hU : U ⊆ S) : inside g U ⊆ inside g S := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_inside.mp he
  exact mem_inside.mpr ⟨hU h1, hU h2⟩

omit [DecidableEq E] in
private theorem border_left (hU : U ⊆ S) {e : E} (he : e ∈ border g U) :
    e ∈ inside g S ∨ e ∈ border g S := by
  by_cases h1 : (g e).1 ∈ U
  · have h2 : (g e).2 ∉ U := by
      intro h2
      exact mem_border.mp he (iff_of_true h1 h2)
    by_cases h2S : (g e).2 ∈ S
    · exact .inl (mem_inside.mpr ⟨hU h1, h2S⟩)
    · exact .inr (mem_border.mpr (by
        have h1S : (g e).1 ∈ S := hU h1
        tauto))
  · have h2 : (g e).2 ∈ U := by
      by_contra h2
      exact mem_border.mp he (iff_of_false h1 h2)
    by_cases h1S : (g e).1 ∈ S
    · exact .inl (mem_inside.mpr ⟨h1S, hU h2⟩)
    · exact .inr (mem_border.mpr (by
        have h2S : (g e).2 ∈ S := hU h2
        tauto))

private theorem take_glue_left (h : Same g S r s) {I : Finset E}
    (hI : ∀ e ∈ I, e ∈ inside g S ∨ e ∈ border g S) :
    takeEdges I (glue g S r s) = takeEdges I r := by
  change Row.mk _ _ = Row.mk _ _
  rw [Row.mk.injEq]
  constructor
  · funext e
    by_cases he : e ∈ I
    · rcases hI e he with hi | hb
      · change (if e ∈ I then (if e ∈ inside g S then r.x e else s.x e) else false) =
          if e ∈ I then r.x e else false
        simp only [he, hi, if_true]
      · have hn : e ∉ inside g S := fun hi =>
          mem_border.mp hb (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
        change (if e ∈ I then (if e ∈ inside g S then r.x e else s.x e) else false) =
          if e ∈ I then r.x e else false
        simp only [he, hn, if_true, if_false, (h e hb).1]
    · simp [takeEdges, he]
  · ext e
    by_cases he : e ∈ I
    · rcases hI e he with hi | hb
      · change e ∈ ((r.H ∩ inside g S) ∪ (s.H \ inside g S)) ∩ I ↔ e ∈ r.H ∩ I
        simp only [mem_inter, mem_union, mem_sdiff, he, hi, and_true, true_and,
          not_true_eq_false, and_false, or_false]
      · have hn : e ∉ inside g S := fun hi =>
          mem_border.mp hb (iff_of_true (mem_inside.mp hi).1 (mem_inside.mp hi).2)
        change e ∈ ((r.H ∩ inside g S) ∪ (s.H \ inside g S)) ∩ I ↔ e ∈ r.H ∩ I
        simp only [mem_inter, mem_union, mem_sdiff, he, hn, and_true, and_false, false_and,
          not_false_eq_true, true_and, false_or, (h e hb).2]
    · simp [takeEdges, he]

private theorem take_glue_right {I : Finset E}
    (hI : ∀ e ∈ I, e ∉ inside g S) :
    takeEdges I (glue g S r s) = takeEdges I s := by
  change Row.mk _ _ = Row.mk _ _
  rw [Row.mk.injEq]
  constructor
  · funext e
    by_cases he : e ∈ I
    · have hn := hI e he
      change (if e ∈ I then (if e ∈ inside g S then r.x e else s.x e) else false) =
        if e ∈ I then s.x e else false
      simp only [he, hn, if_true, if_false]
    · simp [takeEdges, he]
  · ext e
    by_cases he : e ∈ I
    · have hn := hI e he
      change e ∈ ((r.H ∩ inside g S) ∪ (s.H \ inside g S)) ∩ I ↔ e ∈ s.H ∩ I
      simp only [mem_inter, mem_union, mem_sdiff, he, hn, and_true, and_false, false_and,
        not_false_eq_true, true_and, false_or]
    · simp [takeEdges, he]

theorem selected_left [DecidableEq (Row E)] {T : Finset V → Row E → Finset (Row E)}
    (h : Same g S r s) (hU : U ⊆ S) :
    Selected g T U (glue g S r s) ↔ Selected g T U r := by
  unfold Selected
  rw [take_glue_left h (fun e he => .inl (inside_mono hU he)),
    take_glue_left h (fun e he => border_left hU he)]

theorem selected_right [DecidableEq (Row E)] {T : Finset V → Row E → Finset (Row E)}
    (hU : Disjoint U S) :
    Selected g T U (glue g S r s) ↔ Selected g T U s := by
  have hnot {e : E} (heU : e ∈ inside g U) : e ∉ inside g S := by
    intro heS
    exact disjoint_left.mp hU (mem_inside.mp heU).1 (mem_inside.mp heS).1
  have hborder {e : E} (heU : e ∈ border g U) : e ∉ inside g S := by
    intro heS
    obtain ⟨h1S, h2S⟩ := mem_inside.mp heS
    by_cases h1U : (g e).1 ∈ U
    · exact disjoint_left.mp hU h1U h1S
    · have h2U : (g e).2 ∈ U := by
        by_contra h2U
        exact mem_border.mp heU (iff_of_false h1U h2U)
      exact disjoint_left.mp hU h2U h2S
  unfold Selected
  rw [take_glue_right (fun e he => hnot he),
    take_glue_right (fun e he => hborder he)]

theorem selected_insert [DecidableEq (Row E)]
    {T : Finset V → Row E → Finset (Row E)} (s : Row E)
    (k : Row E → Finset (Row E)) (h : Same g S r s)
    (hk : r ∈ k (takeEdges (border g S) s))
    (ht : ∀ d, T S d = (k d).image (takeEdges (inside g S))) :
    Selected g T S (glue g S r s) := by
  have hinside : takeEdges (inside g S) (glue g S r s) =
      takeEdges (inside g S) r :=
    take_glue_left h (fun e he => .inl he)
  have hsame : Same g S (glue g S r s) r := glue_same.trans h.symm
  have hborder : takeEdges (border g S) (glue g S r s) =
      takeEdges (border g S) r := take_border.mpr hsame
  have hrs : takeEdges (border g S) r = takeEdges (border g S) s :=
    take_border.mpr h
  unfold Selected
  rw [hinside, hborder, hrs, ht]
  exact mem_image.mpr ⟨r, hk, rfl⟩

#print axioms take_border
#print axioms selected_left
#print axioms selected_right
#print axioms selected_insert

end

end RailBridge.ShorePrice
