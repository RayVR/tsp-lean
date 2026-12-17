import VariableOrder

/-!
# Variable scope of keys and tour steps

For each vertex, a maximum of five variables give the key and the next vertex.
A block direction depends on a maximum of two variables.
Each clause depends on the three variables of its equation.
-/

namespace XorTour
open XorExpansion Node Finset

variable {n : ℕ}

private def blockScope (P : Ports n) : Block n → Finset (Var n)
  | .inl v => {v}
  | .inr (i, _) => {port P i 0, port P i 1}

private theorem blockScope_card_le (P : Ports n) (v : Block n) :
    (blockScope P v).card ≤ 2 := by
  rcases v with v | ⟨i, _⟩
  · simp [blockScope]
  · exact card_le_two

private theorem direction_eq_of_eqOn (P : Ports n) (v : Block n)
    {x y : Var n → Bool} (h : ∀ a ∈ blockScope P v, x a = y a) :
    direction P x v = direction P y v := by
  rcases v with a | ⟨i, p⟩
  · have ha : x a = y a := h a (mem_singleton_self a)
    simp [direction, ha]
  · have h0 : x (port P i 0) = y (port P i 0) :=
      h (port P i 0) (by simp [blockScope])
    have h1 : x (port P i 1) = y (port P i 1) :=
      h (port P i 1) (by simp [blockScope])
    simp [direction, chosen, h0, h1]

private theorem place_eq_of_eqOn_row (P : Ports n) (b : Eqn n → Bool) (q : Clause n)
    {x y : Var n → Bool} (h : ∀ a ∈ row P q.1, x a = y a) :
    place P b x q = place P b y q := by
  have h0 : x (port P q.1 0) = y (port P q.1 0) :=
    h (port P q.1 0) (mem_image_of_mem _ (mem_univ 0))
  have h1 : x (port P q.1 1) = y (port P q.1 1) :=
    h (port P q.1 1) (mem_image_of_mem _ (mem_univ 1))
  have hc : chosen P x q.1 = chosen P y q.1 := by
    simp [chosen, h0, h1]
  simp [place, hc]

private theorem blockScope_subset_row (P : Ports n) (b : Eqn n → Bool)
    {w : Cell n} {q : Clause n} (h : Attach P b w q) :
    blockScope P w.1 ⊆ row P q.1 := by
  rcases w with ⟨v | ⟨i, p⟩, j⟩
  · obtain ⟨t, _, rfl, _⟩ := h
    intro a ha
    rw [blockScope, mem_singleton] at ha
    subst a
    exact mem_image_of_mem _ (mem_univ t)
  · obtain ⟨rfl, _, _⟩ := h
    intro a ha
    simp only [blockScope, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_image_of_mem _ (mem_univ 0)
    · exact mem_image_of_mem _ (mem_univ 1)

private theorem via_eq_of_attach (P : Ports n) (b : Eqn n → Bool)
    {w : Cell n} {q : Clause n} (hq : Attach P b w q)
    {x y : Var n → Bool} (h : ∀ a ∈ row P q.1, x a = y a) (u : Node n) :
    via P b x w u = via P b y w u := by
  have hp : place P b x q = place P b y q := place_eq_of_eqOn_row P b q h
  by_cases hxw : place P b x q = w
  · have hyw : place P b y q = w := hp.symm.trans hxw
    rw [via_eq P b x hxw, via_eq P b y hyw]
  · have hnx : ¬∃ q', place P b x q' = w := by
      rintro ⟨q', hq'⟩
      have heq : q' = q := unique_attach P b (hq' ▸ place_attach P b x q') hq
      exact hxw (heq ▸ hq')
    have hny : ¬∃ q', place P b y q' = w := by
      rintro ⟨q', hq'⟩
      have heq : q' = q := unique_attach P b (hq' ▸ place_attach P b y q') hq
      exact hxw (hp.trans (heq ▸ hq'))
    rw [via_none P b x hnx, via_none P b y hny]

private theorem via_eq_of_no_attach (P : Ports n) (b : Eqn n → Bool)
    {w : Cell n} (hno : ¬∃ q, Attach P b w q)
    (x y : Var n → Bool) (u : Node n) :
    via P b x w u = via P b y w u := by
  have hnx : ¬∃ q, place P b x q = w := fun ⟨q, hq⟩ => hno ⟨q, hq ▸ place_attach P b x q⟩
  have hny : ¬∃ q, place P b y q = w := fun ⟨q, hq⟩ => hno ⟨q, hq ▸ place_attach P b y q⟩
  rw [via_none P b x hnx, via_none P b y hny]

/-- For each vertex, a set of a maximum of five variables determines `key` and `step`. -/
theorem step_scope {n : ℕ} (P : Ports n) (b : Eqn n → Bool) (u : Node n) :
  ∃ S : Finset (Var n), S.card ≤ 5 ∧
    ∀ x y : Var n → Bool, (∀ v ∈ S, x v = y v) →
      key P b x u = key P b y u ∧ step P b x u = step P b y u := by
  cases u with
  | terminal v t =>
    refine ⟨blockScope P v ∪ blockScope P (following v), ?_, ?_⟩
    · have h1 := blockScope_card_le P v
      have h2 := blockScope_card_le P (following v)
      have hu := card_union_le (blockScope P v) (blockScope P (following v))
      omega
    · intro x y h
      have hd1 : direction P x v = direction P y v :=
        direction_eq_of_eqOn P v fun a ha => h a (mem_union_left _ ha)
      have hd2 : direction P x (following v) = direction P y (following v) :=
        direction_eq_of_eqOn P (following v) fun a ha => h a (mem_union_right _ ha)
      simp [key, raw, step, hd1, hd2]
  | guardNode v k =>
    refine ⟨blockScope P v, (blockScope_card_le P v).trans (by decide), ?_⟩
    intro x y h
    have hd : direction P x v = direction P y v := direction_eq_of_eqOn P v h
    simp [key, raw, step, hd]
  | left w =>
    by_cases hq : ∃ q, Attach P b w q
    · obtain ⟨q, hq⟩ := hq
      refine ⟨row P q.1, by rw [row_card]; decide, ?_⟩
      intro x y h
      have hd : direction P x w.1 = direction P y w.1 :=
        direction_eq_of_eqOn P w.1 fun a ha => h a (blockScope_subset_row P b hq ha)
      have hv : via P b x w (right w) = via P b y w (right w) :=
        via_eq_of_attach P b hq h (right w)
      simp [key, raw, step, hd, hv]
    · refine ⟨blockScope P w.1, (blockScope_card_le P w.1).trans (by decide), ?_⟩
      intro x y h
      have hd : direction P x w.1 = direction P y w.1 := direction_eq_of_eqOn P w.1 h
      have hv : via P b x w (right w) = via P b y w (right w) :=
        via_eq_of_no_attach P b hq x y (right w)
      simp [key, raw, step, hd, hv]
  | right w =>
    by_cases hq : ∃ q, Attach P b w q
    · obtain ⟨q, hq⟩ := hq
      refine ⟨row P q.1, by rw [row_card]; decide, ?_⟩
      intro x y h
      have hd : direction P x w.1 = direction P y w.1 :=
        direction_eq_of_eqOn P w.1 fun a ha => h a (blockScope_subset_row P b hq ha)
      have hv : via P b x w (left w) = via P b y w (left w) :=
        via_eq_of_attach P b hq h (left w)
      simp [key, raw, step, hd, hv]
    · refine ⟨blockScope P w.1, (blockScope_card_le P w.1).trans (by decide), ?_⟩
      intro x y h
      have hd : direction P x w.1 = direction P y w.1 := direction_eq_of_eqOn P w.1 h
      have hv : via P b x w (left w) = via P b y w (left w) :=
        via_eq_of_no_attach P b hq x y (left w)
      simp [key, raw, step, hd, hv]
  | clause q =>
    refine ⟨row P q.1, by rw [row_card]; decide, ?_⟩
    intro x y h
    have hp : place P b x q = place P b y q := place_eq_of_eqOn_row P b q h
    have hd : direction P x (place P b x q).1 = direction P y (place P b x q).1 :=
      direction_eq_of_eqOn P (place P b x q).1 fun a ha =>
        h a (blockScope_subset_row P b (place_attach P b x q) ha)
    simp [key, raw, step, ← hp, hd]

#print axioms step_scope

end XorTour
