import TriangleSpacingGraph

/-!
# Short cycles and `RootShortFree`

A simple graph that has no 3-cycle and no 4-cycle gives `RootShortFree` at each root edge.
-/

namespace CutParityLaw.Triangles

open SimpleGraph

noncomputable section

variable {V : Type} {G : SimpleGraph V}

private theorem snd_eq_fst_not
    {d : (↥G.edgeSet × Bool) ≃ G.Dart}
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (e : ↥G.edgeSet) (b : Bool) :
    (d (e, b)).snd = (d (e, !b)).fst := by
  rw [ht (e, b)]
  rfl

private theorem adj_ends
    {d : (↥G.edgeSet × Bool) ≃ G.Dart}
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (e : ↥G.edgeSet) (b : Bool) :
    G.Adj (d (e, b)).fst (d (e, !b)).fst := by
  rw [← snd_eq_fst_not ht e b]
  exact (d (e, b)).adj

private theorem edge_eq_of_ends
    {d : (↥G.edgeSet × Bool) ≃ G.Dart}
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    {p : ↥G.edgeSet × Bool} {e : ↥G.edgeSet} {b : Bool}
    (hf : (d p).fst = (d (e, b)).fst)
    (hs : (d p).snd = (d (e, !b)).fst) :
    p.1 = e := by
  apply Subtype.ext
  rw [← he p, ← he (e, b)]
  have hs' : (d p).snd = (d (e, b)).snd := hs.trans (snd_eq_fst_not ht e b).symm
  exact congrArg SimpleGraph.Dart.edge (SimpleGraph.Dart.ext _ _ (Prod.ext hf hs'))

/-- The absence of triangles and squares implies `RootShortFree d r` at each root edge `r`. -/
theorem root_short_free
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (r : ↥G.edgeSet) :
    RootShortFree d r := by
  intro i hir
  by_contra h
  have hside : ∀ b : Bool, ∃ (c : Bool) (p : ↥G.edgeSet × Bool),
      (d p).fst = (d (i, b)).fst ∧ p.1 ≠ i ∧ p.1 ≠ r ∧
        ((d p).fst = (d (r, c)).fst ∨ (d p).snd = (d (r, c)).fst) := by
    intro b
    by_contra hb
    apply h
    refine ⟨b, fun c p hp hpi hpr => ?_⟩
    exact ⟨fun hf => hb ⟨c, p, hp, hpi, hpr, Or.inl hf⟩,
      fun hs => hb ⟨c, p, hp, hpi, hpr, Or.inr hs⟩⟩
  obtain ⟨c₀, p₀, hp₀, hp₀i, hp₀r, hhit₀⟩ := hside false
  obtain ⟨c₁, p₁, hp₁, hp₁i, hp₁r, hhit₁⟩ := hside true
  have huv : G.Adj (d (i, false)).fst (d (i, true)).fst := adj_ends ht i false
  rcases hhit₀ with h₀ | h₀ <;> rcases hhit₁ with h₁ | h₁
  · have hu : (d (i, false)).fst = (d (r, c₀)).fst := hp₀.symm.trans h₀
    have hv : (d (i, true)).fst = (d (r, c₁)).fst := hp₁.symm.trans h₁
    by_cases hc : c₀ = c₁
    · subst hc
      exact huv.ne (hu.trans hv.symm)
    · have hc₁ : c₁ = !c₀ := Bool.eq_not_of_ne (Ne.symm hc)
      have hs : (d (i, false)).snd = (d (r, !c₀)).fst := by
        rw [snd_eq_fst_not ht i false, ← hc₁]
        exact hv
      exact hir (edge_eq_of_ends he ht (p := (i, false)) (e := r) (b := c₀) hu hs)
  · have hu : (d (i, false)).fst = (d (r, c₀)).fst := hp₀.symm.trans h₀
    have hv₁ : G.Adj (d (i, true)).fst (d (r, c₁)).fst := by
      rw [← hp₁, ← h₁]
      exact (d p₁).adj
    by_cases hc : c₀ = c₁
    · subst hc
      have hs : (d p₁).snd = (d (i, !true)).fst := h₁.trans hu.symm
      exact hp₁i (edge_eq_of_ends he ht (p := p₁) (e := i) (b := true) hp₁ hs)
    · have hc₁ : c₁ = !c₀ := Bool.eq_not_of_ne (Ne.symm hc)
      have hr : G.Adj (d (r, c₁)).fst (d (i, false)).fst := by
        rw [hu, hc₁]
        exact (adj_ends ht r c₀).symm
      exact htri _ _ _ huv hv₁ hr
  · have hv : (d (i, true)).fst = (d (r, c₁)).fst := hp₁.symm.trans h₁
    have hu₀ : G.Adj (d (i, false)).fst (d (r, c₀)).fst := by
      rw [← hp₀, ← h₀]
      exact (d p₀).adj
    by_cases hc : c₀ = c₁
    · subst hc
      have hs : (d p₀).snd = (d (i, !false)).fst := h₀.trans hv.symm
      exact hp₀i (edge_eq_of_ends he ht (p := p₀) (e := i) (b := false) hp₀ hs)
    · have hc₀ : c₀ = !c₁ := Bool.eq_not_of_ne hc
      have hr : G.Adj (d (i, true)).fst (d (r, c₀)).fst := by
        rw [hv, hc₀]
        exact adj_ends ht r c₁
      exact htri _ _ _ huv hr hu₀.symm
  · have hu₀ : G.Adj (d (i, false)).fst (d (r, c₀)).fst := by
      rw [← hp₀, ← h₀]
      exact (d p₀).adj
    have hv₁ : G.Adj (d (i, true)).fst (d (r, c₁)).fst := by
      rw [← hp₁, ← h₁]
      exact (d p₁).adj
    by_cases hc : c₀ = c₁
    · subst hc
      exact htri _ _ _ huv hv₁ hu₀.symm
    · have hc₁ : c₁ = !c₀ := Bool.eq_not_of_ne (Ne.symm hc)
      have hc₀ : c₀ = !c₁ := Bool.eq_not_of_ne hc
      have hr : G.Adj (d (r, c₁)).fst (d (r, c₀)).fst := by
        rw [hc₁]
        exact (adj_ends ht r c₀).symm
      have hdiag₁ : (d (i, false)).fst ≠ (d (r, c₁)).fst := by
        intro heq
        have hf : (d p₀).fst = (d (r, c₁)).fst := hp₀.trans heq
        have hs : (d p₀).snd = (d (r, !c₁)).fst := by
          rw [← hc₀]
          exact h₀
        exact hp₀r (edge_eq_of_ends he ht (p := p₀) (e := r) (b := c₁) hf hs)
      have hdiag₂ : (d (i, true)).fst ≠ (d (r, c₀)).fst := by
        intro heq
        have hf : (d p₁).fst = (d (r, c₀)).fst := hp₁.trans heq
        have hs : (d p₁).snd = (d (r, !c₀)).fst := by
          rw [← hc₁]
          exact h₁
        exact hp₁r (edge_eq_of_ends he ht (p := p₁) (e := r) (b := c₀) hf hs)
      exact hfour _ _ _ _ huv hv₁ hr hu₀.symm hdiag₁ hdiag₂

#print axioms root_short_free

end

end CutParityLaw.Triangles
