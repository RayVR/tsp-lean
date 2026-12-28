import CubicShores.Wiring

/-!
# Three matchings with six exits

Only four-edge cuts contained in perfect matchings require a
compatibility test. For the resulting coloring, each cut contained
in one color has even size and at least six edges.
-/

namespace CubicShores
open Finset RailBridge
open Hexagon (Wiring Slot)

variable {V E : Type} [DecidableEq E] {w : Wiring V E} {z : V → Bool}
    {b : Bool} {e : E} {X Y : Finset E}

variable [Fintype E]

/-- The entire cut is a subset of some perfect matching. -/
def Test (w : Wiring V E) (f : V → Bool) : Prop :=
  boundary w.ends f = 4 ∧ ∃ M : Finset E, (∀ v, ∃! i, w.edge v i ∈ M) ∧
    ∀ e ∉ M, f (w.ends e).1 = f (w.ends e).2

/-- One of the four intersections of the two cuts is empty. -/
def Noncrossing (w : Wiring V E) : Prop :=
  ∀ f g, Test w f → Test w g → ∃ r s, ∀ v, f v = r → g v ≠ s

private def requests (w : Wiring V E) (z : V → Bool) (X Y : Finset E) : Prop :=
  ∃ f, Test w f ∧ X = shore w z f true ∧ Y = shore w z f false

private theorem tests (h : Noncrossing w) (z : V → Bool) : Family univ (requests w z) := by
  rintro _ _ _ _ ⟨f,hf,rfl,rfl⟩ ⟨g,hg,rfl,rfl⟩
  obtain ⟨r,s,h⟩ := h f g hf hg
  cases r <;> cases s
  · refine .inr (.inr (.inl ⟨?_,?_⟩)) <;>
      intro e he <;> simp only [mem_sdiff,mem_shore] at he ⊢
    all_goals
      by_contra hn
      exact h _ (Bool.eq_false_iff.mpr hn) (Bool.eq_false_iff.mpr he.2)
  · refine .inl ⟨?_,?_⟩ <;> intro e he <;> simp only [mem_shore] at he ⊢
    all_goals
      by_contra hn
      exact h _ (Bool.eq_false_iff.mpr hn) he
  · refine .inr (.inr (.inr ⟨?_,?_⟩)) <;> intro e he <;>
      simp only [mem_sdiff,mem_shore] at he ⊢
    all_goals exact ⟨he.1,fun hv => h _ hv (Bool.eq_false_iff.mpr he.2)⟩
  exact .inr (.inl ⟨fun _ he => mem_sdiff.mpr ⟨mem_univ _,fun hv =>
    h _ (mem_shore.mp hv) (mem_shore.mp he)⟩,fun _ he => mem_sdiff.mpr ⟨mem_univ _,fun hv =>
      h _ (mem_shore.mp hv) (mem_shore.mp he)⟩⟩)

omit [Fintype E] in
theorem mono_even {A : Finset E} {p q : E → Finset E} {c : E → Fin 3}
    (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hc : Tait A p q c) (i : Fin 3) (hi : ∀ e ∈ rim X Y, c e = i) :
    width X Y = 2 * (X \ Y).card := by
  have ha := color_difference h hx hy hc i
  rw [filter_true_of_mem (fun e he => hi e (mem_union_left _ he)),
    filter_true_of_mem (fun e he => hi e (mem_union_right _ he))] at ha
  obtain ⟨h₁,h₂⟩ := side_count X Y
  unfold width
  omega

theorem Bipartite.matching (hz : Bipartite w z) {c : E → Fin 3}
    (hc : Tait univ (star w z true) (star w z false) c) (i : Fin 3) (v : V) :
    ∃! j, c (w.edge v j) = i := by
  have hh : Colors univ (star w z (z v)) c := by
    cases z v
    · exact hc.2
    exact hc.1
  have hp := hh (mem_univ (w.edge v 0)) i
  rw [star,hz.edge] at hp
  obtain ⟨e,⟨he,hi⟩,hu⟩ := hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact ⟨j,hi,fun k hk => w.edge_injective v (hu _ ⟨mem_image_of_mem _ (mem_univ _),hk⟩)⟩

theorem six_exits (hz : Bipartite w z) (hn : Noncrossing w)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    ∃ c : E → Fin 3, (∀ i v, ∃! j, c (w.edge v j) = i) ∧
      ∀ i f, PathSubtour.Nonconstant f →
      (∀ e, c e ≠ i → f (w.ends e).1 = f (w.ends e).2) → 6 ≤ boundary w.ends f := by
  have h := hz.cubic hc
  obtain ⟨c,ht,hp⟩ := protect h (tests hn z)
  have hm := hz.matching ht
  refine ⟨c,hm,?_⟩
  intro i f hf hcut
  have hi : ∀ e ∈ rim (shore w z f true) (shore w z f false), c e = i := by
    intro e he
    by_contra hn'
    exact (cut_iff w z f e).mp he (hcut e hn')
  have he := mono_even h (hz.side f true) (hz.side f false) ht i hi
  rw [cut_size] at he
  have h₃ := hc f hf
  by_contra h₆
  have h₄ : boundary w.ends f = 4 := by omega
  have hs : Test w f := by
    refine ⟨h₄,univ.filter (fun e => c e = i),?_,?_⟩
    · exact fun v => by simpa using hm i v
    exact fun e he => hcut e (fun he' => he (mem_filter.mpr ⟨mem_univ _,he'⟩))
  exact hp ⟨f,hs,rfl,rfl⟩ (hz.side f true) (hz.side f false) ((cut_size w z f).trans h₄) i hi

#print axioms six_exits

end CubicShores
