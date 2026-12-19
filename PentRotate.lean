import PentCompatible

/-!
# Rotation of a pentagon for pinned squares

A rotation puts each pinned cut on a preserved configuration of the pentagon.
-/

namespace SquareAxes

open Finset FractionalCuts Pent

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

private lemma pin_cost (h : OnePentagon v t p x) {i : I} {f : V → Bool}
    (hf : Pins v x i f) : cost (f ∘ p) ≤ 2 := by
  obtain ⟨hprice, hshift, _⟩ := hf
  obtain ⟨d, hd⟩ := (shift_cases (view v f i)).resolve_left hshift
  have hsq := h.squares_cost f {i}
  rw [sum_singleton, hd.share_eq, hprice] at hsq
  have hreal : (cost (f ∘ p) : ℝ) ≤ 2 := by linarith
  exact_mod_cast hreal

private lemma forced_adjacent (h : OnePentagon v t p x) {i : I}
    (hp : Pinned v x i) (hns : ∀ f, Pins v x i f → ¬small (f ∘ p)) :
    ∃ a : Fin 5, ∃ f : V → Bool, Pins v x i f ∧ adjacent a (f ∘ p) := by
  obtain ⟨f, hf⟩ := hp
  rcases cost_cases (pin_cost h hf) with hs | ⟨a, ha | ha⟩
  · exact (hns f hf hs).elim
  · exact ⟨a, f, hf, ha⟩
  · exact ⟨a, fun u => !f u, pin_complement i f hf.1 hf.2.1 hf.2.2, ha⟩

private lemma fin5_indep_cover {P : Fin 5 → Prop}
    (h : ∀ a : Fin 5, P a → ¬P (a + 1)) :
    ∃ r : Fin 5, ∀ a : Fin 5, P a → a = r ∨ a = r + 3 := by
  by_cases hne : ∃ a, P a
  · rcases hne with ⟨a₀, ha₀⟩
    have hcases : ∀ a b : Fin 5,
        a = b ∨ a = b + 1 ∨ a = b + 2 ∨ a = b + 3 ∨ a = b + 4 := by decide
    have hstep : ∀ b : Fin 5,
        (b + 2) + 1 = b + 3 ∧ (b + 4) + 1 = b ∧ (b + 2) + 3 = b := by decide
    obtain ⟨h23, h40, h20⟩ := hstep a₀
    by_cases h2 : P (a₀ + 2)
    · refine ⟨a₀ + 2, fun a ha => ?_⟩
      rcases hcases a a₀ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr h20.symm
      · exact (h a₀ ha₀ ha).elim
      · exact Or.inl rfl
      · exact (h (a₀ + 2) h2 (h23.symm ▸ ha)).elim
      · exact (h (a₀ + 4) ha (h40.symm ▸ ha₀)).elim
    · refine ⟨a₀, fun a ha => ?_⟩
      rcases hcases a a₀ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h a₀ ha₀ ha).elim
      · exact (h2 ha).elim
      · exact Or.inr rfl
      · exact (h (a₀ + 4) ha (h40.symm ▸ ha₀)).elim
  · exact ⟨0, fun a ha => (hne ⟨a, ha⟩).elim⟩

private lemma small_shift {b : Fin 5 → Bool} (r : Fin 5) (h : small b) :
    small (fun k => b (k + r)) := by
  rcases h with ⟨m, c, hm⟩
  exact ⟨m - r, c, fun k hk => hm (k + r) (fun hkr => hk (eq_sub_of_add_eq hkr))⟩

private lemma adjacent_shift {b : Fin 5 → Bool} {a : Fin 5} (r : Fin 5)
    (h : adjacent a b) : adjacent (a - r) (fun k => b (k + r)) := by
  intro k
  dsimp only
  rw [h (k + r)]
  have h1 : (k + r = a) ↔ (k = a - r) := eq_sub_iff_add_eq.symm
  have h2 : (k + r = a + 1) ↔ (k = a - r + 1) := by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
  simp only [h1, h2]

theorem OnePentagon.choose_rotation (h : OnePentagon v t p x) :
    ∃ r : Fin 5, ∀ i, Pinned v x i →
      ∃ f : V → Bool, Pins v x i f ∧ preserves (fun k => f (p (k+r))) := by
  let Forced (i : I) : Prop := Pinned v x i ∧ ∀ k, Pins v x i k → ¬small (k ∘ p)
  have hwit : ∀ i, Forced i → ∃ a : Fin 5, ∃ f : V → Bool, Pins v x i f ∧ adjacent a (f ∘ p) :=
    fun i hi => forced_adjacent h hi.1 hi.2
  let idx (i : I) (hi : Forced i) : Fin 5 := Classical.choose (hwit i hi)
  let wit (i : I) (hi : Forced i) : V → Bool := Classical.choose (Classical.choose_spec (hwit i hi))
  have hspec (i : I) (hi : Forced i) :
      Pins v x i (wit i hi) ∧ adjacent (idx i hi) (wit i hi ∘ p) :=
    Classical.choose_spec (Classical.choose_spec (hwit i hi))
  let Chosen (a : Fin 5) : Prop := ∃ i, ∃ hi : Forced i, idx i hi = a
  have hne_succ : ∀ a : Fin 5, a ≠ a + 1 := by decide
  have hindep : ∀ a : Fin 5, Chosen a → ¬Chosen (a + 1) := by
    rintro a ⟨i, hi, rfl⟩ ⟨j, hj, hja⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hne_succ (idx i hi) hja
    have hcomp := h.compatible hij (hspec i hi).1 (hspec j hj).1
      (hspec i hi).2 (hja ▸ (hspec j hj).2) hi.2 hj.2
    exact hcomp.2 rfl
  obtain ⟨r, hr⟩ := fin5_indep_cover hindep
  refine ⟨r, fun i hi => ?_⟩
  by_cases hs : ∃ f, Pins v x i f ∧ small (f ∘ p)
  · obtain ⟨f, hf, hsm⟩ := hs
    exact ⟨f, hf, small_preserves (small_shift r hsm)⟩
  · push_neg at hs
    have hfi : Forced i := ⟨hi, hs⟩
    have hcov := hr (idx i hfi) ⟨i, hfi, rfl⟩
    refine ⟨wit i hfi, (hspec i hfi).1, pair_preserves ?_ (adjacent_shift r (hspec i hfi).2)⟩
    rcases hcov with h0 | h3
    · left; simp [h0]
    · right; simp [h3]

/-- A rotation changes the first side of the pentagon and keeps all weights. -/
theorem OnePentagon.rotate (h : OnePentagon v t p x) (r : Fin 5) :
    OnePentagon v t (fun i => p (i+r)) x := by
  refine ⟨h.toFrame,h.unique,h.apart,h.tri,h.inj.comp (add_left_injective r),
    fun a b => h.square_ne a (b+r),fun a b => h.tri_ne a (b+r),?_,?_⟩
  · intro i
    rw [add_right_comm i 1 r]
    exact h.pent (i+r)
  intro u w h₁ h₂
  rcases h.support u w h₁ h₂ with he | he | ⟨i,hi⟩
  · exact .inl he
  · exact .inr (.inl he)
  refine .inr (.inr ⟨i-r,?_⟩)
  rwa [add_right_comm (i-r) 1 r,sub_add_cancel]

#print axioms OnePentagon.rotate
#print axioms OnePentagon.choose_rotation

end SquareAxes
