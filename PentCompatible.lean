import PentPrice

/-!
# Compatible pairs on the pentagon

Two pinned squares do not have adjacent pairs that meet at one vertex of the pentagon.
-/

namespace SquareAxes

open Finset FractionalCuts Pent

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

private lemma shift_const (r : Bool) : shift (fun _ => r) = 0 := by
  have h : ∀ c : Bool, crosses (fun _ => c) false = 0 ∧ crosses (fun _ => c) true = 0 := by
    decide
  simp [shift, (h r).1, (h r).2]

private lemma const_other (h : OnePentagon v t p x) {i : I} {f : V → Bool}
    (hf : Pins v x i f) {a : Fin 5} (ha : adjacent a (f ∘ p))
    {k : I} (hki : k ≠ i) : ∃ c : Bool, ∀ q, view v f k q = c := by
  classical
  obtain ⟨d, hd⟩ := (shift_cases (view v f i)).resolve_left hf.2.1
  have hne : (f ∘ p) a ≠ (f ∘ p) (a + 2) := by
    rw [ha a, ha (a + 2)]
    exact (show ∀ a : Fin 5,
      decide (a = a ∨ a = a + 1) ≠ decide (a + 2 = a ∨ a + 2 = a + 1) by decide) a
  have hcost : (2 : ℝ) ≤ cost (f ∘ p) := by
    exact_mod_cast cost_pos hne
  refine ⟨view v f k (false, false), fun q => Classical.byContradiction fun hq => ?_⟩
  have h2 := h.two_cost f hki
  have hsh := hd.share_eq
  have hpos := share_pos hq
  linarith [hf.1]

private lemma ne_add_one (h : OnePentagon v t p x) {i j : I} (hne : i ≠ j)
    {f g : V → Bool} (hf : Pins v x i f) (hg : Pins v x j g)
    {a b : Fin 5} (ha : adjacent a (f ∘ p)) (hb : adjacent b (g ∘ p))
    (hi : ∀ k, Pins v x i k → ¬small (k ∘ p)) (hj : ∀ k, Pins v x j k → ¬small (k ∘ p)) :
    a ≠ b + 1 := by
  classical
  rintro rfl
  let m : V → Bool := fun w => f w && g w
  let u : V → Bool := fun w => f w || g w
  have hm_pent : ∀ r : Fin 5, (m ∘ p) r = decide (r = b + 1) := by
    intro r
    change (f (p r) && g (p r)) = decide (r = b + 1)
    rw [show f (p r) = decide (r = b + 1 ∨ r = b + 1 + 1) from ha r,
        show g (p r) = decide (r = b ∨ r = b + 1) from hb r]
    exact (show ∀ b r : Fin 5,
      (decide (r = b + 1 ∨ r = b + 1 + 1) && decide (r = b ∨ r = b + 1)) =
        decide (r = b + 1) by decide) b r
  have hu_pent : ∀ r : Fin 5, (u ∘ p) r = decide (r = b ∨ r = b + 1 ∨ r = b + 2) := by
    intro r
    change (f (p r) || g (p r)) = decide (r = b ∨ r = b + 1 ∨ r = b + 2)
    rw [show f (p r) = decide (r = b + 1 ∨ r = b + 1 + 1) from ha r,
        show g (p r) = decide (r = b ∨ r = b + 1) from hb r]
    exact (show ∀ b r : Fin 5,
      (decide (r = b + 1 ∨ r = b + 1 + 1) || decide (r = b ∨ r = b + 1)) =
        decide (r = b ∨ r = b + 1 ∨ r = b + 2) by decide) b r
  have hm_ne : (m ∘ p) (b + 1) ≠ (m ∘ p) b := by
    rw [hm_pent (b + 1), hm_pent b]
    exact (show ∀ b : Fin 5, decide (b + 1 = b + 1) ≠ decide (b = b + 1) by decide) b
  have hu_ne : (u ∘ p) b ≠ (u ∘ p) (b + 3) := by
    rw [hu_pent b, hu_pent (b + 3)]
    exact (show ∀ b : Fin 5,
      decide (b = b ∨ b = b + 1 ∨ b = b + 2) ≠
        decide (b + 3 = b ∨ b + 3 = b + 1 ∨ b + 3 = b + 2) by decide) b
  have hm_small : small (m ∘ p) :=
    ⟨b + 1, false, fun r hr => by rw [hm_pent r]; simp [hr]⟩
  have ⟨hpm, hpu⟩ := h.toFrame.tight_meet_join f g hf.1 hg.1
    ⟨p (b + 1), p b, hm_ne⟩ ⟨p b, p (b + 3), hu_ne⟩
  obtain ⟨di, hdi⟩ := (shift_cases (view v f i)).resolve_left hf.2.1
  obtain ⟨dj, hdj⟩ := (shift_cases (view v g j)).resolve_left hg.2.1
  obtain ⟨cf, hcf⟩ := const_other h hf ha hne.symm
  obtain ⟨cg, hcg⟩ := const_other h hg hb hne
  have hm_other : ∀ k, k ≠ i → k ≠ j → shift (view v m k) = 0 := by
    intro k hki hkj
    obtain ⟨c1, hc1⟩ := const_other h hf ha hki
    obtain ⟨c2, hc2⟩ := const_other h hg hb hkj
    have heq : view v m k = fun _ => c1 && c2 := funext fun q => by
      change (view v f k q && view v g k q) = (c1 && c2)
      rw [hc1 q, hc2 q]
    rw [heq, shift_const]
  cases cf <;> cases cg
  · have hui : view v u i = view v f i := funext fun q => by
      change (view v f i q || view v g i q) = view v f i q
      simp [hcg q]
    have huj : view v u j = view v g j := funext fun q => by
      change (view v f j q || view v g j q) = view v g j q
      simp [hcf q]
    have h2 := h.two_cost u hne
    have hcost : (2 : ℝ) ≤ cost (u ∘ p) := by exact_mod_cast cost_pos hu_ne
    rw [hui, huj, hdi.share_eq, hdj.share_eq] at h2
    linarith
  · have hmi : view v m i = view v f i := funext fun q => by
      change (view v f i q && view v g i q) = view v f i q
      simp [hcg q]
    have hmj : view v m j = fun _ => false := funext fun q => by
      change (view v f j q && view v g j q) = false
      simp [hcf q]
    refine hi m ⟨hpm, by rw [hmi]; exact hf.2.1, fun k hki => ?_⟩ hm_small
    by_cases hkj : k = j
    · subst hkj
      rw [hmj, shift_const]
    · exact hm_other k hki hkj
  · have hmi : view v m i = fun _ => false := funext fun q => by
      change (view v f i q && view v g i q) = false
      simp [hcg q]
    have hmj : view v m j = view v g j := funext fun q => by
      change (view v f j q && view v g j q) = view v g j q
      simp [hcf q]
    refine hj m ⟨hpm, by rw [hmj]; exact hg.2.1, fun k hkj => ?_⟩ hm_small
    by_cases hki : k = i
    · subst hki
      rw [hmi, shift_const]
    · exact hm_other k hki hkj
  · have hmi : view v m i = view v f i := funext fun q => by
      change (view v f i q && view v g i q) = view v f i q
      simp [hcg q]
    have hmj : view v m j = view v g j := funext fun q => by
      change (view v f j q && view v g j q) = view v g j q
      simp [hcf q]
    have h2 := h.two_cost m hne
    have hcost : (2 : ℝ) ≤ cost (m ∘ p) := by exact_mod_cast cost_pos hm_ne
    rw [hmi, hmj, hdi.share_eq, hdj.share_eq] at h2
    linarith

theorem OnePentagon.compatible (h : OnePentagon v t p x) {i j : I} (hne : i ≠ j)
    {f g : V → Bool} (hf : Pins v x i f) (hg : Pins v x j g)
    {a b : Fin 5} (ha : adjacent a (f ∘ p)) (hb : adjacent b (g ∘ p))
    (hi : ∀ k, Pins v x i k → ¬small (k ∘ p)) (hj : ∀ k, Pins v x j k → ¬small (k ∘ p)) :
    a ≠ b + 1 ∧ b ≠ a + 1 :=
  ⟨ne_add_one h hne hf hg ha hb hi hj, ne_add_one h hne.symm hg hf hb ha hj hi⟩

#print axioms OnePentagon.compatible

end SquareAxes
