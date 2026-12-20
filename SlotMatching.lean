import MatchSwitch

/-!
# Slot matching on one fiber

An internal matching on one fiber gives a matching on its slot pairs.
-/

namespace FundamentalMatch

/-- A fiber-connected matching pair gives a connected matching on the slot pairs of `z`. -/
theorem slot_matching {K W F : Type}
    {pi : W → F} {M H : W → W} (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H) (z : F) (w : K → Bool → W)
    (hinj : Function.Injective (Function.uncurry w))
    (hpre : ∀ y, pi y = z ↔ ∃ a t, w a t = y)
    (hh : ∀ a t, H (w a t) = w a (!t)) :
    ∃ P : K × Bool → K × Bool, IsMatching P ∧
      (∀ x, w (P x).1 (P x).2 = M (w x.1 x.2)) ∧
      ∀ f : K → Bool, (∀ x, f (P x).1 = f x.1) → ∀ i j, f i = f j := by
  have hpiw : ∀ a t, pi (w a t) = z := fun a t ↦ (hpre _).2 ⟨a, t, rfl⟩
  have hex : ∀ x : K × Bool, ∃ y : K × Bool, w y.1 y.2 = M (w x.1 x.2) := by
    intro x
    obtain ⟨a, t, h⟩ := (hpre _).1 ((hMi _).trans (hpiw x.1 x.2))
    exact ⟨(a, t), h⟩
  choose P hP using hex
  refine ⟨P, ⟨?_, ?_⟩, hP, ?_⟩
  · intro x
    apply hinj
    change w (P (P x)).1 (P (P x)).2 = w x.1 x.2
    rw [hP, hP, hM.1]
  · intro x hx
    exact hM.2 (w x.1 x.2) (by rw [← hP x, hx])
  · intro f hf i j
    classical
    let b : W → Bool := fun y ↦
      if h : pi y = z then f ((hpre y).1 h).choose else false
    have hbw : ∀ a t, b (w a t) = f a := by
      intro a t
      have h : pi (w a t) = z := hpiw a t
      simp only [b, dif_pos h]
      obtain ⟨t', ht'⟩ := ((hpre (w a t)).1 h).choose_spec
      have heq : (((hpre (w a t)).1 h).choose, t') = (a, t) := hinj ht'
      exact congrArg f (congrArg Prod.fst heq)
    have hbM : Invariant M b := by
      intro y
      by_cases hy : pi y = z
      · obtain ⟨a, t, rfl⟩ := (hpre y).1 hy
        rw [← hP (a, t), hbw, hbw]
        exact hf (a, t)
      · have hMy : pi (M y) ≠ z := by rwa [hMi y]
        simp only [b, dif_neg hy, dif_neg hMy]
    have hbH : Invariant H b := by
      intro y
      by_cases hy : pi y = z
      · obtain ⟨a, t, rfl⟩ := (hpre y).1 hy
        rw [hh a t, hbw, hbw]
      · have hHy : pi (H y) ≠ z := by rwa [hHi y]
        simp only [b, dif_neg hy, dif_neg hHy]
    rw [← hbw i false, ← hbw j false]
    exact hc b hbM hbH _ _ ((hpiw i false).trans (hpiw j false).symm)

#print axioms slot_matching

end FundamentalMatch
