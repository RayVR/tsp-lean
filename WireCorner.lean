import WireAnchors

namespace DirectedGap

/-- Select the border child index for wire end `b`. -/
def border {r : ℕ} [NeZero r] (b : Bool) : Fin r :=
  if b then (0 : Fin r).rev else 0

/-- The two wire ends have different border children. -/
theorem border_injective {r : ℕ} [NeZero r] (hr : 6 ≤ r) :
    Function.Injective (border (r := r)) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have hval := congrArg Fin.val h
    simp [border] at hval
    omega
  · exfalso
    have hval := congrArg Fin.val h
    simp [border] at hval
    omega
  · rfl

/-- This theorem gives a distance limit between a wire end and its border child. -/
theorem wire_corner {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ)
    (c : Ends (Inside r (k + 1)) → Ends (Inside r (k + 1)) → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (wiring r (k + 1) e).1 (wiring r (k + 1) e).2 ≤ (weight r (k + 1) e : ℝ))
    (b t : Bool) :
    c (.inl b) (.inr (border b, .inl t)) + c (.inr (border b, .inl t)) (.inl b) ≤
      4 * (r : ℝ) ^ (k + 1) := by
  have hlast : Fin.last r = ((0 : Fin r).rev).succ := by
    ext
    simp
    omega
  have hout : c (.inl b) (.inr (border b, .inl b)) ≤ (r : ℝ) ^ (k + 1) := by
    cases b
    · have h := he (Sum.inl (false, (0 : Fin r).castSucc))
      rw [show wiring r (k + 1) = block (wiring r k) from rfl,
        show weight r (k + 1) (Sum.inl (false, (0 : Fin r).castSucc)) = r ^ (k + 1) from rfl] at h
      simp only [block, rows, orient, Bool.false_eq_true, if_false, Fin.snoc_castSucc] at h
      simpa [border] using h
    · have h := he (Sum.inl (true, Fin.last r))
      rw [show wiring r (k + 1) = block (wiring r k) from rfl,
        show weight r (k + 1) (Sum.inl (true, Fin.last r)) = r ^ (k + 1) from rfl] at h
      simp only [block, rows, orient, if_true, Fin.snoc_last] at h
      rw [hlast, Fin.cons_succ] at h
      simpa [border] using h
  have hin : c (.inr (border b, .inl (!b))) (.inl b) ≤ (r : ℝ) ^ (k + 1) := by
    cases b
    · have h := he (Sum.inl (true, (0 : Fin r).castSucc))
      rw [show wiring r (k + 1) = block (wiring r k) from rfl,
        show weight r (k + 1) (Sum.inl (true, (0 : Fin r).castSucc)) = r ^ (k + 1) from rfl] at h
      simp only [block, rows, orient, if_true, Fin.snoc_castSucc] at h
      simpa [border] using h
    · have h := he (Sum.inl (false, Fin.last r))
      rw [show wiring r (k + 1) = block (wiring r k) from rfl,
        show weight r (k + 1) (Sum.inl (false, Fin.last r)) = r ^ (k + 1) from rfl] at h
      simp only [block, rows, orient, Bool.false_eq_true, if_false, Fin.snoc_last] at h
      rw [hlast, Fin.cons_succ] at h
      simpa [border] using h
  have hchild : c (.inr (border b, .inl b)) (.inr (border b, .inl (!b))) ≤
      (r + 1) * (r : ℝ) ^ k := by
    let ci : Ends (Inside r k) → Ends (Inside r k) → ℝ :=
      fun u v ↦ c (.inr (border b, u)) (.inr (border b, v))
    have hw := wire_ends hr k ci (fun u ↦ h0 _) (fun u v w ↦ htri _ _ _)
      (fun e ↦ by
        have h := he (Sum.inr (border b, e))
        rw [show wiring r (k + 1) = block (wiring r k) from rfl,
          show weight r (k + 1) (Sum.inr (border b, e)) = weight r k e from rfl] at h
        simpa [block, ci] using h) b
    simpa [ci] using hw
  have hpow : (r : ℝ) ^ k ≤ (r : ℝ) ^ (k + 1) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) ^ k := by positivity
    rw [pow_succ]
    nlinarith
  have hstep : 2 * (r : ℝ) ^ (k + 1) + ((r : ℝ) + 1) * (r : ℝ) ^ k ≤ 4 * (r : ℝ) ^ (k + 1) := by
    have hmul : (r : ℝ) * (r : ℝ) ^ k = (r : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    linarith
  by_cases htb : t = b
  · subst htb
    have h1 := htri (.inr (border t, .inl t)) (.inr (border t, .inl (!t))) (.inl t)
    linarith
  · have htn : t = !b := by
      cases b <;> cases t <;> simp_all
    subst htn
    have h1 := htri (.inl b) (.inr (border b, .inl b)) (.inr (border b, .inl (!b)))
    linarith

/-- This theorem gives a linear distance limit between the left end and leaf `i`. -/
theorem leaf_near {r : ℕ} [NeZero r]
    (c : Ends (Inside r 0) → Ends (Inside r 0) → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (wiring r 0 e).1 (wiring r 0 e).2 ≤ (weight r 0 e : ℝ))
    (i : Fin r) :
    c (.inl false) (.inr i) + c (.inr i) (.inl false) ≤ 2 * ((i.val : ℝ) + 1) := by
  let _ := h0
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
      have h0eq : (⟨0, hn⟩ : Fin r).castSucc = 0 := rfl
      have hfwd := he (false, (⟨0, hn⟩ : Fin r).castSucc)
      have hbwd := he (true, (⟨0, hn⟩ : Fin r).castSucc)
      rw [show wiring r 0 = rows (fun j _ ↦ j) from rfl,
        show weight r 0 = fun _ ↦ 1 from rfl] at hfwd hbwd
      simp only [rows, orient, Bool.false_eq_true, if_false, if_true, Fin.snoc_castSucc] at hfwd hbwd
      rw [h0eq, Fin.cons_zero] at hfwd hbwd
      norm_num at hfwd hbwd ⊢
      linarith
  | succ n ih =>
      have hprev : n < r := Nat.lt_of_succ_lt hn
      have hih := ih hprev
      have hsucc : (⟨n + 1, hn⟩ : Fin r).castSucc = (⟨n, hprev⟩ : Fin r).succ := rfl
      have hfwd := he (false, (⟨n + 1, hn⟩ : Fin r).castSucc)
      have hbwd := he (true, (⟨n + 1, hn⟩ : Fin r).castSucc)
      rw [show wiring r 0 = rows (fun j _ ↦ j) from rfl,
        show weight r 0 = fun _ ↦ 1 from rfl] at hfwd hbwd
      simp only [rows, orient, Bool.false_eq_true, if_false, if_true, Fin.snoc_castSucc] at hfwd hbwd
      rw [hsucc, Fin.cons_succ] at hfwd hbwd
      norm_num at hfwd hbwd
      have h1 := htri (.inl false) (.inr ⟨n, hprev⟩) (.inr ⟨n + 1, hn⟩)
      have h2 := htri (.inr ⟨n + 1, hn⟩) (.inr ⟨n, hprev⟩) (.inl false)
      push_cast at hih ⊢
      linarith

#print axioms border_injective
#print axioms wire_corner
#print axioms leaf_near

end DirectedGap
