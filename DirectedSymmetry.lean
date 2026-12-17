import DirectedMoments

/-!
If `6 ≤ r`, the matrix `moment r k` is symmetric.
Each diagonal entry is `6`.
Each entry is between `2` and `6`.
-/

namespace DirectedGap

variable {r : ℕ} {I E : Type}

theorem boundary_none_left (t : Bool) (d : Option Bool) :
    boundary t none d = if t then 3 else 4 := by
  simp [boundary]

theorem boundary_none_right (t : Bool) (f : Option Bool) :
    boundary t f none = if t then 3 else 4 := by
  cases f <;> simp [boundary]

theorem boundary_some (t : Bool) (f : Option Bool) (b : Bool) :
    boundary t f (some b) =
      if f = some b then (if t then 5 else 2) else (if t then 3 else 4) := by
  cases f with
  | none => simp [boundary]
  | some c =>
    by_cases h : c = b <;> simp [boundary, h]

theorem boundary_bounds (t : Bool) (f d : Option Bool) :
    2 ≤ boundary t f d ∧ boundary t f d ≤ 6 := by
  unfold boundary
  split_ifs <;> omega

variable [DecidableEq I]

theorem pattern_entry_bounds (pat : Pattern I) (b : Bool) (j : I) :
    2 ≤ pat.entry b j ∧ pat.entry b j ≤ 6 := by
  cases pat with
  | onArc c k =>
    simp only [Pattern.entry]
    split_ifs <;> omega
  | onPort k =>
    simp only [Pattern.entry]
    split_ifs <;> omega
  | flat t f =>
    exact boundary_bounds t f (some b)

theorem pattern_onArc_symm (b₁ b₂ : Bool) (j₁ j₂ : I) :
    (Pattern.onArc b₁ j₁).entry b₂ j₂ = (Pattern.onArc b₂ j₂).entry b₁ j₁ := by
  simp only [Pattern.entry]
  by_cases hb : b₁ = b₂ <;> by_cases hj : j₁ = j₂ <;> simp [hb, hj, eq_comm]

/-- The boundary weight for two direct child arcs is symmetric. -/
theorem peer_boundary_symm {p : Fin r → Bool → I} (hp : Ports p)
    (i₁ i₂ : Fin r) (d₁ d₂ : Option Bool) :
    boundary true (d₁.bind (fun b => face p i₂ (p i₁ b))) d₂ =
      boundary true (d₂.bind (fun b => face p i₁ (p i₂ b))) d₁ := by
  cases d₁ with
  | none => simp [boundary_none_left, boundary_none_right]
  | some b₁ =>
    cases d₂ with
    | none => simp [boundary_none_left, boundary_none_right]
    | some b₂ =>
      dsimp only [Option.bind]
      simp only [boundary_some, face_iff hp]
      by_cases h : p i₂ b₂ = p i₁ b₁
      · simp [h]
      · simp [h, Ne.symm h]

/-- An external row of `liftRow` gives `boundary` on `direct`. -/
theorem liftRow_outside {p : Fin r → Bool → I} {d : E → Option Bool}
    {row : Index E → E → ℕ}
    (hout : ∀ t f e, row (.outside t f) e = boundary t f (d e))
    (t : Bool) (f : Option Bool) (e : Layer r I E) :
    liftRow p d row (.outside t f) e = boundary t f (direct e) := by
  rcases e with ⟨b, j⟩ | ⟨i, e⟩
  · rfl
  · simp [liftRow, child, direct, hout, boundary_none_left, boundary_none_right]

/-- If `p` has `Ports` and `row` obeys the inductive properties, the local matrix of `liftRow` is symmetric. -/
theorem liftRow_symm {p : Fin r → Bool → I} {d : E → Option Bool}
    {row : Index E → E → ℕ} (hp : Ports p)
    (hout : ∀ t f e, row (.outside t f) e = boundary t f (d e))
    (hsym : ∀ e₁ e₂, row (.localArc e₁) e₂ = row (.localArc e₂) e₁)
    (e₁ e₂ : Layer r I E) :
    liftRow p d row (.localArc e₁) e₂ = liftRow p d row (.localArc e₂) e₁ := by
  rcases e₁ with ⟨b₁, j₁⟩ | ⟨i₁, e₁⟩ <;> rcases e₂ with ⟨b₂, j₂⟩ | ⟨i₂, e₂⟩
  · exact pattern_onArc_symm b₁ b₂ j₁ j₂
  · simp only [liftRow, pattern, child, hout]
    cases hd : d e₂ with
    | none => simp [Pattern.entry, boundary_none_left, boundary_none_right]
    | some c => simp [Pattern.entry, boundary_some, face_iff hp]
  · simp only [liftRow, pattern, child, hout]
    cases hd : d e₁ with
    | none => simp [Pattern.entry, boundary_none_left, boundary_none_right]
    | some c => simp [Pattern.entry, boundary_some, face_iff hp]
  · simp only [liftRow, child]
    by_cases hi : i₁ = i₂
    · subst hi
      simp [hsym]
    · have hi' : i₂ ≠ i₁ := Ne.symm hi
      simp only [hi, hi', ↓reduceIte, hout]
      exact peer_boundary_symm hp i₁ i₂ (d e₁) (d e₂)

/-- Each diagonal entry of `liftRow` is `6`. -/
theorem liftRow_diag {p : Fin r → Bool → I} {d : E → Option Bool}
    {row : Index E → E → ℕ}
    (hdiag : ∀ e, row (.localArc e) e = 6)
    (e : Layer r I E) :
    liftRow p d row (.localArc e) e = 6 := by
  rcases e with ⟨b, j⟩ | ⟨i, e⟩
  · simp [liftRow, pattern, Pattern.entry]
  · simp [liftRow, child, hdiag]

/-- Each entry of `liftRow` is between `2` and `6`. -/
theorem liftRow_bounds {p : Fin r → Bool → I} {d : E → Option Bool}
    {row : Index E → E → ℕ}
    (hb : ∀ q e, 2 ≤ row q e ∧ row q e ≤ 6)
    (q : Index (Layer r I E)) (e : Layer r I E) :
    2 ≤ liftRow p d row q e ∧ liftRow p d row q e ≤ 6 := by
  rcases e with ⟨b, j⟩ | ⟨i, e⟩
  · exact pattern_entry_bounds (pattern p d q) b j
  · exact hb (child p d q i) e

/-- Each external row of `entry r k` gives `boundary` on `direction r k`. -/
theorem entry_outside (r k : ℕ) (t : Bool) (f : Option Bool) (e : Wire r k) :
    entry r k (.outside t f) e = boundary t f (direction r k e) := by
  induction k generalizing t f with
  | zero => rfl
  | succ k ih => exact liftRow_outside ih t f e

/-- The local matrix of `entry r k` is symmetric. -/
theorem entry_symm (r k : ℕ) (e₁ e₂ : Wire r k) :
    entry r k (.localArc e₁) e₂ = entry r k (.localArc e₂) e₁ := by
  induction k with
  | zero =>
    rcases e₁ with ⟨b₁, j₁⟩
    rcases e₂ with ⟨b₂, j₂⟩
    exact pattern_onArc_symm b₁ b₂ j₁ j₂
  | succ k ih =>
    exact liftRow_symm (slot_ports r) (entry_outside r k) ih e₁ e₂

/-- Each diagonal entry of `entry r k` is `6`. -/
theorem entry_diag (r k : ℕ) (e : Wire r k) :
    entry r k (.localArc e) e = 6 := by
  induction k with
  | zero =>
    rcases e with ⟨b, j⟩
    simp [entry, basePattern, Pattern.entry]
  | succ k ih => exact liftRow_diag ih e

/-- Each entry of `entry r k` is between `2` and `6`. -/
theorem entry_bounds (r k : ℕ) (q : Index (Wire r k)) (e : Wire r k) :
    2 ≤ entry r k q e ∧ entry r k q e ≤ 6 := by
  induction k with
  | zero => exact pattern_entry_bounds (basePattern q) e.1 e.2
  | succ k ih => exact liftRow_bounds ih q e

/-- If `6 ≤ r`, the matrix `moment r k` is symmetric. -/
theorem moment_symm (r k : ℕ) [NeZero r] (hr : 6 ≤ r) (e₁ e₂ : Arc r k) :
    moment r k e₁ e₂ = moment r k e₂ e₁ :=
  liftRow_symm (cyclic_ports hr) (entry_outside r k) (entry_symm r k) e₁ e₂

/-- Each diagonal entry of `moment r k` is `6`. -/
theorem moment_diag (r k : ℕ) [NeZero r] (e : Arc r k) :
    moment r k e e = 6 :=
  liftRow_diag (entry_diag r k) e

/-- Each entry of `moment r k` is between `2` and `6`. -/
theorem moment_bounds (r k : ℕ) [NeZero r] (e₁ e₂ : Arc r k) :
    2 ≤ moment r k e₁ e₂ ∧ moment r k e₁ e₂ ≤ 6 :=
  liftRow_bounds (entry_bounds r k) (.localArc e₁) e₂

#print axioms moment_symm
#print axioms moment_diag
#print axioms moment_bounds

end DirectedGap
