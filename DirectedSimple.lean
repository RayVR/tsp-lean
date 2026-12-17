import DirectedNetwork

/-!
The directed network has distinct arcs and no loops.
-/

namespace DirectedGap

private def endRank {r : ℕ} {V : Type} (pos : V → Fin r) : Ends V → ℕ
  | .inl false => 0
  | .inl true => r + 1
  | .inr v => (pos v).val + 1

private theorem rank_cons {r : ℕ} {V : Type} (pos : V → Fin r)
    (pin : Fin r → Bool → V) (hpin : ∀ i b, pos (pin i b) = i)
    (b : Bool) (i : Fin (r + 1)) :
    endRank pos ((Fin.cons (Sum.inl false : Ends V)
      (fun j ↦ (Sum.inr (pin j b) : Ends V)) : Fin (r + 1) → Ends V) i) = i.val := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [endRank]
  · simp [endRank, hpin]

private theorem rank_snoc {r : ℕ} {V : Type} (pos : V → Fin r)
    (pin : Fin r → Bool → V) (hpin : ∀ i b, pos (pin i b) = i)
    (b : Bool) (i : Fin (r + 1)) :
    endRank pos ((Fin.snoc (fun j ↦ (Sum.inr (pin j b) : Ends V))
      (Sum.inl true : Ends V) : Fin (r + 1) → Ends V) i) = i.val + 1 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [endRank]
  · simp [endRank, hpin]

private theorem rows_ranks {r : ℕ} {V : Type} (pos : V → Fin r)
    (pin : Fin r → Bool → V) (hpin : ∀ i b, pos (pin i b) = i)
    (e : Step r) :
    (endRank pos (rows pin e).1, endRank pos (rows pin e).2) =
      if e.1 then (e.2.val + 1, e.2.val) else (e.2.val, e.2.val + 1) := by
  rcases e with ⟨b, i⟩
  cases b <;> simp [rows, orient, rank_cons pos pin hpin, rank_snoc pos pin hpin]

private theorem rows_injective {r : ℕ} {V : Type} (pos : V → Fin r)
    (pin : Fin r → Bool → V) (hpin : ∀ i b, pos (pin i b) = i) :
    Function.Injective (rows pin) := by
  intro e f hef
  have hrank := congrArg
    (fun q ↦ (endRank pos q.1, endRank pos q.2)) hef
  change (endRank pos (rows pin e).1, endRank pos (rows pin e).2) =
    (endRank pos (rows pin f).1, endRank pos (rows pin f).2) at hrank
  rw [rows_ranks pos pin hpin, rows_ranks pos pin hpin] at hrank
  rcases e with ⟨b, i⟩
  rcases f with ⟨c, j⟩
  cases b <;> cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    if_false, if_true, Prod.mk.injEq] at hrank ⊢
  · exact ⟨True.intro, Fin.ext hrank.1⟩
  · omega
  · omega
  · refine ⟨True.intro, Fin.ext ?_⟩
    omega

private theorem rows_ne {r : ℕ} {V : Type} (pos : V → Fin r)
    (pin : Fin r → Bool → V) (hpin : ∀ i b, pos (pin i b) = i)
    (e : Step r) : (rows pin e).1 ≠ (rows pin e).2 := by
  intro he
  rcases e with ⟨b, i⟩
  have hp := rows_ranks pos pin hpin (b, i)
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  have he' := congrArg (endRank pos) he
  cases b <;> simp only [Bool.false_eq_true, if_false, Bool.true_eq_false,
    if_true] at h1 h2 <;> omega

private theorem block_injective {r : ℕ} {V E : Type}
    (g : E → Ends V × Ends V) (hg : Function.Injective g) :
    Function.Injective (block (r := r) g) := by
  let pos : Children r V → Fin r := Prod.fst
  have hpin : ∀ i b, pos (i, Sum.inl b) = i := fun _ _ ↦ rfl
  intro e f hef
  rcases e with e | ⟨i, e⟩
  · rcases f with f | ⟨j, f⟩
    · exact congrArg Sum.inl (rows_injective pos (fun i b ↦ (i, Sum.inl b)) hpin hef)
    · have hrank := congrArg
        (fun q ↦ (endRank pos q.1, endRank pos q.2)) hef
      change (endRank pos (rows (fun i b ↦ (i, Sum.inl b)) e).1,
        endRank pos (rows (fun i b ↦ (i, Sum.inl b)) e).2) =
          (j.val + 1, j.val + 1) at hrank
      rw [rows_ranks pos (fun i b ↦ (i, Sum.inl b)) hpin] at hrank
      rcases e with ⟨b, t⟩
      cases b <;> simp [block, endRank] at hrank <;> omega
  · rcases f with f | ⟨j, f⟩
    · have hrank := congrArg
        (fun q ↦ (endRank pos q.1, endRank pos q.2)) hef
      change (i.val + 1, i.val + 1) =
        (endRank pos (rows (fun i b ↦ (i, Sum.inl b)) f).1,
          endRank pos (rows (fun i b ↦ (i, Sum.inl b)) f).2) at hrank
      rw [rows_ranks pos (fun i b ↦ (i, Sum.inl b)) hpin] at hrank
      rcases f with ⟨b, t⟩
      cases b <;> simp [block, endRank] at hrank <;> omega
    · simp only [block, Prod.mk.injEq, Sum.inr.injEq] at hef
      obtain ⟨⟨hij, h1⟩, ⟨_, h2⟩⟩ := hef
      apply congrArg Sum.inr
      apply Prod.ext hij
      exact hg (Prod.ext h1 h2)

private theorem block_ne {r : ℕ} {V E : Type}
    (g : E → Ends V × Ends V) (hne : ∀ e, (g e).1 ≠ (g e).2)
    (e : Bundle r E) : (block g e).1 ≠ (block g e).2 := by
  let pos : Children r V → Fin r := Prod.fst
  have hpin : ∀ i b, pos (i, Sum.inl b) = i := fun _ _ ↦ rfl
  rcases e with e | ⟨i, e⟩
  · exact rows_ne pos (fun i b ↦ (i, Sum.inl b)) hpin e
  · intro h
    exact hne e (by simpa [block] using h)

private theorem wiring_injective (r : ℕ) :
    ∀ k, Function.Injective (wiring r k)
  | 0 => rows_injective id (fun i _ ↦ i) (fun _ _ ↦ rfl)
  | k + 1 => block_injective (wiring r k) (wiring_injective r k)

private theorem wiring_ne (r : ℕ) :
    ∀ k (e : Wire r k), (wiring r k e).1 ≠ (wiring r k e).2
  | 0, e => rows_ne id (fun i _ ↦ i) (fun _ _ ↦ rfl) e
  | k + 1, e => block_ne (wiring r k) (wiring_ne r k) e

private theorem ring_injective {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {V E : Type} (g : E → Ends V × Ends V) (hg : Function.Injective g) :
    Function.Injective (ring (r := r) g) := by
  letI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have hstep (i : Fin r) : i ≠ i + 1 := by
    intro h
    have hz : (0 : Fin r) = 1 := by
      apply add_left_cancel (a := i)
      simp only [add_zero]
      exact h
    exact zero_ne_one hz
  intro e f hef
  rcases e with ⟨b, i⟩ | ⟨i, e⟩
  · rcases f with ⟨c, j⟩ | ⟨j, f⟩
    · cases b <;> cases c <;> simp [ring, orient] at hef ⊢
      all_goals assumption
    · have hp := congrArg (fun q ↦ (q.1.1, q.2.1)) hef
      cases b <;> simp [ring, orient] at hp
      · exact (hstep i (hp.1.trans hp.2.symm)).elim
      · exact (hstep i (hp.2.trans hp.1.symm)).elim
  · rcases f with ⟨c, j⟩ | ⟨j, f⟩
    · have hp := congrArg (fun q ↦ (q.1.1, q.2.1)) hef
      cases c <;> simp [ring, orient] at hp
      · exact (hstep j (hp.1.symm.trans hp.2)).elim
      · exact (hstep j (hp.2.symm.trans hp.1)).elim
    · simp only [ring, Prod.mk.injEq] at hef
      obtain ⟨⟨hij, h1⟩, ⟨_, h2⟩⟩ := hef
      apply congrArg Sum.inr
      apply Prod.ext hij
      exact hg (Prod.ext h1 h2)

private theorem ring_ne {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {V E : Type} (g : E → Ends V × Ends V)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (e : TopBundle r E) :
    (ring g e).1 ≠ (ring g e).2 := by
  letI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have hstep (i : Fin r) : i ≠ i + 1 := by
    intro h
    have hz : (0 : Fin r) = 1 := by
      apply add_left_cancel (a := i)
      simp only [add_zero]
      exact h
    exact zero_ne_one hz
  rcases e with ⟨b, i⟩ | ⟨i, e⟩
  · intro h
    have hp := congrArg Prod.fst h
    cases b <;> simp [ring, orient] at hp
  · intro h
    exact hg e (by simpa [ring] using congrArg Prod.snd h)

/-- Different arc labels give different directed arcs. -/
theorem network_injective {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ) :
    Function.Injective (network r k) := by
  exact ring_injective (by omega) (wiring r k) (wiring_injective r k)

/-- Each directed arc has two different endpoints. -/
theorem network_ne {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ) (e : Arc r k) :
    (network r k e).1 ≠ (network r k e).2 := by
  exact ring_ne (by omega) (wiring r k) (wiring_ne r k) e

#print axioms network_injective
#print axioms network_ne

end DirectedGap
