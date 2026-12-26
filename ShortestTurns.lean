import PortOffsets

/-!
# All pairs of successive support edges give shortest paths

The edges longer than one form an induced matching. A path of
three edges also has minimum length when its middle edge is long.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V A : Type}

/-- For two consecutive steps, at most one edge is long. For three
consecutive steps the first and last cannot both be long. -/
def ShortestTurns (y : V → V → ℝ) (f : V → V → ℕ) : Prop :=
  (∀ i j k, 0 < y i j → 0 < y j k → i ≠ k →
    (f i j = 1 ∨ f j k = 1) ∧ f i k = f i j + f j k) ∧
  (∀ i j k l, 0 < y i j → 0 < y j k → 0 < y k l → i ≠ k → j ≠ l →
    (f i j = 1 ∨ f k l = 1) ∧
      (1 < f j k → f i l = f i j + f j k + f k l))

variable [Fintype A] {k K r : ℕ} {u : V → A → ℕ}
    {tag : A → Option (PortName k)} {m : PortSite V k → PortSite V k}

theorem box_pos {v w : V} (hu : Function.Injective u) (hne : v ≠ w) :
    0 < boxDist u v w := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (mt (@hu v w) hne)
  exact (Nat.dist_pos_of_ne ha).trans_le (box_coord u v w a)

/-- Near points must have the same projection. -/
theorem port_close (hu : Function.Injective u) (hr : r + 2 ≤ K)
    {i j : PortSite V k} (h : boxDist (portPoint K u tag m) i j < r) :
    i.1 = j.1 := by
  by_contra hn
  have := (Nat.le_mul_of_pos_right K (box_pos hu hn)).trans
    (port_bounds (u := u) (m := m) (tag := tag) i j).2
  omega

theorem port_turns [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {y : PortSite V k → PortSite V k → ℝ} (hy : SubtourFeasible y)
    (he : ∀ i j, 0 < y i j → (i.1 = j.1 ∧ i.2.isRight ≠ j.2.isRight) ∨
      (0 < x i.1 j.1 ∧ i.2.isRight = true ∧ j.2.isRight = true ∧ m i = j ∧ m j = i))
    (hK : 4 ≤ K) (hu : Function.Injective u)
    (ht : ∀ t, ∃ a, tag a = some t)
    (hg : ∀ v w, 0 < x v w → ∀ a, tag a ≠ none →
      Nat.dist (u v a) (u w a) < boxDist u v w) :
    ShortestTurns y (boxDist (portPoint K u tag m)) ∧
    ∀ i j, 0 < y i j → i.1 = j.1 → boxDist (portPoint K u tag m) i j = 1 := by
  let D := boxDist (portPoint K u tag m)
  have diff {v w} (h : 0 < x v w) : v ≠ w := by
    rintro rfl
    rw [hx.diag_zero] at h
    exact lt_irrefl _ h
  have rev {i j} (h : 0 < y i j) : 0 < y j i := by rwa [hy.symm]
  have sym (i j) : D i j = D j i := box_symm _ _ _
  have small {i j} (h : 0 < y i j) (hs : i.1 = j.1) :
      D i j = 1 ∧ i.2.isRight ≠ j.2.isRight := by
    have hn : i ≠ j := by
      rintro rfl
      rw [hy.diag_zero] at h
      exact lt_irrefl _ h
    rcases he i j h with h'|h'
    · exact ⟨(port_same ht hs hn).trans (if_neg h'.2),h'.2⟩
    exact (diff h'.1 hs).elim
  have large {i j} (h : 0 < y i j) (hs : i.1 ≠ j.1) :
      0 < x i.1 j.1 ∧ i.2.isRight = true ∧ j.2.isRight = true ∧ m i = j ∧ m j = i ∧
        D i j + 2 = K * boxDist u i.1 j.1 := by
    rcases he i j h with h'|⟨h',hi,hj,hij,hji⟩
    · exact (hs h'.1).elim
    have hd := port_across (m := m) (i := i) (j := j) hK (hg _ _ h') (box_pos hu hs)
      (fun _ => by rw [hij]) (fun _ => by rw [hji])
    exact ⟨h',hi,hj,hij,hji,by simpa [hi,hj,D,Nat.add_assoc] using hd⟩
  have neighbor {i j l} (h : 0 < y i j) (hs : i.1 ≠ j.1)
      (hl : 0 < y j l) (hn : i ≠ l) :
      j.1 = l.1 ∧ l.2.isRight = false ∧ D j l = 1 := by
    obtain ⟨_,_,hj,_,hji,_⟩ := large h hs
    rcases he _ _ hl with h'|h'
    · have hb := h'.2
      rw [hj] at hb
      exact ⟨h'.1,by simpa using Ne.symm hb,(small hl h'.1).1⟩
    exact (hn (hji.symm.trans h'.2.2.2.1)).elim
  have long_short {i j l} (h : 0 < y i j) (hs : i.1 ≠ j.1)
      (hl : 0 < y j l) (hn : i ≠ l) :
      D j l = 1 ∧ D i l = D i j + D j l := by
    obtain ⟨h',hi,_,hm,_,hd⟩ := large h hs
    obtain ⟨heq,hb,h₁⟩ := neighbor h hs hl hn
    have hl' : 0 < x i.1 l.1 := by rwa [← heq]
    have hd' := port_across (m := m) (i := i) (j := l) hK (hg _ _ hl')
      (box_pos hu (diff hl')) (fun _ => by rw [hm,heq]) (by simp [hb])
    rw [← heq,hi,hb,← hd] at hd'
    change D i l + 1 + 0 = _ at hd'
    exact ⟨h₁,by omega⟩
  refine ⟨⟨?_,?_⟩,fun _ _ h hs => (small h hs).1⟩
  · intro i j l h hl hn
    by_cases h₁ : i.1 = j.1
    · by_cases h₂ : j.1 = l.1
      · obtain ⟨hij,hi⟩ := small h h₁
        obtain ⟨hjl,hl'⟩ := small hl h₂
        have hb : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
        have heq := hb _ _ _ hi hl'
        refine ⟨.inl hij,?_⟩
        change D i l = D i j + D j l
        rw [hij,hjl]
        exact (port_same ht (h₁.trans h₂) hn).trans (if_pos heq)
      obtain ⟨hp,hc⟩ := long_short (rev hl) (Ne.symm h₂) (rev h) (Ne.symm hn)
      rw [sym l i,sym l j,sym j i,add_comm] at hc
      exact ⟨.inl ((sym i j).trans hp),hc⟩
    obtain ⟨hp,hc⟩ := long_short h h₁ hl hn
    exact ⟨.inr hp,hc⟩
  intro i j l s h hl hs hn hn'
  by_cases heq : j.1 = l.1
  · obtain ⟨h₁,h₂⟩ := small hl heq
    refine ⟨?_,fun hgt => (lt_irrefl _ (h₁ ▸ hgt : 1 < 1)).elim⟩
    by_cases hp : i.1 = j.1
    · exact .inl (small h hp).1
    by_cases hq : l.1 = s.1
    · exact .inr (small hs hq).1
    exact (h₂ ((large h hp).2.2.1.trans (large hs hq).2.1.symm)).elim
  obtain ⟨h',_,_,_,_,hd⟩ := large hl heq
  obtain ⟨hji,hi,h₁⟩ := neighbor (rev hl) (Ne.symm heq) (rev h) (Ne.symm hn)
  obtain ⟨hls,hb,h₂⟩ := neighbor hl heq hs hn'
  refine ⟨.inr h₂,fun _ => ?_⟩
  have his : 0 < x i.1 s.1 := by rwa [← hji,← hls]
  have hh := port_across (i := i) (j := s) (m := m) hK (hg _ _ his) (box_pos hu (diff his))
    (by simp [hi]) (by simp [hb])
  rw [hi,hb,← hji,← hls,← hd] at hh
  change D i s + 0 + 0 = _ at hh
  change D i s = D i j + D j l + D l s
  rw [sym i j,h₁,h₂]
  omega

#print axioms port_turns

end
end RailBridge.Layers
