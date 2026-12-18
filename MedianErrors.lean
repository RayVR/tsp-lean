import MedianBudget
import LeafSpacing

/-!
# The cost of nonzero remainders at a median
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {D : V → V → ℕ} {q : V → ℕ} {k : ℕ} {B W : Finset V}
    {J : Finset (Finset V)} {a b c : V}

omit [Fintype V] in
/-- A nonzero remainder at the median has a minimum cost of one unit. -/
theorem median_one (hk : 0 < k)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (hw : ∀ i ∈ W, i ∈ B ∧ ¬ k ∣ q i)
    (hm : ∀ i ∈ B, ∀ j l, (∀ A ∈ J, j ∈ A → l ∉ A) → D i j + D i l = D j l)
    (hw' : 0 < hits W a b c) (hh : ∀ A ∈ J, hits A a b c ≤ 1) :
    1 ≤ medianError k q D B a b c := by
  have hc : a ∈ W ∨ b ∈ W ∨ c ∈ W := by
    by_contra! hn
    simp [hits,hn] at hw'
  have ha : medianAt D B a b c ∧ 1 ≤ triError k q D a b c := by
    rcases hc with ha | hb | hc
    · obtain ⟨hi,hn⟩ := hw a ha
      have h := hm a hi b c (by
        intro A hA hb hc
        have := hh A hA
        simp [hits,hb,hc] at this)
      exact ⟨Or.inl ⟨hi,h⟩,not_lt.mp (fun ht => hn (zero_dist_neutral_of hk he ht h))⟩
    · obtain ⟨hi,hn⟩ := hw b hb
      have h := hm b hi a c (by
        intro A hA ha hc
        have := hh A hA
        simp [hits,ha,hc] at this)
      rw [← triError_left hs q k a b c]
      exact ⟨Or.inr (Or.inl ⟨hi,h⟩),not_lt.mp (fun ht => hn (zero_dist_neutral_of hk he ht h))⟩
    obtain ⟨hi,hn⟩ := hw c hc
    have h := hm c hi a b (by
      intro A hA ha hb
      have := hh A hA
      simp [hits,ha,hb] at this
      omega)
    rw [← triError_right hs q k a b c,← triError_left hs q k a c b]
    exact ⟨Or.inr (Or.inr ⟨hi,h⟩),not_lt.mp (fun ht => hn (zero_dist_neutral_of hk he ht h))⟩
  simp only [medianError,if_pos ha.1]
  exact ha.2

omit [Fintype V] [DecidableEq V] in
private theorem two_pairs (hk : 0 < k)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ha : ¬ k ∣ q a) (hb : ¬ k ∣ q b) (hc : k ∣ q c)
    (hac : D a c = 0) (hbc : D b c = 0) : 2 ≤ triError k q D a b c := by
  have h₁ := edge_error_of hk he (a := a) (b := c) (by
    rw [hac,zero_add]
    exact fun h => ha ((Nat.dvd_add_left hc).mp h))
  have h₂ := edge_error_of hk he (a := b) (b := c) (by
    rw [hbc,zero_add]
    exact fun h => hb ((Nat.dvd_add_left hc).mp h))
  have h : 4 ≤ armError k q D a b + armError k q D a c + armError k q D b c := by omega
  have hz := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hz
  unfold triError
  linarith

omit [Fintype V] in
/-- Two nonneutral labels and one neutral label at one node cost two units or more. -/
theorem median_two (hk : 0 < k)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (hw : ∀ i ∈ B, i ∈ W ↔ ¬ k ∣ q i)
    (hz : ∀ i ∈ B, ∀ j ∈ B, D i j = 0)
    (hall : hits B a b c = 3) (h : hits W a b c = 2) :
    2 ≤ medianError k q D B a b c := by
  obtain ⟨ha,hb,hc⟩ := hits_all.mp hall
  have hab := hz a ha b hb
  have hac := hz a ha c hc
  have hbc := hz b hb c hc
  have hm : medianAt D B a b c := Or.inl ⟨ha,by omega⟩
  rw [medianError,if_pos hm]
  simp only [hits,hw a ha,hw b hb,hw c hc] at h
  split_ifs at h <;> try contradiction
  · rw [← triError_left hs q k a b c,← triError_right hs q k b a c]
    exact two_pairs hk he (by assumption) (by assumption) (by assumption) (hz b hb a ha) (hz c hc a ha)
  · rw [← triError_right hs q k a b c]
    exact two_pairs hk he (by assumption) (by assumption) (by assumption) hab (hz c hc b hb)
  · exact two_pairs hk he (by assumption) (by assumption) (by assumption) hac hbc


#print axioms median_one
#print axioms median_two
end
end HalfCuts
