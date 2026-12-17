import RankOneIdentity

/-!
# Rounded tree inequalities from rank-one cuts
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem proper_shape (S : Finset V)
    (hS : S.Nonempty ∧ S ≠ univ) :
    S.card = 1 ∨ Sᶜ.card = 1 ∨ large S := by
  have hcard : 1 ≤ S.card := card_pos.mpr hS.1
  have hcne : Sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    exact hS.2 ((compl_eq_empty_iff S).mp he)
  have hccard : 1 ≤ Sᶜ.card := card_pos.mpr hcne
  by_cases hs : S.card = 1
  · exact Or.inl hs
  by_cases hc : Sᶜ.card = 1
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

omit [Fintype V] in
private theorem across_singleton {a b v : V} (hab : a ≠ b) :
    across {v} a b = (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [across, ha, hb] at *

private theorem add_indicator_sum (q : V → ℕ) (v : V) :
    (∑ a, (q a + if a = v then 1 else 0)) = (∑ a, q a) + 1 := by
  rw [sum_add_distrib]
  simp

private theorem decompose (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) :
    ∃ (L : List (Finset V)) (q : V → ℕ),
      (∀ S ∈ L, large S) ∧
      (∀ a b, a ≠ b →
        lengthSum M a b = lengthSum (↑L) a b + q a + q b) ∧
      M.card = L.length + ∑ a, q a := by
  induction M using Multiset.induction_on with
  | empty =>
      exact ⟨[], fun _ => 0, by simp, by simp, by simp⟩
  | @cons S M ih =>
      have hS := hm S (by simp)
      have hM : ∀ T ∈ M, T.Nonempty ∧ T ≠ univ := by
        intro T hT
        exact hm T (by simp [hT])
      obtain ⟨L, q, hL, hlen, hcard⟩ := ih hM
      rcases proper_shape S hS with hs | hc | hlarge
      · obtain ⟨v, rfl⟩ := card_eq_one.mp hs
        let q' : V → ℕ := fun a => q a + if a = v then 1 else 0
        refine ⟨L, q', hL, ?_, ?_⟩
        · intro a b hab
          rw [lengthSum_cons, hlen a b hab, across_singleton hab]
          dsimp [q']
          omega
        · rw [Multiset.card_cons, hcard, add_indicator_sum]
          omega
      · obtain ⟨v, hv⟩ := card_eq_one.mp hc
        let q' : V → ℕ := fun a => q a + if a = v then 1 else 0
        refine ⟨L, q', hL, ?_, ?_⟩
        · intro a b hab
          rw [lengthSum_cons, ← across_compl S a b, hv, hlen a b hab,
            across_singleton hab]
          dsimp [q']
          omega
        · rw [Multiset.card_cons, hcard, add_indicator_sum]
          omega
      · refine ⟨S :: L, q, ?_, ?_, ?_⟩
        · intro T hT
          simp only [List.mem_cons] at hT
          rcases hT with rfl | hT
          · exact hlarge
          · exact hL T hT
        · intro a b hab
          rw [lengthSum_cons]
          change across S a b + lengthSum M a b =
            across S a b + lengthSum (↑L) a b + q a + q b
          rw [hlen a b hab]
          omega
        · simp only [Multiset.card_cons, List.length_cons]
          omega

omit [Fintype V] in
private theorem depth_le_card (M : Multiset (Finset V)) (v : V) :
    depth M v ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [depth]
  | @cons S M ih =>
      unfold depth at ih ⊢
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      split <;> omega

/-- Rank-one cut inequalities imply each rounded even tree inequality. -/
theorem tree_of_round {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (hrank : ∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ),
      (∀ S ∈ L, large S) →
        objective (fun u v => ((coeff L h b u v / k : ℕ) : ℝ)) x ≤
          ((rhs L h b / k : ℕ) : ℝ))
    (M : Multiset (Finset V)) (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b)) :
    ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => ((halfDist M a b ⌈/⌉ k : ℕ) : ℝ)) x := by
  obtain ⟨L, q, hL, hlen, hcard⟩ := decompose M hm
  have hcombined (a b : V) :
      (depth (↑L) a + q a) % 2 = (depth (↑L) b + q b) % 2 := by
    have hid := length_depth L a b
    by_cases hab : a = b
    · subst b
      rfl
    have hlen' := hlen a b hab
    have hev := Nat.even_iff.mp (he a b)
    omega
  let r : V := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V))
  let b : ℕ := (depth (↑L) r + q r) % 2
  let N : ℕ := 2 * (M.card + 1)
  let h : V → ℕ := fun a => (k * N - (depth (↑L) a + b + q a)) / 2
  have hb : b ≤ 1 := by
    dsimp [b]
    have := Nat.mod_lt (depth (↑L) r + q r) (by norm_num : 0 < 2)
    omega
  have hq (a : V) : q a ≤ ∑ v, q v :=
    single_le_sum (fun v _ => Nat.zero_le (q v)) (mem_univ a)
  have hbound (a : V) : depth (↑L) a + b + q a ≤ k * N := by
    have hd : depth (↑L) a ≤ L.length := by simpa using depth_le_card (↑L) a
    have hqa := hq a
    have hbase : depth (↑L) a + b + q a ≤ N := by
      dsimp [N]
      omega
    exact hbase.trans (Nat.le_mul_of_pos_left N hk)
  have hdepth (a : V) : depth (↑L) a + b + 2 * h a + q a = k * N := by
    have hp := hcombined a r
    have hle := hbound a
    have heven : (depth (↑L) a + b + q a) % 2 = 0 := by
      dsimp [b]
      omega
    have htarget : (k * N) % 2 = 0 := by
      dsimp [N]
      simp [Nat.mul_mod]
    dsimp [h]
    omega
  exact (complement_round_iff hx hk L h b N q M (fun S hS => (hL S hS).proper)
    hdepth hlen hcard).mp (hrank L h b hL)

#print axioms tree_of_round

end

end HalfCuts
