import RankOneCuts

open Finset CutObjectives FractionalCuts

namespace HalfCuts

private lemma lengthSum_add {V : Type} [DecidableEq V]
    (M N : Multiset (Finset V)) (a b : V) :
    lengthSum (M + N) a b = lengthSum M a b + lengthSum N a b := by
  simp [lengthSum, Multiset.map_add, Multiset.sum_add]

private lemma lengthSum_replicate {V : Type} [DecidableEq V]
    (n : ℕ) (S : Finset V) (a b : V) :
    lengthSum (Multiset.replicate n S) a b = n * across S a b := by
  simp [lengthSum, Multiset.map_replicate]

theorem ceilDiv_add_mul (a n k : ℕ) (hk : 0 < k) :
    (a + k * n) ⌈/⌉ k = a ⌈/⌉ k + n := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  have heq : a + k * n + k - 1 = (a + k - 1) + k * n := by omega
  rw [heq, Nat.add_mul_div_left (a + k - 1) n hk]

theorem reduced_subtrees_gap {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {k : ℕ} (hk : 0 < k) (r : V) :
    ∀ (M : Multiset (Finset V)),
        (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
        (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        (∀ a b, Even (lengthSum M a b)) →
        ∃ K : Multiset (Finset V), K ≤ M ∧
          (∀ S ∈ K, S.Nonempty ∧ r ∉ S) ∧
          (∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
          (∀ a b, Even (lengthSum K a b)) ∧
          (∀ S, K.count S < 2 * k) ∧
          ((((K.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice K k) x) →
            ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x) ∧
          k * (K.card ⌈/⌉ k) - K.card = k * (M.card ⌈/⌉ k) - M.card := by
    intro M hm hlam he
    generalize hcard : M.card = n
    induction n using Nat.strong_induction_on generalizing M with
    | h n ih =>
        by_cases hsmall : ∀ S, M.count S < 2 * k
        · refine ⟨M, le_rfl, hm, hlam, he, hsmall, ?_, ?_⟩
          · intro hM
            simpa [hcard] using hM
          · simp [hcard]
        · push_neg at hsmall
          obtain ⟨S, hS⟩ := hsmall
          let R : Multiset (Finset V) := Multiset.replicate (2 * k) S
          let K : Multiset (Finset V) := M - R
          have hRM : R ≤ M := Multiset.le_count_iff_replicate_le.mp hS
          have hdecomp : K + R = M := by
            exact Multiset.sub_add_cancel hRM
          have hKM : K ≤ M := by
            rw [← hdecomp]
            exact Multiset.le_add_right K R
          have hRcard : R.card = 2 * k := by simp [R]
          have hKcard : K.card = M.card - 2 * k := by
            simpa [K, hRcard] using Multiset.card_sub hRM
          have hKlt : K.card < n := by
            have hMc : 2 * k ≤ M.card :=
              le_trans hS (Multiset.count_le_card S M)
            rw [← hcard]
            omega
          have hmK : ∀ T ∈ K, T.Nonempty ∧ r ∉ T := by
            intro T hT
            exact hm T (Multiset.mem_of_le hKM hT)
          have hlamK :
              ∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
            intro A hA B hB
            exact hlam A (Multiset.mem_of_le hKM hA) B (Multiset.mem_of_le hKM hB)
          have hlength (a b : V) :
              lengthSum M a b = lengthSum K a b + 2 * k * across S a b := by
            rw [← hdecomp, lengthSum_add, lengthSum_replicate]
          have heK : ∀ a b, Even (lengthSum K a b) := by
            intro a b
            have htotal := he a b
            rw [hlength] at htotal
            have hright : Even (2 * k * across S a b) := by
              exact ⟨k * across S a b, by ring⟩
            exact (Nat.even_add.mp htotal).mpr hright
          obtain ⟨J, hJK, hmJ, hlamJ, heJ, hsmallJ, hind, hgapJ⟩ :=
            ih K.card hKlt K hmK hlamK heK rfl
          have hSmem : S ∈ M := Multiset.count_pos.mp (by omega)
          have hSdata := hm S hSmem
          have hSproper : S ≠ univ := by
            intro hSu
            exact hSdata.2 (hSu.symm ▸ mem_univ r)
          have hcut : 2 ≤ cutWeight x S := hx.subtour S hSdata.1 hSproper
          have hprice (a b : V) :
              treePrice M k a b = treePrice K k a b + delta S a b := by
            unfold treePrice halfDist
            rw [hlength]
            have hhalf :
                (lengthSum K a b + 2 * k * across S a b) / 2 =
                  lengthSum K a b / 2 + k * across S a b := by
              have heq : 2 * k * across S a b = 2 * (k * across S a b) := by ring
              rw [heq, Nat.add_mul_div_left (lengthSum K a b) (k * across S a b)
                (by norm_num : 0 < 2)]
            rw [hhalf, ceilDiv_add_mul _ (across S a b) k hk]
            push_cast
            rw [cast_across]
          have hobjective :
              objective (treePrice M k) x =
                objective (treePrice K k) x + cutWeight x S := by
            have hp : treePrice M k = fun a b => treePrice K k a b + delta S a b := by
              funext a b
              exact hprice a b
            rw [hp, CutObjectives.objective_add,
              CutObjectives.objective_delta hx.symm]
          have hceil : M.card ⌈/⌉ k = K.card ⌈/⌉ k + 2 := by
            have hc : M.card = K.card + k * 2 := by
              rw [← hdecomp, Multiset.card_add, hRcard]
              omega
            rw [hc, ceilDiv_add_mul K.card 2 k hk]
          refine ⟨J, hJK.trans hKM, hmJ, hlamJ, heJ, hsmallJ, ?_, ?_⟩
          · intro hJ
            have hK := hind hJ
            rw [← hcard, hobjective, hceil]
            push_cast
            linarith
          · rw [hgapJ, ← hcard, hceil]
            have hMcard : M.card = K.card + 2 * k := by
              rw [← hdecomp, Multiset.card_add, hRcard]
            rw [hMcard, Nat.mul_add]
            have hle : K.card ≤ k * (K.card ⌈/⌉ k) :=
              (ceilDiv_le_iff_le_mul hk).mp le_rfl
            omega

theorem reduced_iff {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) :
    Denominator k x ↔
      ∀ (M : Multiset (Finset V)),
        (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
        (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        (∀ a b, Even (lengthSum M a b)) →
        (∀ S, M.count S < 2 * k) →
        ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  rw [denominator_iff_laminar hx hn hk r]
  refine ⟨fun h M hm hc he _ => h M hm hc he,?_⟩
  intro h M hm hc he
  obtain ⟨K,_,hmK,hcK,heK,hsmall,himp,_⟩ := reduced_subtrees_gap hx hk r M hm hc he
  exact himp (h K hmK hcK heK hsmall)

end HalfCuts

#print axioms HalfCuts.reduced_iff
