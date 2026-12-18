import ParityShore

/-!
# A joint separator bound for two shores

One overlapping group joins a shore to selected vertices on the other shore.
The overlap saves one separator vertex in the joint component count.
-/

namespace FractionalCuts.TripleWeights

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private theorem incident_mass_lower_one (hu : TripleWeights U) (S : Finset V)
    (hne : S.Nonempty) (hc : Sᶜ.Nonempty) :
    2 * ((S.card : ℝ) + 1) ≤ incidentMass U S := by
  by_cases htwo : 2 ≤ Sᶜ.card
  · linarith [incident_mass_lower hu S hne htwo]
  · have hone : Sᶜ.card = 1 := by
      have := card_pos.mpr hc
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hone
    have hmass : tripleMass U Sᶜ = 0 := by
      rw [hv]
      unfold tripleMass
      simp [hu.diag]
    have hcard : S.card + 1 = Fintype.card V := by
      have := card_add_card_compl S
      omega
    rw [incident_mass_eq hu S, hmass]
    have hcard' : (S.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hcard
    linarith

/-- Joint component families on opposite shores share one separator unit. -/
theorem paired_shore_bound
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ a b, f a b = f b a)
    (A R : Finset V) (hA : 2 ≤ A.card) (hB : 2 ≤ Aᶜ.card)
    (hJ : 1 ≤ Fintype.card J)
    (X : I → Finset V) (Y : J → Finset V)
    (hneX : ∀ i, (X i).Nonempty) (hneY : ∀ j, (Y j).Nonempty)
    (hXA : ∀ i, X i ⊆ A) (hYB : ∀ j, Y j ⊆ Aᶜ) (hRB : R ⊆ Aᶜ)
    (hXd : ∀ i k, i ≠ k → Disjoint (X i) (X k))
    (hYd : ∀ j l, j ≠ l → Disjoint (Y j) (Y l))
    (hRYd : ∀ j, Disjoint R (Y j))
    (hXX : ∀ i k, i ≠ k → ∀ a ∈ X i, ∀ b ∈ X k, 0 < f a b)
    (hYY : ∀ j l, j ≠ l → ∀ a ∈ Y j, ∀ b ∈ Y l, 0 < f a b)
    (hXY : ∀ i j, ∀ a ∈ X i, ∀ b ∈ Y j, 0 < f a b)
    (hRY : ∀ j, ∀ a ∈ R, ∀ b ∈ Y j, 0 < f a b)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun a b => (f a b : ℝ)) (used U) < 4) :
    2 * (Fintype.card I + Fintype.card J) ≤
      (A.card - ∑ i, (X i).card) +
        (Aᶜ.card - R.card - ∑ j, (Y j).card) + 2 := by
  let K := Sum I J
  let Z : K → Finset V
    | Sum.inl i => X i
    | Sum.inr j => Y j
  have hneZ : ∀ k, (Z k).Nonempty := by
    rintro (i | j)
    · exact hneX i
    · exact hneY j
  have hZd : ∀ k l, k ≠ l → Disjoint (Z k) (Z l) := by
    rintro (i | j) (k | l) hkl
    · exact hXd i k (fun h => hkl (congrArg Sum.inl h))
    · apply disjoint_left.mpr
      intro v hvX hvY
      exact (mem_compl.mp (hYB l hvY)) (hXA i hvX)
    · apply disjoint_left.mpr
      intro v hvY hvX
      exact (mem_compl.mp (hYB j hvY)) (hXA k hvX)
    · exact hYd j l (fun h => hkl (congrArg Sum.inr h))
  have hZcost : ∀ k l, k ≠ l → ∀ a ∈ Z k, ∀ b ∈ Z l, 0 < f a b := by
    rintro (i | j) (k | l) hkl a ha b hb
    · exact hXX i k (fun h => hkl (congrArg Sum.inl h)) a ha b hb
    · exact hXY i l a ha b hb
    · rw [hfs]
      exact hXY k j b hb a ha
    · exact hYY j l (fun h => hkl (congrArg Sum.inr h)) a ha b hb
  let label (v : V) : Option K :=
    if h : ∃ k, v ∈ Z k then some (Classical.choose h) else none
  have hlabel (v : V) (k : K) : v ∈ Z k ↔ label v = some k := by
    unfold label
    split_ifs with h
    · let l := Classical.choose h
      have hl : v ∈ Z l := Classical.choose_spec h
      constructor
      · intro hk
        have hlk : l = k := by
          by_contra hlne
          exact (disjoint_left.mp (hZd l k hlne)) hl hk
        dsimp only [l] at hlk
        simp [hlk]
      · intro he
        simpa using Option.some.inj he.symm ▸ hl
    · constructor
      · intro hk
        exact (h ⟨k, hk⟩).elim
      · simp
  let G := A ∪ R
  have hcritical (r s t : V) (hr : r ∈ R)
      (hrA : r ∉ A) (hsA : s ∉ A) (htA : t ∉ A) :
      (∑ k, if label r = some k ∨ label s = some k ∨ label t = some k
        then (1 : ℝ) else 0) ≤ (f r s : ℝ) + f r t := by
    have hrnone : label r = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro k hk
      have hrZ := (hlabel r k).mpr (Option.mem_def.mp hk)
      cases k with
      | inl i => exact hrA (hXA i hrZ)
      | inr j => exact (disjoint_left.mp (hRYd j)) hr hrZ
    have hprice (u : V) (huA : u ∉ A) {k : K} (hk : label u = some k) :
        1 ≤ (f r u : ℝ) := by
      cases k with
      | inl i => exact (huA (hXA i ((hlabel u (Sum.inl i)).mpr hk))).elim
      | inr j =>
          exact_mod_cast Nat.succ_le_of_lt
            (hRY j r hr u ((hlabel u (Sum.inr j)).mpr hk))
    cases hs : label s with
    | none =>
        cases ht : label t with
        | none =>
            simp [hrnone, hs, ht]
            positivity
        | some k =>
            have hp := hprice t htA ht
            simp [hrnone, hs, ht]
            linarith
    | some k =>
        have hps := hprice s hsA hs
        cases ht : label t with
        | none =>
            simp [hrnone, hs, ht]
            linarith
        | some l =>
            have hpt := hprice t htA ht
            have hc : (((univ.filter fun z : K => k = z ∨ l = z).card : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast (calc
                (univ.filter fun z : K => k = z ∨ l = z).card ≤
                    ({k, l} : Finset K).card := card_le_card (by
                      intro z hz
                      simp_all [eq_comm])
                _ ≤ 2 := card_le_two)
            simp [hrnone, hs, ht]
            linarith
  have hpoint (v a b : V) :
      (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) +
        (if v ∈ G ∨ a ∈ G ∨ b ∈ G then 1 else 0) ≤
      1 + (if v ∈ A ∨ a ∈ A ∨ b ∈ A then 1 else 0) +
        (f v a : ℝ) + f v b + f a b := by
    have hva : ∀ k l, label v = some k → label a = some l → k ≠ l →
        1 ≤ (f v a : ℝ) := by
      intro k l hv ha hkl
      exact_mod_cast Nat.succ_le_of_lt
        (hZcost k l hkl v ((hlabel v k).mpr hv) a ((hlabel a l).mpr ha))
    have hvb : ∀ k l, label v = some k → label b = some l → k ≠ l →
        1 ≤ (f v b : ℝ) := by
      intro k l hv hb hkl
      exact_mod_cast Nat.succ_le_of_lt
        (hZcost k l hkl v ((hlabel v k).mpr hv) b ((hlabel b l).mpr hb))
    have hab : ∀ k l, label a = some k → label b = some l → k ≠ l →
        1 ≤ (f a b : ℝ) := by
      intro k l ha hb hkl
      exact_mod_cast Nat.succ_le_of_lt
        (hZcost k l hkl a ((hlabel a k).mpr ha) b ((hlabel b l).mpr hb))
    have hc := touch_count_bound (f v a) (f v b) (f a b)
      (label v) (label a) (label b) hva hvb hab
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc' : (∑ k,
        if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) ≤
        1 + (f v a : ℝ) + f v b + f a b := by
      simpa only [hlabel v, hlabel a, hlabel b] using hc
    by_cases hAt : v ∈ A ∨ a ∈ A ∨ b ∈ A
    · have hG : (if v ∈ G ∨ a ∈ G ∨ b ∈ G then (1 : ℝ) else 0) ≤ 1 := by
        split <;> norm_num
      simp only [hAt, if_true]
      linarith
    · have hvA : v ∉ A := fun h => hAt (Or.inl h)
      have haA : a ∉ A := fun h => hAt (Or.inr (Or.inl h))
      have hbA : b ∉ A := fun h => hAt (Or.inr (Or.inr h))
      simp only [hAt, if_false, add_zero]
      by_cases hGt : v ∈ G ∨ a ∈ G ∨ b ∈ G
      · have hr : v ∈ R ∨ a ∈ R ∨ b ∈ R := by
          rcases hGt with h | h | h
          · exact Or.inl ((mem_union.mp h).resolve_left hvA)
          · exact Or.inr (Or.inl ((mem_union.mp h).resolve_left haA))
          · exact Or.inr (Or.inr ((mem_union.mp h).resolve_left hbA))
        simp only [hGt, if_true]
        rcases hr with hr | hr | hr
        · have hh := hcritical v a b hr hvA haA hbA
          have hh' : (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) ≤
              (f v a : ℝ) + f v b := by
            calc
              _ = ∑ k, if label v = some k ∨ label a = some k ∨ label b = some k
                  then (1 : ℝ) else 0 := by
                    apply sum_congr rfl
                    intro k _
                    simp only [hlabel v k, hlabel a k, hlabel b k]
              _ ≤ _ := hh
          have hn : (0 : ℝ) ≤ (f a b : ℝ) := Nat.cast_nonneg _
          linarith
        · have hh := hcritical a v b hr haA hvA hbA
          rw [hfs a v] at hh
          have hh' : (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) ≤
              (f v a : ℝ) + f a b := by
            calc
              _ = ∑ k, if label a = some k ∨ label v = some k ∨ label b = some k
                  then (1 : ℝ) else 0 := by
                    apply sum_congr rfl
                    intro k _
                    have he : (v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k) ↔
                        (label a = some k ∨ label v = some k ∨ label b = some k) := by
                      constructor
                      · rintro (hv | ha | hb)
                        · exact Or.inr (Or.inl ((hlabel v k).mp hv))
                        · exact Or.inl ((hlabel a k).mp ha)
                        · exact Or.inr (Or.inr ((hlabel b k).mp hb))
                      · rintro (ha | hv | hb)
                        · exact Or.inr (Or.inl ((hlabel a k).mpr ha))
                        · exact Or.inl ((hlabel v k).mpr hv)
                        · exact Or.inr (Or.inr ((hlabel b k).mpr hb))
                    rw [if_congr he rfl rfl]
              _ ≤ _ := hh
          have hn : (0 : ℝ) ≤ (f v b : ℝ) := Nat.cast_nonneg _
          linarith
        · have hh := hcritical b v a hr hbA hvA haA
          rw [hfs b v, hfs b a] at hh
          have hh' : (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) ≤
              (f v b : ℝ) + f a b := by
            calc
              _ = ∑ k, if label b = some k ∨ label v = some k ∨ label a = some k
                  then (1 : ℝ) else 0 := by
                    apply sum_congr rfl
                    intro k _
                    have he : (v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k) ↔
                        (label b = some k ∨ label v = some k ∨ label a = some k) := by
                      constructor
                      · rintro (hv | ha | hb)
                        · exact Or.inr (Or.inl ((hlabel v k).mp hv))
                        · exact Or.inr (Or.inr ((hlabel a k).mp ha))
                        · exact Or.inl ((hlabel b k).mp hb)
                      · rintro (hb | hv | ha)
                        · exact Or.inr (Or.inr ((hlabel b k).mpr hb))
                        · exact Or.inl ((hlabel v k).mpr hv)
                        · exact Or.inr (Or.inl ((hlabel a k).mpr ha))
                    rw [if_congr he rfl rfl]
              _ ≤ _ := hh
          have hn : (0 : ℝ) ≤ (f v a : ℝ) := Nat.cast_nonneg _
          linarith
      · simp only [hGt, if_false, add_zero]
        exact hc'
  have hupper :
      (∑ i, incidentMass U (X i)) + (∑ j, incidentMass U (Y j)) +
          incidentMass U G ≤
        2 * (Fintype.card V : ℝ) + incidentMass U A +
          6 * objective (fun a b => (f a b : ℝ)) (used U) := by
    have hp := HalfCuts.payment_one hu
    have hf := hu.triangle_payment (fun a b => (f a b : ℝ))
    unfold incidentMass FractionalCuts.payment at hp
    have hp' : (∑ v, ∑ a, ∑ b, U v a b) = 2 * (Fintype.card V : ℝ) := by
      simpa using hp
    have hsumZ (v a b : V) :
        (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then U v a b else 0) =
          (∑ i, if v ∈ X i ∨ a ∈ X i ∨ b ∈ X i then U v a b else 0) +
          (∑ j, if v ∈ Y j ∨ a ∈ Y j ∨ b ∈ Y j then U v a b else 0) := by
      dsimp only [K, Z]
      rw [Fintype.sum_sum_type]
    have hreorder :
        (∑ i, incidentMass U (X i)) + (∑ j, incidentMass U (Y j)) =
          ∑ v, ∑ a, ∑ b, ∑ k,
            if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then U v a b else 0 := by
      simp_rw [hsumZ]
      have hXeq : (∑ i, incidentMass U (X i)) =
          ∑ v, ∑ a, ∑ b, ∑ i,
            if v ∈ X i ∨ a ∈ X i ∨ b ∈ X i then U v a b else 0 := by
        unfold incidentMass
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      have hYeq : (∑ j, incidentMass U (Y j)) =
          ∑ v, ∑ a, ∑ b, ∑ j,
            if v ∈ Y j ∨ a ∈ Y j ∨ b ∈ Y j then U v a b else 0 := by
        unfold incidentMass
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      rw [hXeq, hYeq]
      simp only [sum_add_distrib]
    rw [hreorder]
    unfold incidentMass
    calc
      _ ≤ ∑ v, ∑ a, ∑ b,
          (1 + (if v ∈ A ∨ a ∈ A ∨ b ∈ A then 1 else 0) +
            (f v a : ℝ) + f v b + f a b) * U v a b := by
        simp only [← sum_add_distrib]
        refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        have hm := mul_le_mul_of_nonneg_right (hpoint v a b) (hu.nonneg v a b)
        have hsumMul :
            (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then U v a b else 0) =
              (∑ k, if v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k then (1 : ℝ) else 0) *
                U v a b := by
          rw [Finset.sum_mul]
          apply sum_congr rfl
          intro k _
          by_cases h : v ∈ Z k ∨ a ∈ Z k ∨ b ∈ Z k <;> simp [h]
        have hGMul :
            (if v ∈ G ∨ a ∈ G ∨ b ∈ G then U v a b else 0) =
              (if v ∈ G ∨ a ∈ G ∨ b ∈ G then (1 : ℝ) else 0) * U v a b := by
          by_cases h : v ∈ G ∨ a ∈ G ∨ b ∈ G <;> simp [h]
        rw [hsumMul, hGMul, ← add_mul]
        exact hm
      _ = _ := by
        have hf' :
            (∑ v, ∑ a, ∑ b, (f v a : ℝ) * U v a b) +
              (∑ v, ∑ a, ∑ b, (f v b : ℝ) * U v a b) +
              (∑ v, ∑ a, ∑ b, (f a b : ℝ) * U v a b) =
              6 * objective (fun a b => (f a b : ℝ)) (used U) := by
          rw [← hf]
          simp only [add_mul, sum_add_distrib]
        simp only [add_mul, sum_add_distrib, one_mul, ite_mul, zero_mul]
        rw [hp']
        linarith [hf']
  have hGA : G = A ∪ R := rfl
  have hAne : A.Nonempty := card_pos.mp (by omega : 0 < A.card)
  have hGne : G.Nonempty := hAne.mono (by
    intro v hv
    exact mem_union_left R hv)
  have hGc : Gᶜ.Nonempty := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
    obtain ⟨v, hv⟩ := hneY j
    refine ⟨v, mem_compl.mpr ?_⟩
    intro hvG
    rcases mem_union.mp hvG with hvA | hvR
    · exact (mem_compl.mp (hYB j hv)) hvA
    · exact (disjoint_left.mp (hRYd j)) hvR hv
  have hlX (i : I) : 2 * (((X i).card : ℝ) + 2) ≤ incidentMass U (X i) :=
    incident_mass_lower hu (X i) (hneX i) (le_trans hB (card_le_card (by
      intro v hv
      exact mem_compl.mpr fun hvX => (mem_compl.mp hv) (hXA i hvX))))
  have hlY (j : J) : 2 * (((Y j).card : ℝ) + 2) ≤ incidentMass U (Y j) :=
    incident_mass_lower hu (Y j) (hneY j) (le_trans hA (card_le_card (by
      intro v hv
      exact mem_compl.mpr fun hvY => (mem_compl.mp (hYB j hvY)) hv)))
  have hlG := incident_mass_lower_one hu G hGne hGc
  have hlower :
      (∑ i, 2 * (((X i).card : ℝ) + 2)) +
        (∑ j, 2 * (((Y j).card : ℝ) + 2)) +
        2 * ((G.card : ℝ) + 1) ≤
      (∑ i, incidentMass U (X i)) + (∑ j, incidentMass U (Y j)) +
        incidentMass U G := by
    exact add_le_add (add_le_add (sum_le_sum fun i _ => hlX i)
      (sum_le_sum fun j _ => hlY j)) hlG
  have hmass := incident_mass_upper_strong hu A hA (by
    intro h
    rw [h] at hB
    simp at hB)
  have hRcard : R.card ≤ Aᶜ.card := card_le_card hRB
  have hXcard : ∑ i, (X i).card ≤ A.card := by
    have hp : ((univ : Finset I) : Set I).PairwiseDisjoint X := by
      intro i _ k _ hik
      exact hXd i k hik
    rw [← card_biUnion hp]
    exact card_le_card (by intro v hv; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact hXA i hi)
  have hYcard : R.card + ∑ j, (Y j).card ≤ Aᶜ.card := by
    have hp : ((univ : Finset J) : Set J).PairwiseDisjoint Y := by
      intro j _ l _ hjl
      exact hYd j l hjl
    have hd : Disjoint R (univ.biUnion Y) := by
      rw [disjoint_biUnion_right]
      intro j _
      exact hRYd j
    rw [← card_biUnion hp, ← card_union_of_disjoint hd]
    exact card_le_card (by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact hRB hv
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv
        exact hYB j hj)
  have hGcard : G.card = A.card + R.card := by
    rw [hGA, card_union_of_disjoint]
    apply disjoint_left.mpr
    intro v hvA hvR
    exact (mem_compl.mp (hRB hvR)) hvA
  have htotal : (A.card : ℝ) + Aᶜ.card = Fintype.card V := by
    exact_mod_cast card_add_card_compl A
  have hupper' :
      (2 * (Fintype.card V : ℝ) + incidentMass U A +
          6 * objective (fun a b => (f a b : ℝ)) (used U)) ≤
        2 * (Fintype.card V : ℝ) +
          (2 * (A.card : ℝ) - 4 + 3 * cutWeight (used U) A) +
          6 * objective (fun a b => (f a b : ℝ)) (used U) := by linarith
  have hchain := hlower.trans (hupper.trans hupper')
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul] at hchain
  rw [hGcard] at hchain
  have hreal :
      2 * ((Fintype.card I : ℝ) + Fintype.card J) <
        ((A.card : ℝ) - ∑ i, ((X i).card : ℝ)) +
          (((Aᶜ.card : ℝ) - R.card) - ∑ j, ((Y j).card : ℝ)) + 3 := by
    have hb := hbudget
    rw [← Nat.cast_sum] at hchain
    push_cast at hchain
    linarith
  have hYrem : ∑ j, (Y j).card ≤ Aᶜ.card - R.card := by omega
  have hcastX : (((A.card - ∑ i, (X i).card : ℕ) : ℝ)) =
      (A.card : ℝ) - ∑ i, ((X i).card : ℝ) := by
    rw [Nat.cast_sub hXcard, Nat.cast_sum]
  have hcastY : (((Aᶜ.card - R.card - ∑ j, (Y j).card : ℕ) : ℝ)) =
      ((Aᶜ.card : ℝ) - R.card) - ∑ j, ((Y j).card : ℝ) := by
    rw [Nat.cast_sub hYrem, Nat.cast_sub hRcard, Nat.cast_sum]
  have hnat : 2 * (Fintype.card I + Fintype.card J) <
      (A.card - ∑ i, (X i).card) +
        (Aᶜ.card - R.card - ∑ j, (Y j).card) + 3 := by
    exact_mod_cast (show (2 * (Fintype.card I + Fintype.card J) : ℝ) <
      ((A.card - ∑ i, (X i).card : ℕ) : ℝ) +
        ((Aᶜ.card - R.card - ∑ j, (Y j).card : ℕ) : ℝ) + 3 by
          rw [hcastX, hcastY]
          exact hreal)
  omega

#print axioms paired_shore_bound

end
end FractionalCuts.TripleWeights
