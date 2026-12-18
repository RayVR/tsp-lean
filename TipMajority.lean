import MajorityMass
import TriangleLeg

/-!
# Majority mass at a terminal shore

The majority deficit gives a sharp allowance for subsets of a large shore.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- The cut allowance after the majority payment. -/
def tipSlack (U : V → V → V → ℝ) (A : Finset V) : ℝ :=
  spare U A + (A.card : ℝ) - weigh U (major A)

private theorem weigh_major (A : Finset V) :
    weigh U (major A) = weigh U (contained A) + weigh U (sends Aᶜ) := by
  have hfun : major A = contained A + sends Aᶜ := by
    funext a b c
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
      norm_num [major, contained, sends, hits, ha, hb, hc]
  rw [hfun, map_add]

private theorem tipSlack_eq (hu : TripleWeights U) (A : Finset V) :
    tipSlack U A =
      2 * ((Aᶜ.card : ℝ) - 2 - weigh U (contained Aᶜ)) := by
  have hA := hits_mass hu A
  have hC := hits_mass hu Aᶜ
  rw [compl_compl] at hC
  have hcard : (A.card : ℝ) + (Aᶜ.card : ℝ) = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl A
  unfold tipSlack
  rw [weigh_major A]
  unfold spare
  linarith

/-- A large shore has a nonnegative majority allowance. -/
theorem tipSlack_nonneg (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    0 ≤ tipSlack U A := by
  rw [tipSlack_eq hu A]
  have hlarge : large Aᶜ := ⟨ha.2, by simpa using ha.1⟩
  linarith [weigh_contained hu hlarge]

/-- The majority allowance sharpens the outgoing triple-mass bound. -/
theorem sends_le_two_add_tipSlack (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    weigh U (sends A) ≤ 2 + tipSlack U A := by
  unfold tipSlack
  rw [weigh_major A]
  unfold spare
  linarith [weigh_contained hu ha]

private theorem indicator_nonneg (hu : TripleWeights U) (A X : Finset V) :
    0 ≤ weigh U (fun a b c ↦
      if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) := by
  have h := weigh_le hu (f := 0) (g := fun a b c ↦
    if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) (by
      intro a b c
      change (0 : ℝ) ≤ if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0
      split <;> norm_num)
  simpa using h

private theorem subset_hits_bound (hu : TripleWeights U) {A X : Finset V} (hXA : X ⊆ A) :
    weigh U (fun a b c ↦ (hits X a b c : ℝ)) ≤
      weigh U (sends A) +
        2 * weigh U (fun a b c ↦
          if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) +
        weigh U (contained X) := by
  let W : V → V → V → ℝ := fun a b c ↦
    if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0
  have hp : ∀ a b c,
      (hits X a b c : ℝ) ≤ sends A a b c +
        2 * W a b c +
        contained X a b c := by
    intro a b c
    have hxaA : a ∈ X → a ∈ A := fun h ↦ hXA h
    have hxbA : b ∈ X → b ∈ A := fun h ↦ hXA h
    have hxcA : c ∈ X → c ∈ A := fun h ↦ hXA h
    have hthree : (3 : ℝ) ≤ 2 + 1 := by norm_num
    by_cases hxa : a ∈ X <;> by_cases hxb : b ∈ X <;> by_cases hxc : c ∈ X <;>
      by_cases haa : a ∈ A <;> by_cases hab : b ∈ A <;> by_cases hac : c ∈ A <;>
      all_goals simp_all [W, hits, sends, contained, hthree]
  have h := weigh_le hu hp
  calc
    weigh U (fun a b c ↦ (hits X a b c : ℝ)) ≤
        weigh U (sends A + (2 : ℝ) • W + contained X) := by
      exact h
    _ = _ := by
      rw [map_add, map_add, map_smul, smul_eq_mul]

private theorem singleton_major {A X : Finset V} (hXA : X ⊆ A)
    (hX : X.card = 1) (hA : A.card = 2) (hu : TripleWeights U) :
    weigh U (fun a b c ↦
      if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) =
      weigh U (major A) := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX
  have hxA : x ∈ A := hXA (by simp)
  apply le_antisymm
  · apply weigh_le hu
    intro a b c
    by_cases hm : (a ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ c ∈ A) ∨ (b ∈ A ∧ c ∈ A)
    · simp [major, hm]
      split <;> norm_num
    · have hlt : ¬ 2 ≤ hits A a b c := by
        intro htwo
        unfold hits at htwo
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
          simp_all
      simp [major, hm, hlt]
  · apply weigh_le_distinct hu
    intro a b c hab hac hbc
    have hpair : ∀ u v, u ∈ A → v ∈ A → u ≠ v → u = x ∨ v = x := by
      intro u v hu hv huv
      by_cases hux : u = x
      · exact Or.inl hux
      by_cases hvx : v = x
      · exact Or.inr hvx
      have hthree : 3 ≤ A.card := by
        have hset : ({x, u, v} : Finset V).card = 3 := by
          simp [hux, hvx, Ne.symm hux, Ne.symm hvx, huv, Ne.symm huv]
        have hle := card_le_card (show ({x, u, v} : Finset V) ⊆ A by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hxA
          · exact hu
          · exact hv)
        rw [hset] at hle
        exact hle
      omega
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
    all_goals simp [major, hits, ha, hb, hc]
    all_goals first
      | exact (hpair a b ha hb hab).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      | exact (hpair a c ha hc hac).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      | exact (hpair b c hb hc hbc).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

omit [Fintype V] in
private theorem hits_singleton_le_one {a b c x : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hits {x} a b c ≤ 1 := by
  unfold hits
  simp only [Finset.mem_singleton]
  by_cases hax : a = x <;> by_cases hbx : b = x <;> by_cases hcx : c = x <;>
    simp_all

private theorem singleton_large_bound (hu : TripleWeights U) {A X : Finset V}
    (ha : large A) (hXA : X ⊆ A) (hX : X.card = 1) (hA : 3 ≤ A.card) :
    2 ≤ 2 * weigh U (fun a b c ↦
      if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) + tipSlack U A := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX
  have hxA : x ∈ A := hXA (by simp)
  let B := A.erase x
  let W : V → V → V → ℝ := fun a b c ↦
    if 2 ≤ hits A a b c ∧ 0 < hits {x} a b c then 1 else 0
  let E : V → V → V → ℝ := fun a b c ↦
    if hits A a b c = 1 ∧ 0 < hits {x} a b c then 1 else 0
  have hBcard : B.card = A.card - 1 := by simp [B, hxA]
  have hBlarge : large B := by
    constructor
    · omega
    · exact ha.2.trans (Finset.card_le_card (Finset.compl_subset_compl.mpr (by
        intro v hv
        exact Finset.mem_of_mem_erase hv)))
  have hpartition : weigh U W + weigh U E = 3 := by
    have hp : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
        W a b c + E a b c = (hits {x} a b c : ℝ) := by
      intro a b c hab hac hbc
      have hxle := hits_singleton_le_one hab hac hbc (x := x)
      have hxsub : hits {x} a b c ≤ hits A a b c := by
        unfold hits
        have hm (v : V) : (if v ∈ ({x} : Finset V) then 1 else 0) ≤
            (if v ∈ A then 1 else 0 : ℕ) := by
          by_cases hvx : v = x <;> simp [hvx, hxA]
        have hma := hm a
        have hmb := hm b
        have hmc := hm c
        omega
      by_cases hxpos : 0 < hits {x} a b c
      · have hxone : hits {x} a b c = 1 := by omega
        by_cases hAone : hits A a b c = 1
        · simp [W, E, hxpos, hxone, hAone]
        · have hAtwo : 2 ≤ hits A a b c := by omega
          simp [W, E, hxpos, hxone, hAone, hAtwo]
      · have hxzero : hits {x} a b c = 0 := by omega
        simp [W, E, hxpos, hxzero]
    apply le_antisymm
    · calc
        weigh U W + weigh U E = weigh U (W + E) := (map_add (weigh U) W E).symm
        _ ≤ weigh U (fun a b c ↦ (hits {x} a b c : ℝ)) :=
          weigh_le_distinct hu fun a b c hab hac hbc ↦ by
            simpa only [Pi.add_apply] using (hp a b c hab hac hbc).le
        _ = 3 := by rw [weigh_hits hu]; simp
    · calc
        3 = weigh U (fun a b c ↦ (hits {x} a b c : ℝ)) := by rw [weigh_hits hu]; simp
        _ ≤ weigh U (W + E) := weigh_le_distinct hu fun a b c hab hac hbc ↦ (hp a b c hab hac hbc).ge
        _ = weigh U W + weigh U E := map_add (weigh U) W E
  have hE : weigh U E ≤ weigh U (sends A) := by
    apply weigh_le hu
    intro a b c
    by_cases h : hits A a b c = 1 ∧ 0 < hits {x} a b c
    · simp [E, sends, h, h.1]
    · simp [E, h, sends]
      split <;> norm_num
  have hcross :
      weigh U (sends B) + weigh U (sends Bᶜ) ≤
        weigh U (sends A) + weigh U (sends Aᶜ) - weigh U E + weigh U W := by
    have hp : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
        sends B a b c + sends Bᶜ a b c ≤
          sends A a b c + sends Aᶜ a b c - E a b c + W a b c := by
      intro a b c hab hac hbc
      have hpart (v : V) :
          (if v ∈ B then 1 else 0) + (if v ∈ ({x} : Finset V) then 1 else 0) =
            (if v ∈ A then 1 else 0 : ℕ) := by
        by_cases hvx : v = x <;> simp [B, hvx, hxA]
      have hBA : hits B a b c + hits {x} a b c = hits A a b c := by
        unfold hits
        have ha' := hpart a
        have hb' := hpart b
        have hc' := hpart c
        omega
      have hxle := hits_singleton_le_one hab hac hbc (x := x)
      have hBc := hits_compl B a b c
      have hAc := hits_compl A a b c
      unfold W E sends
      split_ifs <;> norm_num <;> omega
    have h := weigh_le_distinct hu hp
    calc
      weigh U (sends B) + weigh U (sends Bᶜ) =
          weigh U (sends B + sends Bᶜ) := (map_add (weigh U) _ _).symm
      _ ≤ weigh U (sends A + sends Aᶜ - E + W) := h
      _ = _ := by rw [map_add, map_sub, map_add]
  have hfour : 4 ≤ weigh U (sends B) + weigh U (sends Bᶜ) := by
    have hs := spare_nonneg hu hBlarge
    unfold spare at hs
    linarith
  change 2 ≤ 2 * weigh U W + tipSlack U A
  have hmass := hits_mass hu A
  unfold tipSlack
  rw [weigh_major A]
  unfold spare
  linarith [weigh_contained hu ha]

/-- Each subset of a large shore receives sufficient majority mass and allowance. -/
theorem subset_majority_bound (hu : TripleWeights U) {A : Finset V} (ha : large A)
    {X : Finset V} (hXA : X ⊆ A) :
    2 * (X.card : ℝ) ≤
      2 * weigh U (fun a b c ↦
        if 2 ≤ hits A a b c ∧ 0 < hits X a b c then 1 else 0) + tipSlack U A := by
  by_cases hXzero : X.card = 0
  · have hnonneg := indicator_nonneg hu A X
    have hs := tipSlack_nonneg hu ha
    norm_num [hXzero]
    linarith
  by_cases hXone : X.card = 1
  · by_cases hAtwo : A.card = 2
    · rw [singleton_major hXA hXone hAtwo hu]
      have hs := spare_nonneg hu ha
      have hm : 0 ≤ weigh U (major A) := by
        have h := weigh_le hu (f := 0) (g := major A) (by
          intro a b c
          unfold major
          split <;> norm_num)
        simpa using h
      unfold tipSlack
      norm_num [hXone, hAtwo]
      linarith
    · have hA2 := ha.1
      convert singleton_large_bound hu ha hXA hXone (by omega) using 1
      all_goals norm_num [hXone]
  have hXtwo : 2 ≤ X.card := by omega
  have hXlarge : large X := by
    refine ⟨hXtwo, ha.2.trans (Finset.card_le_card ?_)⟩
    exact Finset.compl_subset_compl.mpr hXA
  have hbound := subset_hits_bound hu hXA
  rw [weigh_hits hu X] at hbound
  have hsends := sends_le_two_add_tipSlack hu ha
  have hcontained := weigh_contained hu hXlarge
  linarith

#print axioms tipSlack_nonneg
#print axioms sends_le_two_add_tipSlack
#print axioms subset_majority_bound

end

end HalfCuts
